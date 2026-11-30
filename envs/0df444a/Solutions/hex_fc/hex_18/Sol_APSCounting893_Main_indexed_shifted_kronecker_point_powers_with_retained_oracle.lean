-- Prove2me | solution 1 for APSCounting893.Main.indexed_shifted_kronecker_point_powers_with_retained_oracle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T01:01:56.836932+00:00
-- url     : https://prove2.me/submissions/e0cff56f-f53b-400f-9a8d-4ebb96662180

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Theorems.hex_f3.hex_b0.Thm_APSCounting893_Main_kronecker_point_powers_with_retained_oracle
import Theorems.hex_08.hex_29.Thm_APSCounting893_Main_uniform_rational_formula_with_retained_oracle
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_getElem_binary {α γ : Type} (encA : α ↪ Word) (encI : γ ↪ Word)
    (list : γ → List α) (index : γ → ℕ) (fallback : α)
    (hl : ComputableTidilyInPolyTime list encI (encList encA))
    (hi : ComputableTidilyInPolyTime index encI encNat) :
    ComputableTidilyInPolyTime (fun x => (list x)[index x]?) encI (encOption encA) := by
  have hlen := unary_to_binary.comp ((length_list encA).comp hl)
  have hguard := binary_lt' hi hlen
  have hget := (optionSome encA).comp (listGetD_binary fallback hl hi)
  have hh := hguard.ite_decide hget (const (none : Option α))
  apply hh.of_enc_eq
  intro x
  by_cases h : index x < (list x).length
  · simp [h,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  · simp [h,List.getElem?_eq_none (by omega : (list x).length ≤ index x)]

end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
abbrev FormulaDescriptor := ℕ × (ℕ × Word)
def encFormulaDescriptor : FormulaDescriptor ↪ Word := encPair encNat (encPair encNat encBits)
def fixedDescriptorDispatch (m : ℕ) (root : FormulaDescriptor)
    (children : Fin m → List ℕ → FormulaDescriptor) (path : List ℕ) : FormulaDescriptor :=
  if path.isEmpty then root else
    ((List.ofFn (fun i=>children i path.tail))[path.headD 0]?).getD (0,(0,[]))
lemma native_fixedDescriptorDispatch (m : ℕ) (root : FormulaDescriptor)
    (children : Fin m → List ℕ → FormulaDescriptor)
    (hChildren : ∀ i,ComputableTidilyInPolyTime (children i) (encList encNat) encFormulaDescriptor) :
    ComputableTidilyInPolyTime (fixedDescriptorDispatch m root children)
      (encList encNat) encFormulaDescriptor := by
  have hcs:=mapConst (List.finRange m) (fun i _=>(hChildren i).comp (tail (encA:=encNat)))
  have hget:=native_getElem_binary encFormulaDescriptor _ _ _ (0,(0,[])) hcs (headD (encA:=encNat) 0)
  have hval:=optionGetDWithInput hget (const (0,(0,[])))
  have hh:=(listIsEmpty (encA:=encNat)).cond (const root) hval
  exact hh.of_enc_eq (fun path=>by simp only [fixedDescriptorDispatch,List.ofFn_eq_map];rfl)
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
def aggregationFormulaDescriptor (N : Word → ℕ) (tag : ℕ)
    (source : Word × ℕ → Word)
    (describe : Word × List ℕ → ℕ × (ℕ × Word)) (q : Word × List ℕ) : ℕ × (ℕ × Word) :=
  if q.2.isEmpty then (tag,(N q.1,[]))
  else if q.2.headD 0 < N q.1 then describe (source (q.1,q.2.headD 0),q.2.tail)
    else (0,(0,[]))
lemma native_aggregationFormulaDescriptor (N : Word → ℕ) (tag : ℕ)
    (source : Word × ℕ → Word)
    (describe : Word × List ℕ → ℕ × (ℕ × Word))
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hSource : ComputableTidilyInPolyTime source (encPair encBits encNat) encBits)
    (hDescribe : ComputableTidilyInPolyTime describe
      (encPair encBits (encList encNat)) encFormulaDescriptor) :
    ComputableTidilyInPolyTime (aggregationFormulaDescriptor N tag source describe)
      (encPair encBits (encList encNat)) encFormulaDescriptor := by
  have hx:=fst encBits (encList encNat)
  have hp:=snd encBits (encList encNat)
  have hn:=hN.comp hx
  have hi:=(headD (encA:=encNat) (encL:=encList encNat) 0).comp hp
  have ht:=(tail (encA:=encNat) (encL:=encList encNat)).comp hp
  have hz:=((listIsEmpty (encA:=encNat) (encL:=encList encNat)).comp hp)
  have hRoot:=(const (encMid:=encNat) tag).prod (hn.prod (const (encMid:=encBits) ([] : Word)))
  have hChild:=hDescribe.comp ((hSource.comp (hx.prod hi)).prod ht)
  exact (hz.cond hRoot ((ite_decide (binary_lt' hi hn) hChild
    (const (encMid:=encFormulaDescriptor) (0,(0,([] : Word))))))).of_enc_eq (fun _=>rfl)
lemma uniform_rational_formula_sum (N : Word → ℕ) (source : Word × ℕ → Word)
    (f : Word → ConstantFreeRationalFormula Word)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hSource : ComputableTidilyInPolyTime source (encPair encBits encNat) encBits)
    (hF : UniformRationalFormulaFamily f) :
    UniformRationalFormulaFamily (fun x=>.sum (N x) (fun i=>f (source (x,i.val)))) := by
  obtain ⟨describe,hDescribe,hSpec⟩:=hF
  refine ⟨aggregationFormulaDescriptor N 5 source describe,
    (native_aggregationFormulaDescriptor N 5 source describe hN hSource hDescribe.tidy).computableInPolyTime,?_⟩
  intro x path
  cases path with
  | nil=>rfl
  | cons j js=>
    by_cases h : j < N x
    · simp [aggregationFormulaDescriptor,atPath,child,descriptor,h,hSpec]
    · simp [aggregationFormulaDescriptor,atPath,child,descriptor,h]
lemma uniform_rational_formula_prod (N : Word → ℕ) (source : Word × ℕ → Word)
    (f : Word → ConstantFreeRationalFormula Word)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hSource : ComputableTidilyInPolyTime source (encPair encBits encNat) encBits)
    (hF : UniformRationalFormulaFamily f) :
    UniformRationalFormulaFamily (fun x=>.prod (N x) (fun i=>f (source (x,i.val)))) := by
  obtain ⟨describe,hDescribe,hSpec⟩:=hF
  refine ⟨aggregationFormulaDescriptor N 6 source describe,
    (native_aggregationFormulaDescriptor N 6 source describe hN hSource hDescribe.tidy).computableInPolyTime,?_⟩
  intro x path
  cases path with
  | nil=>rfl
  | cons j js=>
    by_cases h : j < N x
    · simp [aggregationFormulaDescriptor,atPath,child,descriptor,h,hSpec]
    · simp [aggregationFormulaDescriptor,atPath,child,descriptor,h]
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
def nativeInputFormulaDescriptor (source : Word → Word) (q : Word × List ℕ) : FormulaDescriptor :=
  if q.2.isEmpty then (1,(0,source q.1)) else (0,(0,[]))
lemma uniform_native_input_formula (source : Word → Word)
    (hSource : ComputableTidilyInPolyTime source encBits encBits) :
    UniformRationalFormulaFamily (fun x=>.input (source x)) := by
  have hx:=fst encBits (encList encNat)
  have hp:=snd encBits (encList encNat)
  have hNil:=(listIsEmpty (encA:=encNat) (encL:=encList encNat)).comp hp
  have hRoot:=(const (encMid:=encNat) 1).prod
    ((const (encMid:=encNat) 0).prod (hSource.comp hx))
  have hDesc:=hNil.cond hRoot (const (encMid:=encFormulaDescriptor) (0,(0,([] : Word))))
  refine ⟨nativeInputFormulaDescriptor source,hDesc.computableInPolyTime,?_⟩
  intro x path
  cases path with
  | nil=>rfl
  | cons j js=>simp [nativeInputFormulaDescriptor,atPath,child,descriptor]
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_rationalNodeMagnitude : ComputableTidilyInPolyTime rationalNodeMagnitude encBits encBits :=
  bitsAppend (const [false,false]) (id' (encIn:=encBits))
lemma native_rationalNodeSign : ComputableTidilyInPolyTime rationalNodeSign encBits encBits :=
  bitsAppend (const [false,true,false]) (id' (encIn:=encBits))
lemma native_rationalNodeDenominator : ComputableTidilyInPolyTime rationalNodeDenominator encBits encBits :=
  bitsAppend (const [false,true,true]) (id' (encIn:=encBits))
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def formulaNodeCode (x : Word) (path : List ℕ) : Word := encPair encBits (encList encNat) (x,path)
lemma native_formulaNodeCode : ComputableTidilyInPolyTime (fun p : Word × List ℕ=>formulaNodeCode p.1 p.2) (encPair encBits (encList encNat)) encBits := encode (encPair encBits (encList encNat))
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def indexedShiftedPowerField (field : Word → Word) (root : Word × ℕ → Word)
    (index : Word × ℕ → ℕ) (p : Word × Word) : Word :=
  if ofBits p.2=0 then field (formulaNodeCode
    (frame (unframe p.1)++(index (unframe p.1,ofBits (dropFrame p.1))).bits) [])
  else List.replicate 4 true++root (unframe p.1,ofBits (dropFrame p.1))
lemma native_indexedShiftedPowerField (field : Word → Word) (root : Word × ℕ → Word)
    (index : Word × ℕ → ℕ)
    (hField : ComputableTidilyInPolyTime field encBits encBits)
    (hRoot : ComputableTidilyInPolyTime root (encPair encBits encNat) encBits)
    (hIndex : ComputableTidilyInPolyTime index (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (indexedShiftedPowerField field root index) (encPair encBits encBits) encBits := by
  have hx:=fst encBits encBits
  have hi:=snd encBits encBits
  have hCoordinate:=(ComputableTidilyInPolyTime.unframe.comp hx).prod
    (bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hx))
  have hWord:=bitsAppend ((bitsFrame encBits).comp (ComputableTidilyInPolyTime.unframe.comp hx))
    (natBits.comp (hIndex.comp hCoordinate))
  have hNode:=native_formulaNodeCode.comp (hWord.prod (const (encMid:=encList encNat) []))
  have hRootQuery:=hRoot.comp ((ComputableTidilyInPolyTime.unframe.comp hx).prod
    (bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hx)))
  exact ite_decide (decide_eq' (bitsToNat.comp hi) (const 0)) (hField.comp hNode)
    (bitsAppend (const [true,true,true,true]) hRootQuery)
lemma indexed_shifted_kronecker_point_powers_with_retained_oracle_proof
    (F B a : Word → ℕ) (index : Word × ℕ → ℕ)
    (rootMag rootSign rootDen : Word × ℕ → Word) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ z,(F z).bits.length ≤ 2^polyBound c d z.length)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (ha : ComputableTidilyInPolyTime a encBits encNat)
    (hIndex : ComputableTidilyInPolyTime index (encPair encBits encNat) encNat)
    (hRootMag : ComputableTidilyInPolyTime rootMag (encPair encBits encNat) encBits)
    (hRootSign : ComputableTidilyInPolyTime rootSign (encPair encBits encNat) encBits)
    (hRootDen : ComputableTidilyInPolyTime rootDen (encPair encBits encNat) encBits)
    (hRootPositive : ∀ x i,0 < F (rootDen (x,i))) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+8888) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 7 true++x)=F x) ∧
      ∀ w,index (unframe w,ofBits (dropFrame w)) ≤ (unframe w).length →
        rationalNodeValue G (formulaNodeCode w [])=
          (a (unframe w) : ℚ)^(B (unframe w)^index (unframe w,ofBits (dropFrame w)))+
          (if (F (rootSign (unframe w,ofBits (dropFrame w)))).testBit 0 then
            -(F (rootMag (unframe w,ofBits (dropFrame w))) : ℚ)
            else (F (rootMag (unframe w,ofBits (dropFrame w))) : ℚ))/
              (F (rootDen (unframe w,ofBits (dropFrame w))) : ℚ) := by
  obtain ⟨J,cj,dj,hJ,hJHeight,hJPos,hJCarry,hPowers⟩:=
    kronecker_point_powers_with_retained_oracle F B a j c d hBits hHeight hB ha
  let f : Word → ConstantFreeRationalFormula Word:=fun _=>.sum 2 (fun q=>.input q.val.bits)
  have hUniform : UniformRationalFormulaFamily f :=
    uniform_rational_formula_sum (fun _ : Word=>2) (fun q : Word × ℕ=>q.2.bits)
      (fun z=>.input z) (const 2) (natBits.comp (snd encBits encNat))
      (uniform_native_input_formula (fun z=>z) (id' (encIn:=encBits)))
  have hDepth : ∀ x,(f x).depth ≤ 1:=by intro x;simp [f,ConstantFreeRationalFormula.depth]
  let mag:=indexedShiftedPowerField rationalNodeMagnitude rootMag index
  let sign:=indexedShiftedPowerField rationalNodeSign rootSign index
  let den:=indexedShiftedPowerField rationalNodeDenominator rootDen index
  have hm:=native_indexedShiftedPowerField rationalNodeMagnitude rootMag index native_rationalNodeMagnitude hRootMag hIndex
  have hs:=native_indexedShiftedPowerField rationalNodeSign rootSign index native_rationalNodeSign hRootSign hIndex
  have hd:=native_indexedShiftedPowerField rationalNodeDenominator rootDen index native_rationalNodeDenominator hRootDen hIndex
  have hDen : ∀ x i,0 < J (den (x,i)) := by
    intro x i
    dsimp only [den,indexedShiftedPowerField]
    split_ifs
    · exact hJPos _
    · rw [hJCarry]
      exact hRootPositive _ _
  obtain ⟨G,C,D,hG,hGHeight,hGPos,hGCarry,hValue⟩:=
    uniform_rational_formula_with_retained_oracle J f mag sign den 1 (j+4445) cj dj
      hJ hJHeight hDen hm hs hd hUniform hDepth
  refine ⟨G,C,D,?_,hGHeight,hGPos,?_,?_⟩
  · have hLevel : j+4445+4+4439*1=j+8888:=by omega
    rw [hLevel] at hG
    exact hG
  · intro x
    exact (hGCarry (List.replicate 4 true++x)).trans (hJCarry x)
  · intro w hBound
    have h:=hValue w
    change rationalNodeValue G (formulaNodeCode w [])=_ at h
    rw [h]
    simp only [f,ConstantFreeRationalFormula.eval,Fin.sum_univ_two,Fin.val_zero,Fin.val_one]
    let wp:=frame (unframe w)++(index (unframe w,ofBits (dropFrame w))).bits
    have hBoundp : ofBits (dropFrame wp) ≤ (unframe wp).length := by
      simpa only [wp,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits] using hBound
    have hPower:=hPowers wp hBoundp
    change rationalNodeValue J (formulaNodeCode wp [])=_ at hPower
    simp only [wp,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits] at hPower
    change rationalNodeValue J (formulaNodeCode wp [])=
      (a (unframe w) : ℚ)^(B (unframe w)^index (unframe w,ofBits (dropFrame w))) at hPower
    let values : Word → ℚ:=fun i=>
      (if (J (sign (w,i))).testBit 0 then -(J (mag (w,i)) : ℚ)
        else (J (mag (w,i)) : ℚ))/(J (den (w,i)) : ℚ)
    let r : ℚ:=
      (if (F (rootSign (unframe w,ofBits (dropFrame w)))).testBit 0 then
        -(F (rootMag (unframe w,ofBits (dropFrame w))) : ℚ)
        else (F (rootMag (unframe w,ofBits (dropFrame w))) : ℚ))/
          (F (rootDen (unframe w,ofBits (dropFrame w))) : ℚ)
    change values (Nat.bits 0)+values (Nat.bits 1)=_+r
    have hZero : values (Nat.bits 0)=rationalNodeValue J (formulaNodeCode wp []) := by
      simp only [values,mag,sign,den,indexedShiftedPowerField,ofBits,Nat.foldr_bit_bits,ite_true]
      rfl
    have hOne : values (Nat.bits 1)=r := by
      simp only [values,mag,sign,den,indexedShiftedPowerField,ofBits,Nat.foldr_bit_bits,
        Nat.one_ne_zero,ite_false,hJCarry]
      rfl
    rw [hZero,hOne,hPower]
end APSCounting893.Main
end Component_6

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution
    (F B a : Word → ℕ) (index : Word × ℕ → ℕ)
    (rootMag rootSign rootDen : Word × ℕ → Word) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ z,(F z).bits.length ≤ 2^polyBound c d z.length)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (ha : ComputableTidilyInPolyTime a encBits encNat)
    (hIndex : ComputableTidilyInPolyTime index (encPair encBits encNat) encNat)
    (hRootMag : ComputableTidilyInPolyTime rootMag (encPair encBits encNat) encBits)
    (hRootSign : ComputableTidilyInPolyTime rootSign (encPair encBits encNat) encBits)
    (hRootDen : ComputableTidilyInPolyTime rootDen (encPair encBits encNat) encBits)
    (hRootPositive : ∀ x i,0 < F (rootDen (x,i))) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+8888) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 7 true++x)=F x) ∧
      ∀ w,index (unframe w,ofBits (dropFrame w)) ≤ (unframe w).length →
        rationalNodeValue G (encPair encBits (encList encNat) (w,[]))=
          (a (unframe w) : ℚ)^(B (unframe w)^index (unframe w,ofBits (dropFrame w)))+
          (if (F (rootSign (unframe w,ofBits (dropFrame w)))).testBit 0 then
            -(F (rootMag (unframe w,ofBits (dropFrame w))) : ℚ)
            else (F (rootMag (unframe w,ofBits (dropFrame w))) : ℚ))/
              (F (rootDen (unframe w,ofBits (dropFrame w))) : ℚ) := by
  exact indexed_shifted_kronecker_point_powers_with_retained_oracle_proof F B a index rootMag rootSign rootDen j c d hBits hHeight hB ha hIndex hRootMag hRootSign hRootDen hRootPositive
