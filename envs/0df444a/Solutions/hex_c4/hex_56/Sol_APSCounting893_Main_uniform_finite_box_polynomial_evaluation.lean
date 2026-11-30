-- Prove2me | solution 1 for APSCounting893.Main.uniform_finite_box_polynomial_evaluation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T22:13:36.81614+00:00
-- url     : https://prove2.me/submissions/8f524115-5a9b-4fe6-a472-0b416d32e7cc

import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_12.hex_08.Def_APSCounting893_Main_ModularJacobianComputation
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def boundedKroneckerPower (q : Word × (ℕ × ℕ)) : ℕ := q.2.1^(min q.2.2 q.1.length)
lemma native_boundedKroneckerPower :
    ComputableTidilyInPolyTime boundedKroneckerPower (encPair encBits (encPair encNat encNat)) encNat := by
  have hi := id' (encIn:=encPair encBits (encPair encNat encNat))
  have hlen := length_bits.comp hi.fst'
  have hindex := hi.snd'.snd'
  have hlength := unary_to_binary.comp hlen
  have hclamp := ite_decide (binary_le' hindex hlength) hindex hlength
  have hclamp' : ComputableTidilyInPolyTime (fun q : Word × (ℕ × ℕ)=>min q.2.2 q.1.length)
      (encPair encBits (encPair encNat encNat)) encNat := by
    apply hclamp.of_enc_eq
    intro q
    by_cases hq : q.2.2 ≤ q.1.length
    · simp only [Function.comp_apply,hq,ite_true,min_eq_left hq]
    · simp only [Function.comp_apply,hq,ite_false,min_eq_right (by omega : q.1.length ≤ q.2.2)]
  have he := binary_to_unary_bounded hclamp' hlen (fun q=>Nat.min_le_right _ _)
  exact (binary_pow' hi.snd'.fst' he).of_enc_eq (fun _=>rfl)
lemma boundedKroneckerPower_of_le (x : Word) (B i : ℕ) (hi : i ≤ x.length) :
    boundedKroneckerPower (x,(B,i))=B^i := by simp only [boundedKroneckerPower,min_eq_left hi]
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def indexedFrameWord (p : Word × ℕ) : Word:=frame p.1++p.2.bits
lemma native_indexedFrameWord :
    ComputableTidilyInPolyTime indexedFrameWord (encPair encBits encNat) encBits :=
  bitsAppend ((bitsFrame encBits).comp (fst encBits encNat))
    (natBits.comp (snd encBits encNat))
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma uniform_rational_formula_native_conditional (flag : Word → Bool)
    (hFlag : ComputableTidilyInPolyTime flag encBits encBool)
    (f g : Word → ConstantFreeRationalFormula Word)
    (hF : UniformRationalFormulaFamily f) (hG : UniformRationalFormulaFamily g) :
    UniformRationalFormulaFamily (fun x=>if flag x then f x else g x) := by
  obtain ⟨df,hdf,hdf_spec⟩:=hF
  obtain ⟨dg,hdg,hdg_spec⟩:=hG
  refine ⟨fun q=>if flag q.1 then df q else dg q,?_,?_⟩
  · exact ((hFlag.comp (fst encBits (encList encNat))).cond hdf.tidy hdg.tidy).computableInPolyTime
  · intro x path
    by_cases h : flag x=true
    · simp only [h,ite_true,hdf_spec]
    · simp only [if_neg h,hdg_spec]
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_modAdd : ComputableTidilyInPolyTime
    (fun q : ℕ × (ℕ × ℕ) => modAdd q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encNat encNat)) encNat := by
  have hi := id' (encIn:=encPair encNat (encPair encNat encNat))
  exact binary_mod' (binary_add' hi.snd'.fst' hi.snd'.snd') hi.fst'

lemma native_modMul : ComputableTidilyInPolyTime
    (fun q : ℕ × (ℕ × ℕ) => modMul q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encNat encNat)) encNat := by
  have hi := id' (encIn:=encPair encNat (encPair encNat encNat))
  exact binary_mod' (binary_mul' hi.snd'.fst' hi.snd'.snd') hi.fst'

lemma native_modSub : ComputableTidilyInPolyTime
    (fun q : ℕ × (ℕ × ℕ) => modSub q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encNat encNat)) encNat := by
  have hi := id' (encIn:=encPair encNat (encPair encNat encNat))
  have hp := hi.fst'
  exact binary_mod' (binary_sub' (binary_add' (binary_mod' hi.snd'.fst' hp) hp)
    (binary_mod' hi.snd'.snd' hp)) hp

lemma native_modSigned : ComputableTidilyInPolyTime
    (fun q : ℕ × (Bool × ℕ) => modSigned q.1 q.2)
    (encPair encNat (encPair encBool encNat)) encNat := by
  have hi := id' (encIn:=encPair encNat (encPair encBool encNat))
  have hnegative := native_modSub.comp (hi.fst'.prod ((const 0).prod hi.snd'.snd'))
  have hpositive := binary_mod' hi.snd'.snd' hi.fst'
  exact hi.snd'.fst'.cond hnegative hpositive

lemma native_residueJetAdd : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueJet × ResidueJet) => residueJetAdd q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueJet encResidueJet)) encResidueJet := by
  have hi := id' (encIn:=encPair encNat (encPair encResidueJet encResidueJet))
  exact (native_modAdd.comp (hi.fst'.prod (hi.snd'.fst'.fst'.prod hi.snd'.snd'.fst'))).prod
    (native_modAdd.comp (hi.fst'.prod (hi.snd'.fst'.snd'.prod hi.snd'.snd'.snd')))

lemma native_residueJetSub : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueJet × ResidueJet) => residueJetSub q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueJet encResidueJet)) encResidueJet := by
  have hi := id' (encIn:=encPair encNat (encPair encResidueJet encResidueJet))
  exact (native_modSub.comp (hi.fst'.prod (hi.snd'.fst'.fst'.prod hi.snd'.snd'.fst'))).prod
    (native_modSub.comp (hi.fst'.prod (hi.snd'.fst'.snd'.prod hi.snd'.snd'.snd')))

lemma native_residueJetMul : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueJet × ResidueJet) => residueJetMul q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueJet encResidueJet)) encResidueJet := by
  have hi := id' (encIn:=encPair encNat (encPair encResidueJet encResidueJet))
  have hprod := native_modMul.comp (hi.fst'.prod (hi.snd'.fst'.fst'.prod hi.snd'.snd'.fst'))
  have hleft := native_modMul.comp (hi.fst'.prod (hi.snd'.fst'.fst'.prod hi.snd'.snd'.snd'))
  have hright := native_modMul.comp (hi.fst'.prod (hi.snd'.fst'.snd'.prod hi.snd'.snd'.fst'))
  exact hprod.prod (native_modAdd.comp (hi.fst'.prod (hleft.prod hright)))

end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_residueFractionAdd : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueFraction × ResidueFraction) => residueFractionAdd q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueFraction encResidueFraction)) encResidueFraction := by
  unfold residueFractionAdd residueJetAdd residueJetMul modAdd modMul encResidueFraction encResidueJet
  fun_prop

lemma native_residueFractionSub : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueFraction × ResidueFraction) => residueFractionSub q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueFraction encResidueFraction)) encResidueFraction := by
  unfold residueFractionSub residueJetSub residueJetMul modAdd modMul modSub encResidueFraction encResidueJet
  fun_prop

lemma native_residueFractionMul : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueFraction × ResidueFraction) => residueFractionMul q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueFraction encResidueFraction)) encResidueFraction := by
  unfold residueFractionMul residueJetMul modAdd modMul encResidueFraction encResidueJet
  fun_prop

lemma native_residueFractionDiv : ComputableTidilyInPolyTime
    (fun q : ℕ × (ResidueFraction × ResidueFraction) => residueFractionDiv q.1 q.2.1 q.2.2)
    (encPair encNat (encPair encResidueFraction encResidueFraction)) encResidueFraction := by
  unfold residueFractionDiv residueJetMul modAdd modMul encResidueFraction encResidueJet
  fun_prop

end APSCounting893.Main
end Component_4

section Component_5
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
end Component_5

section Component_6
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
end Component_6

section Component_7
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
end Component_7

section Component_8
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
end Component_8

section Component_9
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
def polynomialEvaluationCount (n B : Word → ℕ) (x : Word) : ℕ :=
  boundedKroneckerPower (x,(B x,n x))
def polynomialEvaluationArity (n : Word → ℕ) (u : Word) : ℕ:=n (unframe u)+1
def polynomialEvaluationPower (B : Word → ℕ) (z : Word) : ℕ :=
  let u:=unframe z
  let x:=unframe u
  let t:=ofBits (dropFrame u)
  let i:=ofBits (dropFrame z)-1
  t/boundedKroneckerPower (x,(B x,i))%B x
def polynomialCoefficientAddress (z : Word) : Word:=false::dropFrame (unframe z)
def polynomialPointAddress (z : Word) : Word:=true::(ofBits (dropFrame z)-1).bits
def polynomialCoefficientFlag (z : Word) : Bool:=decide (ofBits (dropFrame z)=0)
noncomputable def polynomialFactorFormula (B : Word → ℕ) (z : Word) :
    ConstantFreeRationalFormula Word :=
  if polynomialCoefficientFlag z then .input (polynomialCoefficientAddress z)
  else .prod (polynomialEvaluationPower B z) (fun _=>.input (polynomialPointAddress z))
noncomputable def polynomialTermFormula (n B : Word → ℕ) (u : Word) :
    ConstantFreeRationalFormula Word :=
  .prod (polynomialEvaluationArity n u)
    (fun q=>polynomialFactorFormula B (indexedFrameWord (u,q.val)))
noncomputable def polynomialEvaluationFormula (n B : Word → ℕ) (x : Word) :
    ConstantFreeRationalFormula Word :=
  .sum (polynomialEvaluationCount n B x)
    (fun t=>polynomialTermFormula n B (indexedFrameWord (x,t.val)))
lemma native_polynomialEvaluationCount (n B : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat) :
    ComputableTidilyInPolyTime (polynomialEvaluationCount n B) encBits encNat :=
  native_boundedKroneckerPower.comp ((id' (encIn:=encBits)).prod (hB.prod hn))
lemma native_polynomialEvaluationArity (n : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat) :
    ComputableTidilyInPolyTime (polynomialEvaluationArity n) encBits encNat :=
  binary_add' (hn.comp ComputableTidilyInPolyTime.unframe) (const 1)
lemma native_polynomialEvaluationPower (B : Word → ℕ)
    (hB : ComputableTidilyInPolyTime B encBits encNat) :
    ComputableTidilyInPolyTime (polynomialEvaluationPower B) encBits encNat := by
  have hu:=ComputableTidilyInPolyTime.unframe
  have hx:=hu.comp hu
  have ht:=bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hu)
  have hi:=binary_sub' (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame) (const 1)
  have hb:=hB.comp hx
  exact (binary_mod' (binary_div' ht
    (native_boundedKroneckerPower.comp (hx.prod (hb.prod hi)))) hb).of_enc_eq (fun _=>rfl)
lemma native_polynomialCoefficientAddress :
    ComputableTidilyInPolyTime polynomialCoefficientAddress encBits encBits :=
  bitsCons (const false) (ComputableTidilyInPolyTime.dropFrame.comp ComputableTidilyInPolyTime.unframe)
lemma native_polynomialPointAddress :
    ComputableTidilyInPolyTime polynomialPointAddress encBits encBits :=
  bitsCons (const true) (natBits.comp
    (binary_sub' (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame) (const 1)))
lemma native_polynomialCoefficientFlag :
    ComputableTidilyInPolyTime polynomialCoefficientFlag encBits encBool :=
  decide_eq' (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame) (const 0)
lemma polynomial_evaluation_formula_uniform (n B : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat) :
    UniformRationalFormulaFamily (polynomialEvaluationFormula n B) := by
  have hPoint:=uniform_native_input_formula polynomialPointAddress native_polynomialPointAddress
  have hPower:=uniform_rational_formula_prod (polynomialEvaluationPower B)
    (fun q : Word × ℕ=>q.1) (fun z=>.input (polynomialPointAddress z))
    (native_polynomialEvaluationPower B hB) (fst encBits encNat) hPoint
  have hFactor:=uniform_rational_formula_native_conditional polynomialCoefficientFlag native_polynomialCoefficientFlag
    (fun z=>.input (polynomialCoefficientAddress z))
    (fun z=>.prod (polynomialEvaluationPower B z) (fun _=>.input (polynomialPointAddress z)))
    (uniform_native_input_formula polynomialCoefficientAddress native_polynomialCoefficientAddress) hPower
  have hTerm:=uniform_rational_formula_prod (polynomialEvaluationArity n) indexedFrameWord
    (polynomialFactorFormula B) (native_polynomialEvaluationArity n hn) native_indexedFrameWord hFactor
  exact uniform_rational_formula_sum (polynomialEvaluationCount n B) indexedFrameWord
    (polynomialTermFormula n B) (native_polynomialEvaluationCount n B hn hB) native_indexedFrameWord hTerm
lemma polynomial_evaluation_formula_depth (n B : Word → ℕ) (x : Word) :
    (polynomialEvaluationFormula n B x).depth ≤ 3 := by
  unfold polynomialEvaluationFormula
  simp only [depth]
  apply Nat.add_le_add_right
  apply Finset.sup_le
  intro t ht
  unfold polynomialTermFormula
  simp only [depth]
  apply Nat.add_le_add_right
  apply Finset.sup_le
  intro q hq
  unfold polynomialFactorFormula
  split_ifs <;> simp [depth]
end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM ConstantFreeRationalFormula
lemma polynomial_factor_power_correct (B : Word → ℕ) (x : Word) (t i : ℕ)
    (hi : i ≤ x.length) :
    polynomialEvaluationPower B (indexedFrameWord (indexedFrameWord (x,t),i+1))=
      t/B x^i%B x := by
  unfold polynomialEvaluationPower indexedFrameWord
  simp only [unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits,Nat.add_sub_cancel]
  rw [boundedKroneckerPower_of_le x (B x) i hi]
lemma polynomial_term_formula_value (n B : Word → ℕ) (x : Word) (t : ℕ)
    (hn : n x ≤ x.length) (v : Word → ℚ) :
    (polynomialTermFormula n B (indexedFrameWord (x,t))).eval v=
      v (false::t.bits)*∏ i : Fin (n x),v (true::i.val.bits)^(t/B x^i.val%B x) := by
  classical
  have hArity : polynomialEvaluationArity n (indexedFrameWord (x,t))=n x+1 := by
    simp only [polynomialEvaluationArity,indexedFrameWord,unframe_frame_append]
  unfold polynomialTermFormula
  rw [hArity]
  simp only [eval]
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero,Fin.val_succ]
  have hFirst : (polynomialFactorFormula B
      (indexedFrameWord (indexedFrameWord (x,t),0))).eval v=v (false::t.bits) := by
    simp only [polynomialFactorFormula,polynomialCoefficientFlag,polynomialCoefficientAddress,indexedFrameWord,
      unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits,decide_true,ite_true,eval]
  rw [hFirst]
  apply congrArg (fun q : ℚ=>v (false::t.bits)*q)
  apply Finset.prod_congr rfl
  intro i hi
  have hFlag : polynomialCoefficientFlag
      (indexedFrameWord (indexedFrameWord (x,t),i.val+1))=false := by
    simp [polynomialCoefficientFlag,indexedFrameWord,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
  have hAddr : polynomialPointAddress
      (indexedFrameWord (indexedFrameWord (x,t),i.val+1))=true::i.val.bits := by
    simp only [polynomialPointAddress,indexedFrameWord,dropFrame_frame_append,ofBits,
      Nat.foldr_bit_bits,Nat.add_sub_cancel]
  change (polynomialFactorFormula B
    (indexedFrameWord (indexedFrameWord (x,t),i.val+1))).eval v=_
  rw [polynomialFactorFormula,hFlag]
  simp only [Bool.false_eq_true,ite_false,eval,hAddr,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rw [polynomial_factor_power_correct B x t i.val ((Nat.le_of_lt i.isLt).trans hn)]
lemma polynomial_evaluation_formula_value (n B : Word → ℕ) (x : Word)
    (hn : n x ≤ x.length) (v : Word → ℚ) :
    (polynomialEvaluationFormula n B x).eval v=
      ∑ t : Fin (B x^n x),
        v (false::t.val.bits)*∏ i : Fin (n x),v (true::i.val.bits)^(t.val/B x^i.val%B x) := by
  classical
  have hCount : polynomialEvaluationCount n B x=B x^n x:=
    boundedKroneckerPower_of_le x (B x) (n x) hn
  unfold polynomialEvaluationFormula
  rw [hCount]
  simp only [eval]
  apply Finset.sum_congr rfl
  intro t ht
  exact polynomial_term_formula_value n B x t.val hn v
end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
namespace APSCounting893.Main
lemma finite_box_polynomial_expansion {R : Type} [CommSemiring R] {n : ℕ}
    (B : ℕ) (p : MvPolynomial (Fin n) R)
    (hSupport : ∀ e ∈ p.support,∀ i,e i < B) :
    p=∑ a : Fin n → Fin B,
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i=>((a i).val)))
        (p.coeff (Finsupp.equivFunOnFinite.symm (fun i=>((a i).val)))) := by
  classical
  apply MvPolynomial.ext
  intro e
  rw [MvPolynomial.coeff_sum]
  by_cases he : ∀ i,e i < B
  · let a : Fin n → Fin B:=fun i=>⟨e i,he i⟩
    have hA : Finsupp.equivFunOnFinite.symm (fun i=>(a i).val)=e := by
      ext i
      simp [a]
    symm
    calc
      _ = (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i=>(a i).val))
          (p.coeff (Finsupp.equivFunOnFinite.symm (fun i=>(a i).val)))).coeff e := by
        apply Finset.sum_eq_single a
        · intro b hb hba
          have hNe : Finsupp.equivFunOnFinite.symm (fun i=>(b i).val)≠e := by
            intro h
            apply hba
            funext i
            apply Fin.ext
            have hh:=congrArg (fun f : Fin n →₀ ℕ=>f i) h
            simpa only [Finsupp.equivFunOnFinite_symm_apply_apply] using hh
          simp only [MvPolynomial.coeff_monomial,hNe,ite_false]
        · intro hnot
          exact (hnot (Finset.mem_univ a)).elim
      _ = p.coeff e := by simp only [hA,MvPolynomial.coeff_monomial,ite_true]
  · have hZero : p.coeff e=0 := by
      apply MvPolynomial.notMem_support_iff.mp
      intro h
      exact he (hSupport e h)
    rw [hZero]
    symm
    apply Finset.sum_eq_zero
    intro a ha
    have hNe : Finsupp.equivFunOnFinite.symm (fun i=>(a i).val)≠e := by
      intro h
      apply he
      intro i
      have hh:=congrArg (fun f : Fin n →₀ ℕ=>f i) h
      have hi : (a i).val=e i:=by simpa only [Finsupp.equivFunOnFinite_symm_apply_apply] using hh
      rw [←hi]
      exact (a i).isLt
    simp only [MvPolynomial.coeff_monomial,hNe,ite_false]
lemma finite_box_polynomial_evaluation {R : Type} [CommSemiring R] {n : ℕ}
    (B : ℕ) (p : MvPolynomial (Fin n) R) (z : Fin n → R)
    (hSupport : ∀ e ∈ p.support,∀ i,e i < B) :
    MvPolynomial.eval z p=∑ a : Fin n → Fin B,
      p.coeff (Finsupp.equivFunOnFinite.symm (fun i=>(a i).val))*
        ∏ i : Fin n,z i^(a i).val := by
  classical
  conv_lhs => rw [finite_box_polynomial_expansion B p hSupport]
  rw [MvPolynomial.eval_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype]
  · simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
  · intro i
    simp
end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
namespace APSCounting893.Main
lemma indexed_polynomial_evaluation {R : Type} [CommSemiring R] {n : ℕ}
    (B : ℕ) (p : MvPolynomial (Fin n) R) (z : Fin n → R)
    (hSupport : ∀ e ∈ p.support,∀ i,e i < B) :
    MvPolynomial.eval z p=∑ t : Fin (B^n),
      p.coeff (Finsupp.equivFunOnFinite.symm (fun i=>t.val/B^i.val%B))*
        ∏ i : Fin n,z i^(t.val/B^i.val%B) := by
  classical
  rw [finite_box_polynomial_evaluation B p z hSupport]
  apply Fintype.sum_equiv (finFunctionFinEquiv (m:=B) (n:=n))
  intro a
  have hDigits : ∀ i : Fin n,(finFunctionFinEquiv a).val/B^i.val%B=(a i).val := by
    intro i
    change ((finFunctionFinEquiv.symm (finFunctionFinEquiv a)) i).val=_
    rw [Equiv.symm_apply_apply]
  simp only [hDigits]
end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma uniform_finite_box_polynomial_evaluation_proof (n B : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat) :
    ∃ f : Word → ConstantFreeRationalFormula Word,
      UniformRationalFormulaFamily f ∧ (∀ x,(f x).depth ≤ 3) ∧
      ∀ (x : Word) (p : MvPolynomial (Fin (n x)) ℚ) (z : Fin (n x) → ℚ)
        (v : Word → ℚ),
        n x ≤ x.length →
        (∀ e ∈ p.support,∀ i,e i < B x) →
        (∀ t : Fin (B x^n x),
          v (false::t.val.bits)=p.coeff
            (Finsupp.equivFunOnFinite.symm (fun i=>t.val/B x^i.val%B x))) →
        (∀ i : Fin (n x),v (true::i.val.bits)=z i) →
        (f x).eval v=MvPolynomial.eval z p := by
  refine ⟨polynomialEvaluationFormula n B,polynomial_evaluation_formula_uniform n B hn hB,
    polynomial_evaluation_formula_depth n B,?_⟩
  intro x p z v hN hSupport hCoeff hPoint
  rw [polynomial_evaluation_formula_value n B x hN v,
    indexed_polynomial_evaluation (B x) p z hSupport]
  apply Finset.sum_congr rfl
  intro t ht
  rw [hCoeff t]
  apply congrArg (fun a : ℚ=>p.coeff
    (Finsupp.equivFunOnFinite.symm (fun i=>t.val/B x^i.val%B x))*a)
  apply Finset.prod_congr rfl
  intro i hi
  rw [hPoint i]
end APSCounting893.Main
end Component_13

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution (n B : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat) :
    ∃ f : Word → ConstantFreeRationalFormula Word,
      UniformRationalFormulaFamily f ∧ (∀ x,(f x).depth ≤ 3) ∧
      ∀ (x : Word) (p : MvPolynomial (Fin (n x)) ℚ) (z : Fin (n x) → ℚ)
        (v : Word → ℚ),
        n x ≤ x.length →
        (∀ e ∈ p.support,∀ i,e i < B x) →
        (∀ t : Fin (B x^n x),
          v (false::t.val.bits)=p.coeff
            (Finsupp.equivFunOnFinite.symm (fun i=>t.val/B x^i.val%B x))) →
        (∀ i : Fin (n x),v (true::i.val.bits)=z i) →
        (f x).eval v=MvPolynomial.eval z p := by
  exact uniform_finite_box_polynomial_evaluation_proof n B hn hB
