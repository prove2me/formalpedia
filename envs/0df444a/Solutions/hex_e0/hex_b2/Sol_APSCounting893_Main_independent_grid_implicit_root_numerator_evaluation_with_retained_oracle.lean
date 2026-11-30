-- Prove2me | solution 1 for APSCounting893.Main.independent_grid_implicit_root_numerator_evaluation_with_retained_oracle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T01:28:13.293245+00:00
-- url     : https://prove2.me/submissions/c18dfaec-e800-416b-99f8-9b6cb759bb2e

import Definitions.hex_b9.hex_66.Def_APSCounting893_Main_BinaryOracleArithmetic
import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_90.hex_b4.Def_APSCounting893_Main_OracleProofPrimitives
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_b8.hex_7b.Def_APSCounting893_Main_UniformRationalNodes
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.PDeriv
import Theorems.hex_63.hex_9f.Thm_APSCounting893_Main_bounded_majority_oracle_pp
import Theorems.hex_9e.hex_89.Thm_APSCounting893_Main_bounded_quantification_oracle_pp
import Theorems.hex_7c.hex_8f.Thm_APSCounting893_Main_determinant_evaluation_with_retained_oracle
import Theorems.hex_f3.hex_b0.Thm_APSCounting893_Main_kronecker_point_powers_with_retained_oracle
import Theorems.hex_02.hex_a0.Thm_APSCounting893_Main_native_polynomial_oracle_preimage
import Theorems.hex_3e.hex_ff.Thm_APSCounting893_Main_stack_program_polynomial_simulation
import Theorems.hex_c4.hex_56.Thm_APSCounting893_Main_uniform_finite_box_polynomial_evaluation
import Theorems.hex_08.hex_29.Thm_APSCounting893_Main_uniform_rational_formula_with_retained_oracle
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def formulaNodeCode (x : Word) (path : List ℕ) : Word := encPair encBits (encList encNat) (x,path)
lemma native_formulaNodeCode : ComputableTidilyInPolyTime (fun p : Word × List ℕ=>formulaNodeCode p.1 p.2) (encPair encBits (encList encNat)) encBits := encode (encPair encBits (encList encNat))
end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma polynomial_evaluation_dictionary
    (F : Word → ℕ) (n B : Word → ℕ)
    (mag sign den : Word × Word → Word) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ z,(F z).bits.length ≤ 2^polyBound c d z.length)
    (hDen : ∀ x i,0 < F (den (x,i)))
    (hMag : ComputableTidilyInPolyTime mag (encPair encBits encBits) encBits)
    (hSign : ComputableTidilyInPolyTime sign (encPair encBits encBits) encBits)
    (hDenQuery : ComputableTidilyInPolyTime den (encPair encBits encBits) encBits)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat) :
    ∃ (G : Word → ℕ) (C E : ℕ),
      AtCHLevel (j+13321) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C E z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 5 true++x)=F x) ∧
      ∀ (x : Word) (p : MvPolynomial (Fin (n x)) ℚ) (z : Fin (n x) → ℚ),
        n x ≤ x.length →
        (∀ e ∈ p.support,∀ i,e i < B x) →
        (∀ t : Fin (B x^n x),
          (if (F (sign (x,false::t.val.bits))).testBit 0 then
            -(F (mag (x,false::t.val.bits)) : ℚ) else (F (mag (x,false::t.val.bits)) : ℚ))/
            (F (den (x,false::t.val.bits)) : ℚ)=
              p.coeff (Finsupp.equivFunOnFinite.symm (fun i=>t.val/B x^i.val%B x))) →
        (∀ i : Fin (n x),
          (if (F (sign (x,true::i.val.bits))).testBit 0 then
            -(F (mag (x,true::i.val.bits)) : ℚ) else (F (mag (x,true::i.val.bits)) : ℚ))/
            (F (den (x,true::i.val.bits)) : ℚ)=z i) →
        rationalNodeValue G (formulaNodeCode x [])=MvPolynomial.eval z p := by
  obtain ⟨f,hUniform,hDepth,hEval⟩:=uniform_finite_box_polynomial_evaluation n B hn hB
  obtain ⟨G,C,E,hG,hGHeight,hGPositive,hCarry,hValue⟩:=
    uniform_rational_formula_with_retained_oracle F f mag sign den 3 j c d hBits hHeight hDen
      hMag hSign hDenQuery hUniform hDepth
  refine ⟨G,C,E,?_,hGHeight,hGPositive,?_,?_⟩
  · have hLevel : j+4+4439*3=j+13321 := by omega
    rw [hLevel] at hG
    exact hG
  · intro x
    exact hCarry x
  · intro x p z hN hSupport hCoeff hPoint
    have hv:=hValue x
    change rationalNodeValue G (formulaNodeCode x [])=_ at hv
    rw [hv]
    exact hEval x p z _ hN hSupport hCoeff hPoint
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_rationalNodeMagnitude : ComputableTidilyInPolyTime rationalNodeMagnitude encBits encBits :=
  bitsAppend (const [false,false]) (id' (encIn:=encBits))
lemma native_rationalNodeSign : ComputableTidilyInPolyTime rationalNodeSign encBits encBits :=
  bitsAppend (const [false,true,false]) (id' (encIn:=encBits))
lemma native_rationalNodeDenominator : ComputableTidilyInPolyTime rationalNodeDenominator encBits encBits :=
  bitsAppend (const [false,true,true]) (id' (encIn:=encBits))
lemma native_rationalNodePayload : ComputableTidilyInPolyTime rationalNodePayload encBits encBits :=
  ((headD (encA:=encBool) (encL:=encBits) false).comp bitsTail).cond
    (bitsTail.comp (bitsTail.comp bitsTail)) (bitsTail.comp bitsTail)
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def kroneckerEvaluationField (field : Word → Word) (coeff : Word × ℕ → Word)
    (p : Word × Word) : Word :=
  if p.2.headD false then
    field (formulaNodeCode (frame p.1++(ofBits p.2.tail).bits) [])
  else List.replicate 4 true++field (coeff (p.1,ofBits p.2.tail))
lemma native_kroneckerEvaluationField (field : Word → Word) (coeff : Word × ℕ → Word)
    (hField : ComputableTidilyInPolyTime field encBits encBits)
    (hCoeff : ComputableTidilyInPolyTime coeff (encPair encBits encNat) encBits) :
    ComputableTidilyInPolyTime (kroneckerEvaluationField field coeff) (encPair encBits encBits) encBits := by
  have hx:=fst encBits encBits
  have hi:=snd encBits encBits
  have ht:=bitsToNat.comp (bitsTail.comp hi)
  have hPointWord:=bitsAppend ((bitsFrame encBits).comp hx) (natBits.comp ht)
  have hPointNode:=native_formulaNodeCode.comp (hPointWord.prod (const (encMid:=encList encNat) []))
  have hOld:=bitsAppend (const [true,true,true,true]) (hField.comp (hCoeff.comp (hx.prod ht)))
  exact ((headD (encA:=encBool) (encL:=encBits) false).comp hi).cond
    (hField.comp hPointNode) hOld
lemma independent_grid_kronecker_evaluation_dictionary
    (F : Word → ℕ) (coeff : Word × ℕ → Word) (n B W a : Word → ℕ) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hCoeff : ComputableTidilyInPolyTime coeff (encPair encBits encNat) encBits)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hW : ComputableTidilyInPolyTime W encBits encNat)
    (ha : ComputableTidilyInPolyTime a encBits encNat) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+17766) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 9 true++x)=F x) ∧
      ∀ (x : Word) (p : MvPolynomial (Fin (n x)) ℚ),
        n x ≤ x.length →
        (∀ e∈p.support,∀ i,e i < B x) →
        (∀ t : Fin ((B x)^(n x)),rationalNodeValue F (coeff (x,t.val))=
          p.coeff (Finsupp.equivFunOnFinite.symm (fun i=>t.val/(B x)^i.val%B x))) →
        rationalNodeValue G (formulaNodeCode x [])=
          MvPolynomial.eval (fun i : Fin (n x)=>(a x : ℚ)^((W x)^i.val)) p := by
  obtain ⟨J,cj,dj,hJBits,hJHeight,hJPos,hCarry,hPowers⟩:=
    kronecker_point_powers_with_retained_oracle F W a j c d hBits hHeight hW ha
  let mag:=kroneckerEvaluationField rationalNodeMagnitude coeff
  let sign:=kroneckerEvaluationField rationalNodeSign coeff
  let den:=kroneckerEvaluationField rationalNodeDenominator coeff
  have hm:=native_kroneckerEvaluationField rationalNodeMagnitude coeff native_rationalNodeMagnitude hCoeff
  have hs:=native_kroneckerEvaluationField rationalNodeSign coeff native_rationalNodeSign hCoeff
  have hd:=native_kroneckerEvaluationField rationalNodeDenominator coeff native_rationalNodeDenominator hCoeff
  have hDen : ∀ x i,0 < J (den (x,i)) := by
    intro x i
    dsimp only [den,kroneckerEvaluationField]
    split_ifs
    · exact hJPos _
    · rw [hCarry]
      exact hPositive _
  obtain ⟨G,C,D,hG,hGHeight,hGPos,hGCarry,hValue⟩:=
    polynomial_evaluation_dictionary J n B mag sign den (j+4445) cj dj
      hJBits hJHeight hDen hm hs hd hn hB
  refine ⟨G,C,D,?_,hGHeight,hGPos,?_,?_⟩
  · have hLevel : j+4445+13321=j+17766 := by omega
    rw [hLevel] at hG
    exact hG
  · intro x
    exact (hGCarry (List.replicate 4 true++x)).trans (hCarry x)
  · intro x p hLen hSupport hCoeffs
    apply hValue x p _ hLen hSupport
    · intro t
      have h:=hCoeffs t
      simpa only [mag,sign,den,kroneckerEvaluationField,List.headD_cons,List.tail_cons,
        Bool.false_eq_true,ite_false,ofBits,Nat.foldr_bit_bits,hCarry,rationalNodeValue] using h
    · intro i
      let w:=frame x++i.val.bits
      have hBound : ofBits (dropFrame w) ≤ (unframe w).length := by
        simp only [w,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
        exact (Nat.le_of_lt i.isLt).trans hLen
      have h:=hPowers w hBound
      change rationalNodeValue J (formulaNodeCode w [])=_ at h
      simp only [w,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits] at h
      simpa only [mag,sign,den,kroneckerEvaluationField,List.headD_cons,List.tail_cons,
        ite_true,ofBits,Nat.foldr_bit_bits,rationalNodeValue] using h
end APSCounting893.Main
end Component_3

section Component_4
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def rowCoefficientQuery (coeff : Word × (ℕ × ℕ) → Word) (q : Word × ℕ) : Word :=
  coeff (unframe q.1,(ofBits (dropFrame q.1),q.2))
lemma native_rowCoefficientQuery (coeff : Word × (ℕ × ℕ) → Word)
    (hc : ComputableTidilyInPolyTime coeff (encPair encBits (encPair encNat encNat)) encBits) :
    ComputableTidilyInPolyTime (rowCoefficientQuery coeff) (encPair encBits encNat) encBits := by
  have hx:=fst encBits encNat
  exact hc.comp ((ComputableTidilyInPolyTime.unframe.comp hx).prod
    ((bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hx)).prod (snd encBits encNat)))
lemma independent_grid_row_evaluation_dictionary
    (F : Word → ℕ) (coeff : Word × (ℕ × ℕ) → Word) (v B W a : Word → ℕ)
    (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hCoeff : ComputableTidilyInPolyTime coeff (encPair encBits (encPair encNat encNat)) encBits)
    (hv : ComputableTidilyInPolyTime v encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hW : ComputableTidilyInPolyTime W encBits encNat)
    (ha : ComputableTidilyInPolyTime a encBits encNat) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+17766) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 9 true++x)=F x) ∧
      ∀ (x : Word) (row : ℕ) (p : MvPolynomial (Fin (v x)) ℚ),
        v x ≤ x.length →
        (∀ e∈p.support,∀ i,e i < B x) →
        (∀ t : Fin ((B x)^(v x)),rationalNodeValue F (coeff (x,(row,t.val)))=
          p.coeff (Finsupp.equivFunOnFinite.symm (fun i=>t.val/(B x)^i.val%B x))) →
        rationalNodeValue G (formulaNodeCode (frame x++row.bits) [])=
          MvPolynomial.eval (fun i : Fin (v x)=>(a x : ℚ)^((W x)^i.val)) p := by
  obtain ⟨G,C,D,hG,hGHeight,hGPositive,hCarry,hValue⟩:=
    independent_grid_kronecker_evaluation_dictionary F (rowCoefficientQuery coeff)
      (fun y=>v (unframe y)) (fun y=>B (unframe y)) (fun y=>W (unframe y)) (fun y=>a (unframe y))
      j c d hBits hHeight hPositive (native_rowCoefficientQuery coeff hCoeff)
      (hv.comp ComputableTidilyInPolyTime.unframe)
      (hB.comp ComputableTidilyInPolyTime.unframe)
      (hW.comp ComputableTidilyInPolyTime.unframe)
      (ha.comp ComputableTidilyInPolyTime.unframe)
  refine ⟨G,C,D,hG,hGHeight,hGPositive,hCarry,?_⟩
  intro x row p hLength hSupport hCoeffs
  let y:=frame x++row.bits
  have hRoot : unframe y=x:=unframe_frame_append _ _
  let Spec (root : Word) : Prop :=
    ∀ (p : MvPolynomial (Fin (v root)) ℚ),
      v root ≤ y.length →
      (∀ e∈p.support,∀ i,e i < B root) →
      (∀ t : Fin ((B root)^(v root)),rationalNodeValue F (rowCoefficientQuery coeff (y,t.val))=
        p.coeff (Finsupp.equivFunOnFinite.symm (fun i=>t.val/(B root)^i.val%B root))) →
      rationalNodeValue G (formulaNodeCode y [])=
        MvPolynomial.eval (fun i : Fin (v root)=>(a root : ℚ)^((W root)^i.val)) p
  have hSpec : Spec (unframe y):=hValue y
  have hDecoded : Spec x:=Eq.mp (congrArg Spec hRoot) hSpec
  apply hDecoded p
  · apply hLength.trans
    simp only [y,List.length_append,length_frame]
    omega
  · exact hSupport
  · intro t
    simpa only [rowCoefficientQuery,y,unframe_frame_append,dropFrame_frame_append,
      ofBits,Nat.foldr_bit_bits] using hCoeffs t
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def jacobianEntryWord (q : Word × (ℕ × ℕ)) : Word:=
  frame q.1++(frame q.2.1.bits++q.2.2.bits)
def jacobianEntryRow (y : Word) : ℕ:=ofBits (unframe (dropFrame y))
def jacobianEntryColumn (y : Word) : ℕ:=ofBits (dropFrame (dropFrame y))
def jacobianCoefficientSource (coeff : Word × (ℕ × ℕ) → Word) (q : Word × ℕ) : Word:=
  coeff (unframe q.1,(jacobianEntryRow q.1,q.2))
lemma native_jacobianEntryWord :
    ComputableTidilyInPolyTime jacobianEntryWord (encPair encBits (encPair encNat encNat)) encBits := by
  have hi:=id' (encIn:=encPair encBits (encPair encNat encNat))
  exact bitsAppend ((bitsFrame encBits).comp hi.fst')
    (bitsAppend ((bitsFrame encBits).comp (natBits.comp hi.snd'.fst')) (natBits.comp hi.snd'.snd'))
lemma native_jacobianEntryRow :
    ComputableTidilyInPolyTime jacobianEntryRow encBits encNat :=
  bitsToNat.comp (ComputableTidilyInPolyTime.unframe.comp ComputableTidilyInPolyTime.dropFrame)
lemma native_jacobianEntryColumn :
    ComputableTidilyInPolyTime jacobianEntryColumn encBits encNat :=
  bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp ComputableTidilyInPolyTime.dropFrame)
lemma native_jacobianCoefficientSource (coeff : Word × (ℕ × ℕ) → Word)
    (hCoeff : ComputableTidilyInPolyTime coeff (encPair encBits (encPair encNat encNat)) encBits) :
    ComputableTidilyInPolyTime (jacobianCoefficientSource coeff) (encPair encBits encNat) encBits :=
  hCoeff.comp ((ComputableTidilyInPolyTime.unframe.comp (fst encBits encNat)).prod
    ((native_jacobianEntryRow.comp (fst encBits encNat)).prod (snd encBits encNat)))
lemma jacobian_entry_word_decode (x : Word) (r c : ℕ) :
    unframe (jacobianEntryWord (x,(r,c)))=x ∧
      jacobianEntryRow (jacobianEntryWord (x,(r,c)))=r ∧
      jacobianEntryColumn (jacobianEntryWord (x,(r,c)))=c := by
  simp only [jacobianEntryWord,jacobianEntryRow,jacobianEntryColumn,unframe_frame_append,
    dropFrame_frame_append,ofBits,Nat.foldr_bit_bits,and_self]
lemma jacobian_entry_word_length (x : Word) (r c : ℕ) :
    x.length ≤ (jacobianEntryWord (x,(r,c))).length := by
  simp only [jacobianEntryWord,List.length_append,length_frame]
  omega
end APSCounting893.Main
end Component_5

section Component_6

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
end Component_6

section Component_7
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def boxedDerivativePower (B I : Word → ℕ) (z : Word) : ℕ:=
  boundedKroneckerPower (unframe z,(B (unframe z),I (unframe z)))
def boxedDerivativeDigit (B I : Word → ℕ) (z : Word) : ℕ:=
  ofBits (dropFrame z)/boxedDerivativePower B I z%B (unframe z)
def boxedDerivativeFactor (B I : Word → ℕ) (z : Word) : ℕ:=
  if boxedDerivativeDigit B I z+1 < B (unframe z) then boxedDerivativeDigit B I z+1 else 0
def boxedDerivativeSource (coeff : Word × ℕ → Word) (B I : Word → ℕ) (z : Word) : Word:=
  coeff (unframe z,ofBits (dropFrame z)+boxedDerivativePower B I z)
lemma native_boxedDerivativePower (B I : Word → ℕ)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat) :
    ComputableTidilyInPolyTime (boxedDerivativePower B I) encBits encNat :=
  native_boundedKroneckerPower.comp (ComputableTidilyInPolyTime.unframe.prod
    ((hB.comp ComputableTidilyInPolyTime.unframe).prod (hI.comp ComputableTidilyInPolyTime.unframe)))
lemma native_boxedDerivativeDigit (B I : Word → ℕ)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat) :
    ComputableTidilyInPolyTime (boxedDerivativeDigit B I) encBits encNat :=
  binary_mod' (binary_div' (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame)
    (native_boxedDerivativePower B I hB hI)) (hB.comp ComputableTidilyInPolyTime.unframe)
lemma native_boxedDerivativeFactor (B I : Word → ℕ)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat) :
    ComputableTidilyInPolyTime (boxedDerivativeFactor B I) encBits encNat :=
  ite_decide (binary_lt' (binary_add' (native_boxedDerivativeDigit B I hB hI) (const 1))
    (hB.comp ComputableTidilyInPolyTime.unframe))
    (binary_add' (native_boxedDerivativeDigit B I hB hI) (const 1)) (const 0)
lemma native_boxedDerivativeSource (coeff : Word × ℕ → Word) (B I : Word → ℕ)
    (hCoeff : ComputableTidilyInPolyTime coeff (encPair encBits encNat) encBits)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat) :
    ComputableTidilyInPolyTime (boxedDerivativeSource coeff B I) encBits encBits :=
  hCoeff.comp (ComputableTidilyInPolyTime.unframe.prod
    (binary_add' (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame)
      (native_boxedDerivativePower B I hB hI)))
end APSCounting893.Main
end Component_7

section Component_8
set_option autoImplicit false
namespace APSCounting893.Main

def kroneckerExponent {n : ℕ} (B : ℕ) (e : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n,e i*B^i.val
lemma kroneckerExponent_succ {n : ℕ} (B : ℕ) (e : Fin (n+1) → ℕ) :
    kroneckerExponent B e=e 0+B*kroneckerExponent B (fun i : Fin n=>e i.succ) := by
  unfold kroneckerExponent
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  ring
lemma kroneckerExponent_injective {n : ℕ} (B : ℕ) (hB : 0 < B)
    (e f : Fin n → ℕ) (he : ∀ i,e i < B) (hf : ∀ i,f i < B)
    (h : kroneckerExponent B e=kroneckerExponent B f) : e=f := by
  induction n with
  | zero => funext i;exact Fin.elim0 i
  | succ n ih =>
    have he0 : e 0=f 0 := by
      have hh := congrArg (fun z : ℕ=>z%B) h
      simpa only [kroneckerExponent_succ,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (he 0),Nat.mod_eq_of_lt (hf 0)] using hh
    have ht : kroneckerExponent B (fun i : Fin n=>e i.succ)=
        kroneckerExponent B (fun i : Fin n=>f i.succ) := by
      rw [kroneckerExponent_succ,kroneckerExponent_succ,he0] at h
      exact Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel h)
    have hi := ih (fun i=>e i.succ) (fun i=>f i.succ) (fun i=>he i.succ) (fun i=>hf i.succ) ht
    funext i
    refine Fin.cases he0 (fun j=>congrFun hi j) i
lemma kroneckerExponent_lt {n : ℕ} (B : ℕ) (hB : 0 < B) (e : Fin n → ℕ)
    (he : ∀ i,e i < B) : kroneckerExponent B e < B^n := by
  induction n with
  | zero => simp [kroneckerExponent]
  | succ n ih =>
    rw [kroneckerExponent_succ,pow_succ]
    have ht := ih (fun i=>e i.succ) (fun i=>he i.succ)
    have hz := he 0
    nlinarith
end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
namespace APSCounting893.Main
noncomputable def boxedExponent {n : ℕ} (B t : ℕ) : Fin n →₀ ℕ:=
  Finsupp.equivFunOnFinite.symm (fun i=>t/B^i.val%B)
lemma boxedExponent_apply {n : ℕ} (B t : ℕ) (i : Fin n) :
    boxedExponent B t i=t/B^i.val%B := Finsupp.equivFunOnFinite_symm_apply_apply _ _
lemma kroneckerExponent_boxed {n : ℕ} (B t : ℕ) (ht : t < B^n) :
    kroneckerExponent B (boxedExponent (n:=n) B t)=t := by
  let a : Fin n → Fin B:=finFunctionFinEquiv.symm ⟨t,ht⟩
  have h:=congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply (⟨t,ht⟩ : Fin (B^n)))
  change (∑ i : Fin n,(t/B^i.val%B)*B^i.val)=t at h
  simpa only [boxedExponent,kroneckerExponent,Finsupp.equivFunOnFinite_symm_apply_apply] using h
lemma kroneckerExponent_add_single {n : ℕ} (B : ℕ) (e : Fin n →₀ ℕ) (i : Fin n) :
    kroneckerExponent B (e+Finsupp.single i 1 : Fin n →₀ ℕ)=kroneckerExponent B e+B^i.val := by
  classical
  simp only [kroneckerExponent,Finsupp.add_apply,add_mul,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [Finsupp.single_eq_of_ne hji]
  · simp
lemma boxedExponent_add_power {n : ℕ} (B t : ℕ) (hB : 0 < B)
    (ht : t < B^n) (i : Fin n)
    (hi : boxedExponent B t i+1 < B) :
    t+B^i.val < B^n ∧
      boxedExponent B (t+B^i.val)=boxedExponent B t+Finsupp.single i 1 := by
  classical
  have hBounds : ∀ j : Fin n,(boxedExponent B t+Finsupp.single i 1 : Fin n →₀ ℕ) j < B := by
    intro j
    by_cases he : j=i
    · subst j
      simpa only [Finsupp.add_apply,Finsupp.single_eq_same] using hi
    · simp only [Finsupp.add_apply,Finsupp.single_eq_of_ne he,add_zero,boxedExponent_apply]
      exact Nat.mod_lt _ hB
  have hIndex : kroneckerExponent B (boxedExponent B t+Finsupp.single i 1 : Fin n →₀ ℕ)=t+B^i.val := by
    rw [kroneckerExponent_add_single,kroneckerExponent_boxed B t ht]
  have hLt : t+B^i.val < B^n := by
    rw [←hIndex]
    exact kroneckerExponent_lt B hB _ hBounds
  refine ⟨hLt,?_⟩
  apply Finsupp.ext
  apply congrFun (kroneckerExponent_injective B hB _ _
    (fun j=>by rw [boxedExponent_apply];exact Nat.mod_lt _ hB)
    hBounds ?_)
  rw [kroneckerExponent_boxed B _ hLt,hIndex]
lemma boxed_partial_derivative_coefficient {R : Type} [CommRing R] {n : ℕ}
    (B : ℕ) (hB : 0 < B) (p : MvPolynomial (Fin n) R)
    (hSupport : ∀ e∈p.support,∀ i,e i < B)
    (t : ℕ) (ht : t < B^n) (i : Fin n) :
    (MvPolynomial.pderiv i p).coeff (boxedExponent B t)=
      if boxedExponent B t i+1 < B then
        ((boxedExponent B t i+1 : ℕ) : R)*p.coeff (boxedExponent B (t+B^i.val))
      else 0 := by
  classical
  rw [MvPolynomial.coeff_pderiv]
  split_ifs with hi
  · rw [(boxedExponent_add_power B t hB ht i hi).2]
    simp only [Nat.cast_add,Nat.cast_one]
    exact mul_comm _ _
  · have hZero : p.coeff (boxedExponent B t+Finsupp.single i 1)=0 := by
      apply MvPolynomial.notMem_support_iff.mp
      intro he
      have h:=hSupport _ he i
      simp only [Finsupp.add_apply,Finsupp.single_eq_same] at h
      exact hi h
    rw [hZero,zero_mul]
end APSCounting893.Main
end Component_9

section Component_10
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
end Component_10

section Component_11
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
end Component_11

section Component_12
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
end Component_12

section Component_13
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
end Component_13

section Component_14
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma native_scalar_product_with_retained_oracle
    (F : Word → ℕ) (N : Word → ℕ) (source : Word → Word) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hN : ComputableTidilyInPolyTime N encBits encNat)
    (hSource : ComputableTidilyInPolyTime source encBits encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+4443) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 3 true++x)=F x) ∧
      ∀ x,rationalNodeValue G (formulaNodeCode x [])=(N x : ℚ)*rationalNodeValue F (source x) := by
  let f : Word → ConstantFreeRationalFormula Word:=fun x=>
    .sum (N x) (fun _=>.input (source x))
  have hUniform : UniformRationalFormulaFamily f :=
    uniform_rational_formula_sum N (fun p : Word × ℕ=>p.1)
      (fun x=>.input (source x)) hN (fst encBits encNat)
      (uniform_native_input_formula source hSource)
  have hDepth : ∀ x,(f x).depth ≤ 1:=by intro x;simp [f,ConstantFreeRationalFormula.depth]
  let mag : Word × Word → Word:=fun p=>rationalNodeMagnitude p.2
  let sign : Word × Word → Word:=fun p=>rationalNodeSign p.2
  let den : Word × Word → Word:=fun p=>rationalNodeDenominator p.2
  have hm:=native_rationalNodeMagnitude.comp (snd encBits encBits)
  have hs:=native_rationalNodeSign.comp (snd encBits encBits)
  have hd:=native_rationalNodeDenominator.comp (snd encBits encBits)
  obtain ⟨G,C,D,hG,hGHeight,hGPos,hCarry,hValue⟩:=
    uniform_rational_formula_with_retained_oracle F f mag sign den 1 j c d
      hBits hHeight (fun x i=>hPositive i) hm hs hd hUniform hDepth
  refine ⟨G,C,D,?_,hGHeight,hGPos,hCarry,?_⟩
  · have hLevel : j+4+4439*1=j+4443:=by omega
    rw [hLevel] at hG
    exact hG
  · intro x
    have h:=hValue x
    change rationalNodeValue G (formulaNodeCode x [])=_ at h
    rw [h]
    simp only [f,ConstantFreeRationalFormula.eval,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    rfl
end APSCounting893.Main
end Component_14

section Component_15
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma boxed_derivative_coefficient_dictionary
    (F : Word → ℕ) (coeff : Word × ℕ → Word) (B I : Word → ℕ) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hCoeff : ComputableTidilyInPolyTime coeff (encPair encBits encNat) encBits)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+4443) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 3 true++x)=F x) ∧
      ∀ (x : Word) (n : ℕ) (p : MvPolynomial (Fin n) ℚ) (i : Fin n),
        n ≤ x.length → 0 < B x → I x=i.val →
        (∀ e∈p.support,∀ k,e k < B x) →
        (∀ t : Fin ((B x)^n),rationalNodeValue F (coeff (x,t.val))=
          p.coeff (boxedExponent (B x) t.val)) →
        ∀ t : Fin ((B x)^n),
          rationalNodeValue G (formulaNodeCode (frame x++t.val.bits) [])=
            (MvPolynomial.pderiv i p).coeff (boxedExponent (B x) t.val) := by
  obtain ⟨G,C,D,hG,hGHeight,hGPos,hCarry,hValue⟩:=
    native_scalar_product_with_retained_oracle F (boxedDerivativeFactor B I)
      (boxedDerivativeSource coeff B I) j c d hBits hHeight hPositive
        (native_boxedDerivativeFactor B I hB hI) (native_boxedDerivativeSource coeff B I hCoeff hB hI)
  refine ⟨G,C,D,hG,hGHeight,hGPos,hCarry,?_⟩
  intro x n p i hLen hBase hIndex hSupport hCoeffs t
  let w:=frame x++t.val.bits
  have hPow : boxedDerivativePower B I w=(B x)^i.val := by
    simp only [boxedDerivativePower,w,unframe_frame_append,hIndex]
    exact boundedKroneckerPower_of_le x (B x) i.val ((Nat.le_of_lt i.isLt).trans hLen)
  have hFactor : boxedDerivativeFactor B I w=
      if boxedExponent (B x) t.val i+1 < B x then boxedExponent (B x) t.val i+1 else 0 := by
    simp only [boxedDerivativeFactor,boxedDerivativeDigit,w,unframe_frame_append,
      dropFrame_frame_append,ofBits,Nat.foldr_bit_bits] at *
    rw [hPow]
    rfl
  have hSource : boxedDerivativeSource coeff B I w=coeff (x,t.val+(B x)^i.val) := by
    simp only [boxedDerivativeSource,w,unframe_frame_append,dropFrame_frame_append,
      ofBits,Nat.foldr_bit_bits]
    rw [hPow]
  change rationalNodeValue G (formulaNodeCode w [])=_
  rw [hValue,hFactor,hSource,boxed_partial_derivative_coefficient (B x) hBase p hSupport t.val t.isLt i]
  split_ifs with hDigit
  · have hBound:=(boxedExponent_add_power (B x) t.val hBase t.isLt i hDigit).1
    rw [hCoeffs ⟨t.val+(B x)^i.val,hBound⟩]
  · simp
end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
namespace APSCounting893.Main
lemma partial_derivative_support_box {R σ : Type} [CommSemiring R]
    (B : ℕ) (p : MvPolynomial σ R) (i : σ)
    (hSupport : ∀ e∈p.support,∀ k,e k < B) :
    ∀ e∈(MvPolynomial.pderiv i p).support,∀ k,e k < B := by
  intro e he k
  have hNe:=MvPolynomial.mem_support_iff.mp he
  rw [MvPolynomial.coeff_pderiv] at hNe
  have hCoeff : p.coeff (e+Finsupp.single i 1)≠0 := by
    intro hz
    rw [hz,zero_mul] at hNe
    exact hNe rfl
  have hBound:=hSupport _ (MvPolynomial.mem_support_iff.mpr hCoeff) k
  exact (Nat.le_add_right (e k) ((Finsupp.single i 1) k)).trans_lt hBound
end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma independent_grid_derivative_evaluation
    (F : Word → ℕ) (coeff : Word × ℕ → Word) (n B W I a : Word → ℕ) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hCoeff : ComputableTidilyInPolyTime coeff (encPair encBits encNat) encBits)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hW : ComputableTidilyInPolyTime W encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat)
    (ha : ComputableTidilyInPolyTime a encBits encNat) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+22209) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 12 true++x)=F x) ∧
      ∀ (x : Word) (p : MvPolynomial (Fin (n x)) ℚ) (i : Fin (n x)),
        n x ≤ x.length → 0 < B x → I x=i.val →
        (∀ e∈p.support,∀ k,e k < B x) →
        (∀ t : Fin ((B x)^(n x)),rationalNodeValue F (coeff (x,t.val))=
          p.coeff (Finsupp.equivFunOnFinite.symm (fun k=>t.val/(B x)^k.val%B x))) →
        rationalNodeValue G (formulaNodeCode x [])=
          MvPolynomial.eval (fun k : Fin (n x)=>(a x : ℚ)^((W x)^k.val))
            (MvPolynomial.pderiv i p) := by
  obtain ⟨J,cj,dj,hJ,hJHeight,hJPos,hJCarry,hDerivative⟩:=
    boxed_derivative_coefficient_dictionary F coeff B I j c d
      hBits hHeight hPositive hCoeff hB hI
  let source : Word × ℕ → Word:=fun q=>formulaNodeCode (frame q.1++q.2.bits) []
  have hWord : ComputableTidilyInPolyTime (fun q : Word × ℕ=>frame q.1++q.2.bits)
      (encPair encBits encNat) encBits :=
    bitsAppend ((bitsFrame encBits).comp (fst encBits encNat)) (natBits.comp (snd encBits encNat))
  have hSource : ComputableTidilyInPolyTime source (encPair encBits encNat) encBits :=
    native_formulaNodeCode.comp (hWord.prod (const (encMid:=encList encNat) []))
  obtain ⟨G,C,D,hG,hGHeight,hGPos,hGCarry,hValue⟩:=
    independent_grid_kronecker_evaluation_dictionary J source n B W a (j+4443) cj dj
      hJ hJHeight hJPos hSource hn hB hW ha
  refine ⟨G,C,D,?_,hGHeight,hGPos,?_,?_⟩
  · have hLevel : j+4443+17766=j+22209:=by omega
    rw [hLevel] at hG
    exact hG
  · intro x
    exact (hGCarry (List.replicate 3 true++x)).trans (hJCarry x)
  · intro x p i hLen hBase hIndex hSupport hCoeffs
    have h:=hValue x (MvPolynomial.pderiv i p) hLen
      (partial_derivative_support_box (B x) p i hSupport)
    apply h
    intro t
    exact hDerivative x (n x) p i hLen hBase hIndex hSupport hCoeffs t
end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma independent_grid_selected_jacobian_evaluation
    (F : Word → ℕ) (coeff : Word × (ℕ × ℕ) → Word) (m v B W a : Word → ℕ)
    (column : Word × ℕ → ℕ) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hCoeff : ComputableTidilyInPolyTime coeff (encPair encBits (encPair encNat encNat)) encBits)
    (hm : ComputableTidilyInPolyTime m encBits encNat)
    (hv : ComputableTidilyInPolyTime v encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hW : ComputableTidilyInPolyTime W encBits encNat)
    (ha : ComputableTidilyInPolyTime a encBits encNat)
    (hColumn : ComputableTidilyInPolyTime column (encPair encBits encNat) encNat)
    (hRows : ∀ x,m x ≤ x.length) (hVariables : ∀ x,v x ≤ x.length) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+31093) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 17 true++x)=F x) ∧
      ∀ (x : Word) (H : Fin (m x) → MvPolynomial (Fin (v x)) ℚ)
        (s : Fin (m x) → Fin (v x)),
        0 < B x → (∀ k,column (x,k.val)=(s k).val) →
        (∀ i,∀ e∈(H i).support,∀ k,e k < B x) →
        (∀ (i : Fin (m x)) (t : Fin ((B x)^(v x))),
          rationalNodeValue F (coeff (x,(i.val,t.val)))=
            (H i).coeff (Finsupp.equivFunOnFinite.symm (fun k=>t.val/(B x)^k.val%B x))) →
        rationalNodeValue G (formulaNodeCode x [])=
          MvPolynomial.eval (fun k : Fin (v x)=>(a x : ℚ)^((W x)^k.val))
            (Matrix.of (fun i k : Fin (m x)=>MvPolynomial.pderiv (s k) (H i))).det := by
  let v' : Word → ℕ:=fun y=>v (unframe y)
  let B' : Word → ℕ:=fun y=>B (unframe y)
  let W' : Word → ℕ:=fun y=>W (unframe y)
  let a' : Word → ℕ:=fun y=>a (unframe y)
  let I : Word → ℕ:=fun y=>column (unframe y,jacobianEntryColumn y)
  have hI : ComputableTidilyInPolyTime I encBits encNat:=
    hColumn.comp (ComputableTidilyInPolyTime.unframe.prod native_jacobianEntryColumn)
  obtain ⟨J,cj,dj,hJ,hJHeight,hJPos,hJCarry,hDerivative⟩:=
    independent_grid_derivative_evaluation F
      (jacobianCoefficientSource coeff) v' B' W' I a' j c d
      hBits hHeight hPositive (native_jacobianCoefficientSource coeff hCoeff)
      (hv.comp ComputableTidilyInPolyTime.unframe) (hB.comp ComputableTidilyInPolyTime.unframe)
      (hW.comp ComputableTidilyInPolyTime.unframe) hI (ha.comp ComputableTidilyInPolyTime.unframe)
  let entry : Word × (ℕ × ℕ) → Word:=fun q=>formulaNodeCode (jacobianEntryWord q) []
  have hEntry : ComputableTidilyInPolyTime entry
      (encPair encBits (encPair encNat encNat)) encBits :=
    native_formulaNodeCode.comp (native_jacobianEntryWord.prod (const (encMid:=encList encNat) []))
  obtain ⟨G,C,D,hG,hGHeight,hGPos,hGCarry,hValue⟩:=
    determinant_evaluation_with_retained_oracle J m entry (j+22209) cj dj
      hJ hJHeight hJPos hm hEntry hRows
  refine ⟨G,C,D,?_,hGHeight,hGPos,?_,?_⟩
  · have hLevel : j+22209+8884=j+31093:=by omega
    rw [hLevel] at hG
    exact hG
  · intro x
    exact (hGCarry (List.replicate 12 true++x)).trans (hJCarry x)
  · intro x H s hBase hSelected hSupport hCoeffs
    have hEntries (i k : Fin (m x)) :
        rationalNodeValue J (entry (x,(i.val,k.val)))=
          MvPolynomial.eval (fun u : Fin (v x)=>(a x : ℚ)^((W x)^u.val))
            (MvPolynomial.pderiv (s k) (H i)) := by
      let y:=jacobianEntryWord (x,(i.val,k.val))
      obtain ⟨hRoot,hRow,hCol⟩:=jacobian_entry_word_decode x i.val k.val
      let Spec (root : Word) : Prop:=
        ∀ (p : MvPolynomial (Fin (v root)) ℚ) (u : Fin (v root)),
          v root ≤ y.length → 0 < B root → I y=u.val →
          (∀ e∈p.support,∀ k,e k < B root) →
          (∀ t : Fin ((B root)^(v root)),
            rationalNodeValue F (jacobianCoefficientSource coeff (y,t.val))=
              p.coeff (Finsupp.equivFunOnFinite.symm (fun k=>t.val/(B root)^k.val%B root))) →
          rationalNodeValue J (formulaNodeCode y [])=
            MvPolynomial.eval (fun k : Fin (v root)=>(a root : ℚ)^((W root)^k.val))
              (MvPolynomial.pderiv u p)
      have hSpec : Spec (unframe y):=hDerivative y
      have h : Spec x:=Eq.mp (congrArg Spec hRoot) hSpec
      have hLen : v x ≤ y.length:=(hVariables x).trans (jacobian_entry_word_length x i.val k.val)
      have hChoice : I y=(s k).val := by
        dsimp only [I]
        rw [show unframe y=x from hRoot,show jacobianEntryColumn y=k.val from hCol]
        exact hSelected k
      have hData : ∀ t : Fin ((B x)^(v x)),
          rationalNodeValue F (jacobianCoefficientSource coeff (y,t.val))=
            (H i).coeff (Finsupp.equivFunOnFinite.symm (fun u=>t.val/(B x)^u.val%B x)) := by
        intro t
        simp only [jacobianCoefficientSource,y,jacobianEntryWord,jacobianEntryRow,
          unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits]
        exact hCoeffs i t
      exact h (H i) (s k) hLen hBase hChoice (hSupport i) hData
    have hOut:=hValue x
    change rationalNodeValue G (formulaNodeCode x [])=_ at hOut
    rw [hOut]
    have hMat : (Matrix.of (fun i k : Fin (m x)=>rationalNodeValue J (entry (x,(i.val,k.val)))))=
        Matrix.of (fun i k : Fin (m x)=>MvPolynomial.eval
          (fun u : Fin (v x)=>(a x : ℚ)^((W x)^u.val)) (MvPolynomial.pderiv (s k) (H i))) := by
      apply Matrix.ext
      intro i k
      exact hEntries i k
    rw [hMat]
    symm
    rw [RingHom.map_det]
    rfl
end APSCounting893.Main
end Component_18

section Component_19
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma independent_grid_local_selected_jacobian_evaluation
    (F : Word → ℕ) (coeff : Word × (ℕ × ℕ) → Word) (m v B W a : Word → ℕ)
    (column : Word × ℕ → ℕ) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hCoeff : ComputableTidilyInPolyTime coeff (encPair encBits (encPair encNat encNat)) encBits)
    (hm : ComputableTidilyInPolyTime m encBits encNat)
    (hv : ComputableTidilyInPolyTime v encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hW : ComputableTidilyInPolyTime W encBits encNat)
    (ha : ComputableTidilyInPolyTime a encBits encNat)
    (hColumn : ComputableTidilyInPolyTime column (encPair encBits encNat) encNat) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+31093) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 17 true++x)=F x) ∧
      ∀ (x : Word) (H : Fin (m x) → MvPolynomial (Fin (v x)) ℚ)
        (s : Fin (m x) → Fin (v x)),
        m x ≤ x.length → v x ≤ x.length →
        0 < B x → (∀ k,column (x,k.val)=(s k).val) →
        (∀ i,∀ e∈(H i).support,∀ k,e k < B x) →
        (∀ (i : Fin (m x)) (t : Fin ((B x)^(v x))),
          rationalNodeValue F (coeff (x,(i.val,t.val)))=
            (H i).coeff (Finsupp.equivFunOnFinite.symm (fun k=>t.val/(B x)^k.val%B x))) →
        rationalNodeValue G (formulaNodeCode x [])=
          MvPolynomial.eval (fun k : Fin (v x)=>(a x : ℚ)^((W x)^k.val))
            (Matrix.of (fun i k : Fin (m x)=>MvPolynomial.pderiv (s k) (H i))).det := by
  let mc : Word → ℕ:=fun x=>min (m x) x.length
  let vc : Word → ℕ:=fun x=>min (v x) x.length
  have hLength:=unary_to_binary.comp length_bits
  have hmc : ComputableTidilyInPolyTime mc encBits encNat := by
    apply (ite_decide (binary_le' hm hLength) hm hLength).of_enc_eq
    intro x
    by_cases hx : m x ≤ x.length
    · simp only [Function.comp_apply,mc,hx,ite_true,min_eq_left hx]
    · simp only [Function.comp_apply,mc,hx,ite_false,min_eq_right (by omega : x.length ≤ m x)]
  have hvc : ComputableTidilyInPolyTime vc encBits encNat := by
    apply (ite_decide (binary_le' hv hLength) hv hLength).of_enc_eq
    intro x
    by_cases hx : v x ≤ x.length
    · simp only [Function.comp_apply,vc,hx,ite_true,min_eq_left hx]
    · simp only [Function.comp_apply,vc,hx,ite_false,min_eq_right (by omega : x.length ≤ v x)]
  obtain ⟨G,C,D,hG,hGHeight,hGPos,hCarry,hValue⟩:=
    independent_grid_selected_jacobian_evaluation F coeff mc vc B W a column j c d
      hBits hHeight hPositive hCoeff hmc hvc hB hW ha hColumn
      (fun x=>Nat.min_le_right _ _) (fun x=>Nat.min_le_right _ _)
  refine ⟨G,C,D,hG,hGHeight,hGPos,hCarry,?_⟩
  intro x H s hM hV hBase hSelected hSupport hCoeffs
  let Spec (dims : ℕ × ℕ) : Prop :=
    ∀ (H : Fin dims.1 → MvPolynomial (Fin dims.2) ℚ)
      (s : Fin dims.1 → Fin dims.2),
      0 < B x → (∀ k,column (x,k.val)=(s k).val) →
      (∀ i,∀ e∈(H i).support,∀ k,e k < B x) →
      (∀ (i : Fin dims.1) (t : Fin ((B x)^dims.2)),
        rationalNodeValue F (coeff (x,(i.val,t.val)))=
          (H i).coeff (Finsupp.equivFunOnFinite.symm (fun k=>t.val/(B x)^k.val%B x))) →
      rationalNodeValue G (formulaNodeCode x [])=
        MvPolynomial.eval (fun k : Fin dims.2=>(a x : ℚ)^((W x)^k.val))
          (Matrix.of (fun i k : Fin dims.1=>MvPolynomial.pderiv (s k) (H i))).det
  have hSpec : Spec (mc x,vc x):=hValue x
  have hDims : (mc x,vc x)=(m x,v x):=Prod.ext (Nat.min_eq_left hM) (Nat.min_eq_left hV)
  have hDecoded : Spec (m x,v x):=Eq.mp (congrArg Spec hDims) hSpec
  exact hDecoded H s hBase hSelected hSupport hCoeffs
end APSCounting893.Main
end Component_19

section Component_20
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

def fastUnaryPrefix (w : Word) : Option (ℕ × Word):=
  let n:=w.idxOf false
  if n < w.length then some (n,w.drop (n+1)) else none

lemma fastUnaryPrefix_eq_readUnary (w : Word) : fastUnaryPrefix w=readUnary w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false => simp [fastUnaryPrefix,readUnary]
    | true =>
      unfold fastUnaryPrefix at ih ⊢
      simp only [List.idxOf_cons_ne w (show (true:Bool)≠false by decide),List.length_cons]
      rw [readUnary,←ih]
      by_cases h : w.idxOf false < w.length
      · simp [h,List.drop_succ_cons]
      · simp [h,List.drop_succ_cons]

lemma native_fastUnaryPrefix :
    Turing.MultiTapeTM.ComputableTidilyInPolyTime fastUnaryPrefix Turing.MultiTapeTM.encBits
      (Turing.MultiTapeTM.encOption (Turing.MultiTapeTM.encPair Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encBits)) := by
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hlist := bitsToList
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hidx : ComputableTidilyInPolyTime (fun w : Word=>w.idxOf false) encBits encUnary :=
    (idxOf encBool).comp (hlist.prod (const false))
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hlen : ComputableTidilyInPolyTime (fun w : Word=>w.length) encBits encUnary:=length_bits
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hnext := unary_add.comp (hidx.prod (const 1))
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hrest := bitsDropWithInput (id' (encIn:=encBits)) hnext
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hguard := binary_lt' (unary_to_binary.comp hidx) (unary_to_binary.comp hlen)
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  have hsome := (optionSome (encPair encUnary encBits)).comp (hidx.prod hrest)
  open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime in
  exact hguard.ite_decide hsome (const none)

end APSCounting893.Main
end Component_20

section Component_21
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma apsCanonicalBits_append_singleton (w : Word) (b : Bool) : canonicalBits (w++[b])=b := by
  induction w with
  | nil => rfl
  | cons a w ih => cases w with
    | nil => rfl
    | cons c w => exact ih

lemma apsCanonicalBits_reverse_getD (w : Word) : canonicalBits w=w.reverse.getD 0 true := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih => simp [apsCanonicalBits_append_singleton]

lemma native_apsCanonicalBits : ComputableTidilyInPolyTime canonicalBits encBits encBool := by
  have hh:=bitsGetDWithInput bitsReverse (const 0) true
  apply hh.of_enc_eq
  intro w
  rw [apsCanonicalBits_reverse_getD]


def fastBinaryPayload (p : ℕ × Word) : Option (ℕ × Word):=
  if p.1 ≤ p.2.length then
    if canonicalBits (p.2.take p.1) then some (ofBits (p.2.take p.1),p.2.drop p.1) else none
  else none

lemma native_fastBinaryPayload : ComputableTidilyInPolyTime fastBinaryPayload
    (encPair encUnary encBits) (encOption (encPair encNat encBits)) := by
  have hn:=fst encUnary encBits
  have hw:=snd encUnary encBits
  have hlength:=length_bits.comp hw
  have hguard:=binary_le' (unary_to_binary.comp hn) (unary_to_binary.comp hlength)
  have htake:=bitsTakeWithInput hw hn
  have hdrop:=bitsDropWithInput hw hn
  have hvalue:=bitsToNat.comp htake
  have hcanon:=native_apsCanonicalBits.comp htake
  have hsome:=(optionSome (encPair encNat encBits)).comp (hvalue.prod hdrop)
  have hinner:=hcanon.cond hsome (const none)
  exact hguard.ite_decide hinner (const none)

lemma fastBinaryPayload_eq (p : ℕ × Word) : fastBinaryPayload p=
    if p.1 ≤ p.2.length then
      if canonicalBits (p.2.take p.1) then some (bitsValue (p.2.take p.1),p.2.drop p.1) else none
    else none := rfl

end APSCounting893.Main
end Component_21

section Component_22
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_decodeNat : ComputableTidilyInPolyTime decodeNat encBits
    (encOption (encPair encNat encBits)) := by
  have hbody:=native_fastBinaryPayload.comp (snd encBits (encPair encUnary encBits))
  have hh:=optionElimWithInput (body:=fun (_ : Word) (p : ℕ × Word)=>fastBinaryPayload p)
    native_fastUnaryPrefix (const (none : Option (ℕ × Word))) hbody
  apply hh.of_enc_eq
  intro w
  rw [fastUnaryPrefix_eq_readUnary]
  unfold decodeNat
  cases hp : readUnary w with
  | none => rfl
  | some p =>
    simp only [Option.elim_some,fastBinaryPayload_eq]
    rfl

end APSCounting893.Main
end Component_22

section Component_23
set_option autoImplicit false
set_option maxHeartbeats 4000000

section CodecPart_0

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

lemma unaryPrefix_append_injective (a b : ℕ) (u v : Word)
    (h : List.replicate a true ++ false :: u = List.replicate b true ++ false :: v) :
    a = b ∧ u = v := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => simpa using h
      | succ b => simp [List.replicate_succ] at h
  | succ a ih =>
      cases b with
      | zero => simp [List.replicate_succ] at h
      | succ b =>
          simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
          obtain ⟨hab, huv⟩ := ih b h
          exact ⟨congrArg Nat.succ hab, huv⟩

lemma nat_bits_fold (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih => simp only [Nat.bits_append_bit n b hn, List.foldr_cons, ih]

lemma encodeNat_append_injective (a b : ℕ) (u v : Word)
    (h : encodeNat a ++ u = encodeNat b ++ v) : a = b ∧ u = v := by
  have hh : List.replicate a.bits.length true ++ false :: (a.bits ++ u) =
      List.replicate b.bits.length true ++ false :: (b.bits ++ v) := by
    simpa only [encodeNat, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using h
  obtain ⟨hlen, hsuffix⟩ := unaryPrefix_append_injective _ _ _ _ hh
  have hbits : a.bits = b.bits := by
    have ht := congrArg (List.take a.bits.length) hsuffix
    rw [List.take_left] at ht
    rwa [hlen, List.take_left] at ht
  have hab : a = b := by
    have ht := congrArg (List.foldr Nat.bit 0) hbits
    simpa only [nat_bits_fold] using ht
  subst b
  exact ⟨rfl, List.append_cancel_left hsuffix⟩

lemma encodeNatList_append_injective (l l' : List ℕ) (u v : Word)
    (h : encodeList encodeNat l ++ u = encodeList encodeNat l' ++ v) : l = l' ∧ u = v := by
  have hh : encodeNat l.length ++ (l.flatMap encodeNat ++ u) =
      encodeNat l'.length ++ (l'.flatMap encodeNat ++ v) := by simpa only [encodeList, List.append_assoc] using h
  obtain ⟨hlen, hsuffix⟩ := encodeNat_append_injective _ _ _ _ hh
  clear h hh
  induction l generalizing l' with
  | nil =>
      have hl' : l' = [] := List.length_eq_zero_iff.mp hlen.symm
      subst l'
      exact ⟨rfl, hsuffix⟩
  | cons a l ih =>
      cases l' with
      | nil => simp at hlen
      | cons b l' =>
          have hh : encodeNat a ++ (l.flatMap encodeNat ++ u) =
              encodeNat b ++ (l'.flatMap encodeNat ++ v) := by
            simpa only [List.flatMap_cons, List.append_assoc] using hsuffix
          obtain ⟨hab, hs⟩ := encodeNat_append_injective _ _ _ _ hh
          obtain ⟨hll, huv⟩ := ih l' (Nat.succ.inj hlen) hs
          exact ⟨congrArg₂ List.cons hab hll, huv⟩

lemma coefficientPart_append_injective (p p' : CoefficientPart) (u v : Word)
    (h : p.encode ++ u = p'.encode ++ v) : p = p' ∧ u = v := by
  cases p <;> cases p' <;> simp_all [CoefficientPart.encode]

lemma coefficientQuery_injective {k : ℕ}
    (x x' : Word) (e e' : Fin (k + 1) →₀ ℕ) (part part' : CoefficientPart) (q q' : ℕ)
    (h : coefficientQuery x e part q = coefficientQuery x' e' part' q') :
    x = x' ∧ e = e' ∧ part = part' ∧ q = q' := by
  have hh := encodeNat_append_injective x.length x'.length
    (x ++ encodeList encodeNat (List.ofFn (fun i => e i)) ++ part.encode ++ encodeNat q)
    (x' ++ encodeList encodeNat (List.ofFn (fun i => e' i)) ++ part'.encode ++ encodeNat q')
    (by simpa only [coefficientQuery, List.append_assoc] using h)
  have hx : x = x' := by
    have ht := congrArg (List.take x.length) hh.2
    simp only [List.append_assoc] at ht
    rw [List.take_left] at ht
    rwa [hh.1, List.take_left] at ht
  subst x'
  have hs := List.append_cancel_left (show
    x ++ (encodeList encodeNat (List.ofFn (fun i => e i)) ++ part.encode ++ encodeNat q) =
    x ++ (encodeList encodeNat (List.ofFn (fun i => e' i)) ++ part'.encode ++ encodeNat q') from
      by simpa only [List.append_assoc] using hh.2)
  obtain ⟨helist, hs⟩ := encodeNatList_append_injective _ _
    (part.encode ++ encodeNat q) (part'.encode ++ encodeNat q')
    (by simpa only [List.append_assoc] using hs)
  have he : e = e' := by
    apply Finsupp.ext
    intro i
    exact congrFun (List.ofFn_injective helist) i
  obtain ⟨hpart, hq⟩ := coefficientPart_append_injective _ _ _ _ hs
  have hq' : q = q' := (encodeNat_append_injective q q' [] [] (by simpa using hq)).1
  exact ⟨rfl, he, hpart, hq'⟩

lemma coefficientBitLanguage_query_iff {k : ℕ} (rho : CoefficientRepresentation k)
    (x : Word) (e : Fin (k + 1) →₀ ℕ) (part : CoefficientPart) (q : ℕ) :
    CoefficientBitLanguage rho (coefficientQuery x e part q) ↔ representationBit (rho x e) part q = true := by
  constructor
  · rintro ⟨x', e', part', q', h, hb⟩
    obtain ⟨hx, he, hp, hq⟩ := coefficientQuery_injective _ _ _ _ _ _ _ _ h
    subst x'; subst e'; subst part'; subst q'
    exact hb
  · intro h
    exact ⟨x, e, part, q, rfl, h⟩

end APSCounting893.Main
end CodecPart_0

section CodecPart_1

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace APSCounting893.Main

def incrementBits : Word → Word
  | [] => [true]
  | false :: w => true :: w
  | true :: w => false :: incrementBits w

lemma incrementBits_length_le (w : Word) : (incrementBits w).length ≤ w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [incrementBits] <;> omega

lemma incrementBits_nat_bits (n : ℕ) : incrementBits n.bits = (n + 1).bits := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
      cases b with
      | false =>
          rw [Nat.bits_append_bit n false hn]
          have heq : Nat.bit false n + 1 = Nat.bit true n := by simp [Nat.bit_val]
          rw [heq, Nat.bits_append_bit n true (by intro; rfl)]
          rfl
      | true =>
          rw [Nat.bits_append_bit n true hn]
          change false :: incrementBits n.bits = _
          rw [ih]
          have heq : Nat.bit true n + 1 = Nat.bit false (n + 1) := by simp [Nat.bit_val]; omega
          rw [heq, Nat.bits_append_bit (n + 1) false (by intro h; omega)]

lemma incrementBits_ne_nil (w : Word) : incrementBits w ≠ [] := by
  cases w with
  | nil => decide
  | cons b w => cases b <;> simp [incrementBits]

lemma canonicalBits_tail (b : Bool) (w : Word) (h : canonicalBits (b :: w) = true) :
    canonicalBits w = true := by
  cases w <;> simpa [canonicalBits] using h

lemma bitsValue_pos_of_canonical {w : Word} (h : canonicalBits w = true) (hne : w ≠ []) :
    0 < bitsValue w := by
  induction w with
  | nil => exact (hne rfl).elim
  | cons b w ih =>
      cases w with
      | nil =>
          have hb : b = true := h
          subst b
          decide
      | cons c w =>
          have ht : 0 < bitsValue (c :: w) := ih (canonicalBits_tail b _ h) (by simp)
          cases b <;> simp only [bitsValue, List.foldr_cons, Nat.bit_val] at ht ⊢ <;> omega

lemma bitsValue_bits_of_canonical (w : Word) (h : canonicalBits w = true) :
    (bitsValue w).bits = w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
      have hw := canonicalBits_tail b w h
      change (Nat.bit b (bitsValue w)).bits = b :: w
      rw [Nat.bits_append_bit (bitsValue w) b]
      · rw [ih hw]
      · intro hn
        by_cases hz : w = []
        · subst w
          exact h
        · exact ((bitsValue_pos_of_canonical hw hz).ne' hn).elim

lemma canonicalBits_nat_bits (n : ℕ) : canonicalBits n.bits = true := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
      rw [Nat.bits_append_bit n b hn]
      by_cases hz : n = 0
      · subst n
        exact hn rfl
      · have hnil : n.bits ≠ [] := by
          intro heq
          have hv := nat_bits_fold n
          rw [heq] at hv
          exact hz hv.symm
        cases hw : n.bits with
        | nil => exact (hnil hw).elim
        | cons c w => simpa [canonicalBits, hw] using ih

lemma canonicalBits_append_singleton (w : Word) (b : Bool) : canonicalBits (w ++ [b]) = b := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      cases w with
      | nil => rfl
      | cons c w => exact ih

lemma canonicalBits_eq_reverse_headD (w : Word) : canonicalBits w = w.reverse.headD true := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w b ih => simp [canonicalBits_append_singleton]

lemma nat_bits_reverse_head (n : ℕ) : n.bits.reverse.headD true = true := by
  rw [← canonicalBits_eq_reverse_headD, canonicalBits_nat_bits]

end APSCounting893.Main
end CodecPart_1

section CodecPart_2

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace APSCounting893.Main

lemma readUnary_code (k : ℕ) (rest : Word) :
    readUnary (List.replicate k true ++ false :: rest) = some (k, rest) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, readUnary, ih, Option.map_some]

lemma readUnary_inverse (w : Word) (k : ℕ) (rest : Word) (h : readUnary w = some (k, rest)) :
    w = List.replicate k true ++ false :: rest := by
  induction w generalizing k rest with
  | nil => simp [readUnary] at h
  | cons b w ih =>
      cases b with
      | false =>
          have heq : (0, w) = (k, rest) := by simpa [readUnary] using h
          cases heq
          rfl
      | true =>
          cases hw : readUnary w with
          | none => simp [readUnary, hw] at h
          | some p =>
              have heq : (p.1 + 1, p.2) = (k, rest) := by simpa [readUnary, hw] using h
              obtain ⟨hk, hr⟩ := Prod.mk.inj heq
              subst k
              rw [← hr, ih p.1 p.2 hw]
              simp [List.replicate_succ]

lemma decodeNat_code (n : ℕ) (rest : Word) : decodeNat (encodeNat n ++ rest) = some (n, rest) := by
  have hw : encodeNat n ++ rest = List.replicate n.bits.length true ++ false :: (n.bits ++ rest) := by
    simp [encodeNat, List.append_assoc]
  rw [hw]
  simp [decodeNat, readUnary_code, List.take_left, canonicalBits_nat_bits, bitsValue, nat_bits_fold]

lemma decodeNat_inverse (w : Word) (n : ℕ) (rest : Word) (h : decodeNat w = some (n, rest)) :
    w = encodeNat n ++ rest := by
  cases hu : readUnary w with
  | none => simp [decodeNat, hu] at h
  | some p =>
      have hw := readUnary_inverse w p.1 p.2 hu
      by_cases hlen : p.1 ≤ p.2.length
      · by_cases hc : canonicalBits (p.2.take p.1) = true
        · have heq : (bitsValue (p.2.take p.1), p.2.drop p.1) = (n, rest) := by
            simpa [decodeNat, hu, hlen, hc] using h
          obtain ⟨hn, hr⟩ := Prod.mk.inj heq
          have hb : n.bits = p.2.take p.1 := by rw [← hn]; exact bitsValue_bits_of_canonical _ hc
          have hk : n.bits.length = p.1 := by rw [hb, List.length_take, Nat.min_eq_left hlen]
          rw [hw]
          simp only [encodeNat, hk]
          rw [hb, ← hr]
          simp [List.append_assoc]
        · simp [decodeNat, hu, hlen, hc] at h
      · simp [decodeNat, hu, hlen] at h

lemma readUnary_none_iff (w : Word) : readUnary w = none ↔ w = List.replicate w.length true := by
  induction w with
  | nil => simp [readUnary]
  | cons b w ih =>
      cases b with
      | false => simp [readUnary, List.replicate_succ]
      | true => simpa [readUnary, List.replicate_succ] using ih

lemma readUnary_length (w : Word) (k : ℕ) (rest : Word) (h : readUnary w = some (k, rest)) :
    w.length = k + 1 + rest.length := by
  rw [readUnary_inverse w k rest h]
  simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

end APSCounting893.Main
end CodecPart_2
end Component_23

section Component_24
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace APSCounting893.Main
open Cslib.BitString
open Turing.MultiTapeTM

lemma ofBits_eq_lsbValue (w : Word) : ofBits w=lsbValue w := by
  exact (lsbValue_eq_foldr_bit w).symm

lemma words_below_threshold_ncard (s t : ℕ) (ht : t ≤ 2^s) :
    Set.ncard {w : Word | w.length=s ∧ ofBits w < t}=t := by
  have he : {w : Word | w.length=s ∧ ofBits w < t}=
      lowBits s '' {n : ℕ | n < t} := by
    ext w
    constructor
    · rintro ⟨hlen,hval⟩
      refine ⟨ofBits w,hval,?_⟩
      rw [ofBits_eq_lsbValue,←hlen,lowBits_lsbValue]
    · rintro ⟨n,hn,rfl⟩
      refine ⟨length_lowBits _ _,?_⟩
      rw [ofBits_eq_lsbValue,lsbValue_lowBits (hn.trans_le ht)]
      exact hn
  have hi : Set.InjOn (lowBits s) {n : ℕ | n < t} := by
    intro n hn m hm he
    have hv := congrArg lsbValue he
    simpa only [lsbValue_lowBits (hn.trans_le ht),lsbValue_lowBits (hm.trans_le ht)] using hv
  rw [he,hi.ncard_image]
  have hr : {n : ℕ | n < t}=(Finset.range t : Set ℕ) := by ext n;simp
  rw [hr]
  simp

lemma words_fixed_length_ncard (s : ℕ) : Set.ncard {w : Word | w.length=s}=2^s := by
  have he : {w : Word | w.length=s}={w : Word | w.length=s ∧ ofBits w < 2^s} := by
    ext w
    constructor
    · intro h
      have hlen : w.length=s := h
      exact ⟨h,by simpa only [hlen,ofBits] using Nat.foldr_bit_lt w⟩
    · exact And.left
  rw [he,words_below_threshold_ncard s (2^s) le_rfl]

lemma words_at_least_threshold_ncard (s t : ℕ) :
    Set.ncard {w : Word | w.length=s ∧ t ≤ ofBits w}=2^s-t := by
  classical
  let U : Set Word := {w | w.length=s}
  let V : Set Word := {w | w.length=s ∧ ofBits w < t}
  have hu : U.Finite := by
    apply Set.finite_of_ncard_ne_zero
    apply Nat.ne_of_gt
    rw [show U={w : Word | w.length=s} by rfl,words_fixed_length_ncard]
    positivity
  have hv : V ⊆ U := fun _ h => h.1
  have he : {w : Word | w.length=s ∧ t ≤ ofBits w}=U\V := by ext w;simp [U,V];omega
  rw [he,Set.ncard_sdiff hv (hu.subset hv),show U={w : Word | w.length=s} by rfl,words_fixed_length_ncard]
  by_cases ht : t ≤ 2^s
  · rw [show V={w : Word | w.length=s ∧ ofBits w < t} by rfl,words_below_threshold_ncard s t ht]
  · have hV : V=U := by
      ext w
      constructor
      · exact fun h => h.1
      · intro h;refine ⟨h,?_⟩
        have hlen : w.length=s := h
        have hb : ofBits w < 2^s := by simpa only [hlen,ofBits] using Nat.foldr_bit_lt w
        omega
    rw [hV,show U={w : Word | w.length=s} by rfl,words_fixed_length_ncard]
    omega

end APSCounting893.Main
end Component_24

section Component_25
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma naturalBitQuery_correct (F : Word → ℕ) (x : Word) (q : ℕ) :
    NaturalBitLanguage F (naturalBitQuery x q) ↔ (F x).testBit q=true := by
  constructor
  · rintro ⟨y,r,he,hbit⟩
    have hframe := Turing.MultiTapeTM.frame_append_inj he
    have hy : x=y := hframe.1
    have hq : q=r := (encodeNat_append_injective q r [] [] (by simpa only [List.append_nil] using hframe.2)).1
    simpa only [hy,hq] using hbit
  · intro h;exact ⟨x,q,rfl,h⟩

end APSCounting893.Main
end Component_25

section Component_26
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def parseNaturalBitQuery (z : Word) : Option (Word × ℕ) :=
  (decodeNat (Turing.MultiTapeTM.dropFrame z)).bind fun qr =>
    if qr.2=[] ∧ z=Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe z)++Turing.MultiTapeTM.dropFrame z
      then some (Turing.MultiTapeTM.unframe z,qr.1) else none

lemma native_parseNaturalBitQuery : ComputableTidilyInPolyTime parseNaturalBitQuery encBits
    (encOption (encPair encBits encNat)) := by
  have hdecode := native_decodeNat.comp ComputableTidilyInPolyTime.dropFrame
  have hs := fst encBits (encPair encNat encBits)
  have hqr := snd encBits (encPair encNat encBits)
  have htail := decide_eq' hqr.snd' (const [])
  have hcode := bitsAppend ((bitsFrame encBits).comp (ComputableTidilyInPolyTime.unframe.comp hs))
    (ComputableTidilyInPolyTime.dropFrame.comp hs)
  have hguard := decide_and htail (decide_eq' hs hcode)
  have hresult := (optionSome (encPair encBits encNat)).comp
    ((ComputableTidilyInPolyTime.unframe.comp hs).prod hqr.fst')
  have hbody := ite_decide hguard hresult (const (none : Option (Word × ℕ)))
  have hh := optionElimWithInput
    (body:=fun (z : Word) (qr : ℕ × Word) =>
      if qr.2=[] ∧ z=Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe z)++Turing.MultiTapeTM.dropFrame z
        then some (Turing.MultiTapeTM.unframe z,qr.1) else none)
    hdecode (const (none : Option (Word × ℕ))) hbody
  apply hh.of_enc_eq
  intro z
  unfold parseNaturalBitQuery
  dsimp only [Function.comp_apply]
  cases decodeNat (Turing.MultiTapeTM.dropFrame z) <;> rfl

lemma parseNaturalBitQuery_code (x : Word) (q : ℕ) :
    parseNaturalBitQuery (naturalBitQuery x q)=some (x,q) := by
  simp only [parseNaturalBitQuery,naturalBitQuery,unframe_frame_append,dropFrame_frame_append]
  have hd : decodeNat (encodeNat q)=some (q,[]) := by simpa only [List.append_nil] using decodeNat_code q []
  rw [hd]
  simp

lemma parseNaturalBitQuery_inverse (z x : Word) (q : ℕ)
    (hp : parseNaturalBitQuery z=some (x,q)) : z=naturalBitQuery x q := by
  unfold parseNaturalBitQuery at hp
  cases hd : decodeNat (Turing.MultiTapeTM.dropFrame z) with
  | none => simp only [hd,Option.bind_none] at hp;cases hp
  | some qr =>
    simp only [hd,Option.bind_some] at hp
    by_cases h : qr.2=[] ∧ z=Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe z)++Turing.MultiTapeTM.dropFrame z
    · rw [if_pos h] at hp
      have heq : (Turing.MultiTapeTM.unframe z,qr.1)=(x,q) := Option.some.inj hp
      have hx : Turing.MultiTapeTM.unframe z=x := congrArg Prod.fst heq
      have hq : qr.1=q := congrArg Prod.snd heq
      have ht := decodeNat_inverse _ _ _ hd
      rw [h.1,List.append_nil] at ht
      unfold naturalBitQuery
      calc
        z=Turing.MultiTapeTM.frame (Turing.MultiTapeTM.unframe z)++Turing.MultiTapeTM.dropFrame z := h.2
        _=Turing.MultiTapeTM.frame x++encodeNat q := by rw [hx,ht,hq]
    · rw [if_neg h] at hp
      cases hp


end APSCounting893.Main
end Component_26

section Component_27
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_binary_bit_read : ComputableTidilyInPolyTime
    (fun x : ℕ × ℕ => x.1.testBit x.2) (encPair encNat encNat) encBool := by
  have hs := Turing.MultiTapeTM.ComputableInPolyTime.binary_shiftRight.tidy
  have hm := binary_mod' hs (const 2)
  have hh := decide_eq' hm (const 1)
  apply hh.of_enc_eq
  intro x
  simp only [Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow,Function.comp_apply]

end APSCounting893.Main
end Component_27

section Component_28

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
namespace APSCounting893.Main

noncomputable def haltMachine (b : Bool) : OracleMachine where
  states := 1
  alphabet := 0
  tapes := 4
  inputTape := 0
  randomTape := 1
  queryTape := 2
  outputTape := 3
  distinctTapes := by decide
  initial := 0
  transition := fun _ _ => .halt b

lemma haltMachine_answer_one (b : Bool) (A : Language) (x w : Word) :
    (machineRun (haltMachine b) A x w 1).answer = some b := rfl

lemma constant_inOracleP (A : Language) (b : Bool) : InOracleP A (fun _ => b = true) := by
  refine ⟨haltMachine b, 1, 0, ?_⟩
  intro x
  exact ⟨b, haltMachine_answer_one b A x [], Iff.rfl⟩

lemma constant_inOraclePP (A : Language) (b : Bool) : InOraclePP A (fun _ => b = true) := by
  refine ⟨haltMachine b, 1, 0, 0, 0, ?_, ?_⟩
  · intro x w hw
    rw [show polyBound 1 0 x.length = 1 by simp [polyBound], haltMachine_answer_one]
    rfl
  · intro x
    simp only [polyBound, pow_zero, mul_one, zero_mul, pow_zero, haltMachine_answer_one]
    cases b <;> simp

lemma constant_inCountingHierarchy (b : Bool) : InCountingHierarchy (fun _ => b = true) := by
  exact ⟨0, constant_inOracleP (fun _ => False) b⟩

lemma constant_atCHLevel (j : ℕ) (b : Bool) : AtCHLevel j (fun _ => b = true) := by
  induction j with
  | zero => exact constant_inOracleP _ b
  | succ j ih => exact ⟨fun _ => b = true, ih, constant_inOraclePP _ b⟩

lemma machineStep_halted (M : OracleMachine) (A : Language) (cfg : MachineConfig M)
    (h : cfg.answer.isSome) : machineStep M A cfg = cfg := by
  simp only [machineStep, if_pos h]

lemma machineRun_succ (M : OracleMachine) (A : Language) (x w : Word) (t : ℕ) :
    machineRun M A x w (t + 1) = machineStep M A (machineRun M A x w t) := by
  exact Function.iterate_succ_apply' _ _ _

lemma machineRun_halted_persistent (M : OracleMachine) (A : Language) (x w : Word)
    (t s : ℕ) (h : (machineRun M A x w t).answer.isSome) :
    machineRun M A x w (t + s) = machineRun M A x w t := by
  induction s with
  | zero => simp
  | succ s ih =>
      rw [Nat.add_succ]
      rw [machineRun_succ]
      rw [ih, machineStep_halted M A _ h]

end APSCounting893.Main
end Component_28

section Component_29

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

noncomputable def negateMachine (M : OracleMachine) : OracleMachine :=
  { M with transition := fun q symbols => match M.transition q symbols with
    | .step q write move => .step q write move
    | .query yes no => .query yes no
    | .halt b => .halt (!b) }

def negateConfig (M : OracleMachine) (cfg : MachineConfig M) : MachineConfig (negateMachine M) where
  state := cfg.state
  tapes := cfg.tapes
  answer := cfg.answer.map Bool.not

lemma negateMachine_step (M : OracleMachine) (A : Language) (cfg : MachineConfig M) :
    machineStep (negateMachine M) A (negateConfig M cfg) = negateConfig M (machineStep M A cfg) := by
  classical
  rcases cfg with ⟨q, tapes, answer⟩
  cases answer with
  | some b => rfl
  | none =>
      cases h : M.transition q (fun j => (tapes j).read (tapes j).head) with
      | step q' write move => simp [machineStep, negateMachine, negateConfig, h]
      | query yes no => simp [machineStep, negateMachine, negateConfig, h]
      | halt b => simp [machineStep, negateMachine, negateConfig, h]

lemma negateMachine_initial (M : OracleMachine) (x w : Word) :
    initialConfig (negateMachine M) x w = negateConfig M (initialConfig M x w) := rfl

lemma negateMachine_run (M : OracleMachine) (A : Language) (x w : Word) (t : ℕ) :
    machineRun (negateMachine M) A x w t = negateConfig M (machineRun M A x w t) := by
  induction t with
  | zero => exact negateMachine_initial M x w
  | succ t ih =>
      rw [machineRun_succ, machineRun_succ, ih, negateMachine_step]

lemma InOracleP.compl {A L : Language} (hL : InOracleP A L) : InOracleP A (fun x => ¬ L x) := by
  obtain ⟨M, c, d, hM⟩ := hL
  refine ⟨negateMachine M, c, d, ?_⟩
  intro x
  obtain ⟨b, hb, hbx⟩ := hM x
  refine ⟨!b, ?_, ?_⟩
  · rw [negateMachine_run]
    change (machineRun M A x [] (polyBound c d x.length)).answer.map Bool.not = some (!b)
    rw [hb]
    rfl
  · cases b <;> simp_all

lemma InOracleP.inOraclePP {A L : Language} (hL : InOracleP A L) : InOraclePP A L := by
  obtain ⟨M, c, d, hM⟩ := hL
  refine ⟨M, c, d, 0, 0, ?_, ?_⟩
  · intro x w hw
    have hw0 : w = [] := List.length_eq_zero_iff.mp (by simpa [polyBound] using hw)
    subst w
    obtain ⟨b, hb, _⟩ := hM x
    rw [hb]
    rfl
  · intro x
    obtain ⟨b, hb, hbx⟩ := hM x
    have hset : {w : Word | w.length = polyBound 0 0 x.length ∧
        (machineRun M A x w (polyBound c d x.length)).answer = some true} =
        if b then {[]} else ∅ := by
      ext w
      simp only [polyBound, zero_mul, List.length_eq_zero_iff, Set.mem_setOf_eq]
      by_cases hw : w = []
      · subst w
        dsimp [polyBound] at hb
        cases b <;> simp [hb]
      · simp [hw]
    rw [hset]
    cases b <;> simp_all [polyBound]

end APSCounting893.Main
end Component_29

section Component_30
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main

def taggedOracle (A : Language) : Language
  | false::false::rest => A rest
  | false::true::rest => ¬ A rest
  | true::b::_ => b=true
  | _ => False

def taggedOracleProgram : StackProgram (Fin 7) 0 where
  initial:=0
  transition:=fun q =>
    if q=0 then .pop 0 1 2 6
    else if q=1 then .pop 0 3 4 6
    else if q=2 then .pop 0 6 5 6
    else if q=3 then .query 0 5 6
    else if q=4 then .query 0 6 5
    else .halt (decide (q=5))

lemma taggedOracleProgram_answer (A : Language) (x : Word) :
    (taggedOracleProgram.run A x [] 4).answer=
      some (@decide (taggedOracle A x) (Classical.propDecidable _)) := by
  classical
  cases x with
  | nil => simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
      StackProgram.initialConfig,Function.iterate_succ_apply']
  | cons b rest =>
    cases b with
    | false =>
      cases rest with
      | nil => simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
          StackProgram.initialConfig,Function.iterate_succ_apply']
      | cons mode rest =>
        cases mode <;> by_cases ha : A rest <;>
          simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
            StackProgram.initialConfig,Function.iterate_succ_apply',ha]
    | true =>
      cases rest with
      | nil => simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
          StackProgram.initialConfig,Function.iterate_succ_apply']
      | cons b rest => cases b <;>
          simp [taggedOracle,taggedOracleProgram,StackProgram.run,StackProgram.step,
            StackProgram.initialConfig,Function.iterate_succ_apply']

lemma taggedOracle_inOracleP (A : Language) : InOracleP A (taggedOracle A) := by
  apply stack_program_polynomial_simulation taggedOracleProgram A (taggedOracle A) 4 0
  intro x
  refine ⟨@decide (taggedOracle A x) (Classical.propDecidable _),?_,by simp⟩
  simpa only [polyBound,pow_zero,mul_one] using taggedOracleProgram_answer A x

lemma AtCHLevel.tagged {j : ℕ} {A : Language} (hA : AtCHLevel j A) :
    AtCHLevel (j+1) (taggedOracle A) := ⟨A,hA,(taggedOracle_inOracleP A).inOraclePP⟩

end APSCounting893.Main
end Component_30

section Component_31
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace APSCounting893.Main

lemma AtCHLevel.native_tagged_preimage {j : ℕ} {A : Language} (hA : AtCHLevel j A)
    (f : Word → Word)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) :
    AtCHLevel (j+2) (fun x => taggedOracle A (f x)) := by
  exact ⟨taggedOracle A,hA.tagged,(native_polynomial_oracle_preimage f hf (taggedOracle A)).inOraclePP⟩

lemma AtCHLevel.native_tagged_majority {j : ℕ} {A : Language} (hA : AtCHLevel j A)
    (f : Word → Word)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (a b : ℕ) :
    AtCHLevel (j+3) (fun x => 2^polyBound a b x.length <
      2*Set.ncard {w : Word | w.length=polyBound a b x.length ∧ taggedOracle A (f (pairWord x w))}) := by
  exact ⟨fun z => taggedOracle A (f z),hA.native_tagged_preimage f hf,
    bounded_majority_oracle_pp _ a b⟩

end APSCounting893.Main
end Component_31

section Component_32
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace APSCounting893.Main

lemma AtCHLevel.native_tagged_exists {j : ℕ} {A : Language} (hA : AtCHLevel j A)
    (f : Word → Word)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (a b : ℕ) (ha : 0 < a) :
    AtCHLevel (j+3) (fun x => ∃ w : Word,w.length=polyBound a b x.length ∧
      taggedOracle A (f (pairWord x w))) := by
  have hp := hA.native_tagged_preimage f hf
  exact ⟨_,hp,(bounded_quantification_oracle_pp _ a b ha).1⟩

lemma AtCHLevel.native_tagged_forall {j : ℕ} {A : Language} (hA : AtCHLevel j A)
    (f : Word → Word)
    (hf : Turing.MultiTapeTM.ComputableInPolyTime f Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
    (a b : ℕ) (ha : 0 < a) :
    AtCHLevel (j+3) (fun x => ∀ w : Word,w.length=polyBound a b x.length →
      taggedOracle A (f (pairWord x w))) := by
  have hp := hA.native_tagged_preimage f hf
  exact ⟨_,hp,(bounded_quantification_oracle_pp _ a b ha).2⟩

end APSCounting893.Main
end Component_32

section Component_33
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

lemma native_graph_encodeNat : ComputableTidilyInPolyTime encodeNat encNat encBits := by
  have hbits := natBits
  have hprefix := (bitsReplicate true).comp (length_bits.comp hbits)
  have hh := bitsAppend hprefix (bitsAppend (const [false]) hbits)
  apply hh.of_enc_eq
  intro n
  simp [encodeNat,Function.comp_def,List.append_assoc]

def naturalGraphQuery (z : Word) : Word :=
  let whole := Turing.MultiTapeTM.unframe z
  let x := Turing.MultiTapeTM.unframe whole
  let v := ofBits (Turing.MultiTapeTM.dropFrame whole)
  let q := ofBits (Turing.MultiTapeTM.dropFrame z)
  [false,!(v.testBit q)]++naturalBitQuery x q

lemma native_naturalGraphQuery : ComputableTidilyInPolyTime naturalGraphQuery encBits encBits := by
  have hwhole := ComputableTidilyInPolyTime.unframe
  have hx := ComputableTidilyInPolyTime.unframe.comp hwhole
  have hv := bitsToNat.comp (ComputableTidilyInPolyTime.dropFrame.comp hwhole)
  have hq := bitsToNat.comp ComputableTidilyInPolyTime.dropFrame
  have hb := native_binary_bit_read.comp (hv.prod hq)
  have hmode := bool_not.comp hb
  have hquery := bitsAppend ((bitsFrame encBits).comp hx) (native_graph_encodeNat.comp hq)
  have hh := bitsCons (const false) (bitsCons hmode hquery)
  exact hh.of_enc_eq (fun z => rfl)

lemma naturalGraphQuery_semantics (F : Word → ℕ) (z w : Word) :
    taggedOracle (NaturalBitLanguage F) (naturalGraphQuery (pairWord z w)) ↔
      (F (Turing.MultiTapeTM.unframe z)).testBit (ofBits w)=
        (ofBits (Turing.MultiTapeTM.dropFrame z)).testBit (ofBits w) := by
  have he : pairWord z w=Turing.MultiTapeTM.frame z++w := rfl
  rw [he]
  simp only [naturalGraphQuery,unframe_frame_append,dropFrame_frame_append]
  cases hf : (F (Turing.MultiTapeTM.unframe z)).testBit (ofBits w) <;>
    cases hv : (ofBits (Turing.MultiTapeTM.dropFrame z)).testBit (ofBits w) <;>
    simp [taggedOracle,naturalBitQuery_correct,hf,hv]

end APSCounting893.Main
end Component_33

section Component_34
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime

def mappedNaturalBitQuery (phi : Word × ℕ → Option (Word × ℕ)) (z : Word) : Word :=
  (parseNaturalBitQuery z).elim [true,false] fun u =>
    (phi u).elim [true,false] fun v => [false,false]++naturalBitQuery v.1 v.2

lemma native_mappedNaturalBitQuery (phi : Word × ℕ → Option (Word × ℕ))
    (hphi : ComputableTidilyInPolyTime phi (encPair encBits encNat)
      (encOption (encPair encBits encNat))) :
    ComputableTidilyInPolyTime (mappedNaturalBitQuery phi) encBits encBits := by
  let encI := encPair encBits encNat
  have hv := snd encI encI
  have htarget := bitsAppend (const [false,false]) (bitsAppend
    ((bitsFrame encBits).comp hv.fst') (native_graph_encodeNat.comp hv.snd'))
  have hinner := optionElimWithInput
    (body:=fun (_ : Word × ℕ) (v : Word × ℕ) => [false,false]++naturalBitQuery v.1 v.2)
    hphi (const [true,false]) htarget
  have hbody := hinner.comp (snd encBits encI)
  exact optionElimWithInput
    (body:=fun (_ : Word) (u : Word × ℕ) => (phi u).elim [true,false]
      (fun v => [false,false]++naturalBitQuery v.1 v.2))
    native_parseNaturalBitQuery (const [true,false]) hbody

lemma mappedNaturalBitQuery_correct (F G : Word → ℕ)
    (phi : Word × ℕ → Option (Word × ℕ))
    (hbits : ∀ x q,(G x).testBit q=(phi (x,q)).elim false (fun v => (F v.1).testBit v.2))
    (z : Word) :
    NaturalBitLanguage G z ↔ taggedOracle (NaturalBitLanguage F) (mappedNaturalBitQuery phi z) := by
  have hi (u : Word × ℕ) :
      taggedOracle (NaturalBitLanguage F)
        ((phi u).elim [true,false] (fun v => [false,false]++naturalBitQuery v.1 v.2)) ↔
          (G u.1).testBit u.2=true := by
    rw [hbits]
    cases hm : phi u with
    | none => simp [taggedOracle]
    | some v => simp only [Option.elim_some,List.cons_append,List.nil_append,taggedOracle,naturalBitQuery_correct]
  unfold mappedNaturalBitQuery
  cases hp : parseNaturalBitQuery z with
  | none =>
    simp only [Option.elim_none,taggedOracle,Bool.false_eq_true,iff_false]
    rintro ⟨x,q,hz,hbit⟩
    rw [hz,parseNaturalBitQuery_code] at hp
    cases hp
  | some u =>
    simp only [Option.elim_some]
    rw [hi u]
    have hz := parseNaturalBitQuery_inverse z u.1 u.2 hp
    rw [hz,naturalBitQuery_correct]

lemma AtCHLevel.natural_bit_map {F G : Word → ℕ} {j : ℕ}
    (hF : AtCHLevel j (NaturalBitLanguage F)) (phi : Word × ℕ → Option (Word × ℕ))
    (hphi : ComputableTidilyInPolyTime phi (encPair encBits encNat)
      (encOption (encPair encBits encNat)))
    (hbits : ∀ x q,(G x).testBit q=(phi (x,q)).elim false (fun v => (F v.1).testBit v.2)) :
    AtCHLevel (j+2) (NaturalBitLanguage G) := by
  have hh := hF.native_tagged_preimage (mappedNaturalBitQuery phi)
    (native_mappedNaturalBitQuery phi hphi).computableInPolyTime
  have he : (fun z => taggedOracle (NaturalBitLanguage F) (mappedNaturalBitQuery phi z))=
      NaturalBitLanguage G := by
    funext z
    exact propext (mappedNaturalBitQuery_correct F G phi hbits z).symm
  rw [he] at hh
  exact hh

end APSCounting893.Main
end Component_34

section Component_35
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma AtCHLevel.natural_bit_native_precomposition {F : Word → ℕ} {j : ℕ}
    (hF : AtCHLevel j (NaturalBitLanguage F)) (source : Word → Word)
    (hs : ComputableTidilyInPolyTime source encBits encBits) :
    AtCHLevel (j+2) (NaturalBitLanguage (fun x => F (source x))) := by
  have hi := id' (encIn:=encPair encBits encNat)
  have hm := (optionSome (encPair encBits encNat)).comp ((hs.comp hi.fst').prod hi.snd')
  exact hF.natural_bit_map (fun q => some (source q.1,q.2)) hm (fun _ _ => rfl)
end APSCounting893.Main
end Component_35

section Component_36
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
lemma native_precomposition_exponential_height (F : Word → ℕ) (source : Word → Word) (c d : ℕ)
    (hs : ComputableTidilyInPolyTime source encBits encBits)
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length) :
    ∃ e f,∀ x,(F (source x)).bits.length ≤ 2^polyBound e f x.length := by
  obtain ⟨u,v,hlen⟩ := hs.polyBounded_length.exists_le
  have hlen' : ∀ x,(source x).length ≤ polyBound u v x.length := by
    simpa only [encBits_apply,polyBound] using hlen
  refine ⟨c*(u+1)^d,v*d,?_⟩
  intro x
  have hslen : (source x).length+1 ≤ (u+1)*(x.length+1)^v := by
    have hh := hlen' x
    have hp : 1 ≤ (x.length+1)^v := Nat.one_le_pow _ _ (by omega)
    simp only [polyBound] at hh
    nlinarith
  have hclock : polyBound c d (source x).length ≤ polyBound (c*(u+1)^d) (v*d) x.length := by
    have hh := Nat.pow_le_pow_left hslen d
    rw [mul_pow,←pow_mul] at hh
    simp only [polyBound]
    nlinarith
  exact (hF _).trans (Nat.pow_le_pow_right (by decide) hclock)
end APSCounting893.Main
end Component_36

section Component_37
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def carriedNodeFieldSource (mag sign den : Word → Word) (z : Word) : Word :=
  if z.headD false then z.tail
  else if z.tail.headD false then
    if z.tail.tail.headD false then den (rationalNodePayload z) else sign (rationalNodePayload z)
  else mag (rationalNodePayload z)
def carriedRationalNodeCopy (F : Word → ℕ) (mag sign den : Word → Word) : Word → ℕ :=
  F ∘ carriedNodeFieldSource mag sign den
lemma native_carriedNodeFieldSource (mag sign den : Word → Word)
    (hm : ComputableTidilyInPolyTime mag encBits encBits)
    (hs : ComputableTidilyInPolyTime sign encBits encBits)
    (hd : ComputableTidilyInPolyTime den encBits encBits) :
    ComputableTidilyInPolyTime (carriedNodeFieldSource mag sign den) encBits encBits := by
  have hHead:=headD (encA:=encBool) (encL:=encBits) false
  exact (hHead.cond bitsTail
    ((hHead.comp bitsTail).cond
      ((hHead.comp (bitsTail.comp bitsTail)).cond
        (hd.comp native_rationalNodePayload) (hs.comp native_rationalNodePayload))
      (hm.comp native_rationalNodePayload))).of_enc_eq (fun _=>rfl)
lemma AtCHLevel.carried_rational_node_copy {F : Word → ℕ} {j : ℕ}
    (hF : AtCHLevel j (NaturalBitLanguage F)) (mag sign den : Word → Word)
    (hm : ComputableTidilyInPolyTime mag encBits encBits)
    (hs : ComputableTidilyInPolyTime sign encBits encBits)
    (hd : ComputableTidilyInPolyTime den encBits encBits) :
    AtCHLevel (j+2) (NaturalBitLanguage (carriedRationalNodeCopy F mag sign den)) :=
  hF.natural_bit_native_precomposition _ (native_carriedNodeFieldSource mag sign den hm hs hd)
lemma carriedRationalNodeCopy_carry (F : Word → ℕ) (mag sign den : Word → Word) (x : Word) :
    carriedRationalNodeCopy F mag sign den (true::x)=F x := rfl
lemma carriedRationalNodeCopy_value (F : Word → ℕ) (mag sign den : Word → Word) (x : Word) :
    rationalNodeValue (carriedRationalNodeCopy F mag sign den) x=
      (if (F (sign x)).testBit 0 then -(F (mag x) : ℚ) else (F (mag x) : ℚ))/
        (F (den x) : ℚ) := rfl
lemma carriedRationalNodeCopy_positive (F : Word → ℕ) (mag sign den : Word → Word)
    (hDen : ∀ x,0 < F (den x)) :
    RationalNodeDenominatorsPositive (carriedRationalNodeCopy F mag sign den) := hDen
lemma carriedRationalNodeCopy_height (F : Word → ℕ) (mag sign den : Word → Word) (c d : ℕ)
    (hF : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hm : ComputableTidilyInPolyTime mag encBits encBits)
    (hs : ComputableTidilyInPolyTime sign encBits encBits)
    (hd : ComputableTidilyInPolyTime den encBits encBits) :
    ∃ C E : ℕ,∀ z,(carriedRationalNodeCopy F mag sign den z).bits.length ≤
      2^polyBound C E z.length :=
  native_precomposition_exponential_height F _ c d (native_carriedNodeFieldSource mag sign den hm hs hd) hF
end APSCounting893.Main
end Component_37

section Component_38
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def mergeRetainedNodeField (k : ℕ) (field : Word → Word) (u : Word) : Word :=
  if u.headD false then List.replicate k true++field u.tail else field u.tail
lemma native_mergeRetainedNodeField (k : ℕ) (field : Word → Word)
    (hf : ComputableTidilyInPolyTime field encBits encBits) :
    ComputableTidilyInPolyTime (mergeRetainedNodeField k field) encBits encBits :=
  (headD (encA:=encBool) (encL:=encBits) false).cond
    (bitsAppend (const (List.replicate k true)) (hf.comp bitsTail)) (hf.comp bitsTail)
lemma merge_retained_rational_nodes
    (F J : Word → ℕ) (k j c d : ℕ)
    (hJ : AtCHLevel j (NaturalBitLanguage J))
    (hHeight : ∀ z,(J z).bits.length ≤ 2^polyBound c d z.length)
    (hFPositive : RationalNodeDenominatorsPositive F)
    (hJPositive : RationalNodeDenominatorsPositive J)
    (hCarry : ∀ x,J (List.replicate k true++x)=F x) :
    ∃ (K : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+2) (NaturalBitLanguage K) ∧
      (∀ z,(K z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive K ∧
      (∀ x,K (true::x)=J x) ∧
      (∀ u,rationalNodeValue K (true::u)=rationalNodeValue F u) ∧
      (∀ u,rationalNodeValue K (false::u)=rationalNodeValue J u) := by
  let mag:=mergeRetainedNodeField k rationalNodeMagnitude
  let sign:=mergeRetainedNodeField k rationalNodeSign
  let den:=mergeRetainedNodeField k rationalNodeDenominator
  have hm:=native_mergeRetainedNodeField k rationalNodeMagnitude native_rationalNodeMagnitude
  have hs:=native_mergeRetainedNodeField k rationalNodeSign native_rationalNodeSign
  have hd:=native_mergeRetainedNodeField k rationalNodeDenominator native_rationalNodeDenominator
  let K:=carriedRationalNodeCopy J mag sign den
  obtain ⟨C,D,hKHeight⟩:=carriedRationalNodeCopy_height J mag sign den c d hHeight hm hs hd
  refine ⟨K,C,D,hJ.carried_rational_node_copy mag sign den hm hs hd,hKHeight,?_,?_,?_,?_⟩
  · apply carriedRationalNodeCopy_positive
    intro u
    dsimp only [den,mergeRetainedNodeField]
    split_ifs
    · rw [hCarry]
      exact hFPositive _
    · exact hJPositive _
  · intro x
    rfl
  · intro u
    rw [carriedRationalNodeCopy_value]
    simp only [mag,sign,den,mergeRetainedNodeField,List.headD_cons,List.tail_cons,ite_true,hCarry]
    rfl
  · intro u
    rw [carriedRationalNodeCopy_value]
    simp only [mag,sign,den,mergeRetainedNodeField,List.headD_cons,List.tail_cons,Bool.false_eq_true,ite_false]
    rfl
end APSCounting893.Main
end Component_38

section Component_39
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
lemma uniform_rational_formula_one : UniformRationalFormulaFamily (fun _ : Word=>.one) := by
  let describe : Word × List ℕ → FormulaDescriptor:=fun q=>
    if q.2.isEmpty then (2,(0,[])) else (0,(0,[]))
  have hNil:=(listIsEmpty (encA:=encNat) (encL:=encList encNat)).comp (snd encBits (encList encNat))
  refine ⟨describe,(hNil.cond (const (encMid:=encFormulaDescriptor) (2,(0,([] : Word))))
    (const (encMid:=encFormulaDescriptor) (0,(0,([] : Word))))).computableInPolyTime,?_⟩
  intro x path
  cases path <;> simp [describe,atPath,descriptor,child]
def unaryFormulaDescriptor (tag : ℕ)
    (describe : Word × List ℕ → FormulaDescriptor) (q : Word × List ℕ) : FormulaDescriptor :=
  aggregationFormulaDescriptor (fun _=>1) tag (fun p : Word × ℕ=>p.1) describe q
lemma native_unaryFormulaDescriptor (tag : ℕ) (describe : Word × List ℕ → FormulaDescriptor)
    (hDescribe : ComputableTidilyInPolyTime describe
      (encPair encBits (encList encNat)) encFormulaDescriptor) :
    ComputableTidilyInPolyTime (unaryFormulaDescriptor tag describe)
      (encPair encBits (encList encNat)) encFormulaDescriptor :=
  native_aggregationFormulaDescriptor (fun _=>1) tag (fun p : Word × ℕ=>p.1)
    describe (const 1) (fst encBits encNat) hDescribe
lemma uniform_rational_formula_neg (f : Word → ConstantFreeRationalFormula Word)
    (hF : UniformRationalFormulaFamily f) :
    UniformRationalFormulaFamily (fun x=>.neg (f x)) := by
  obtain ⟨describe,hd,hSpec⟩:=hF
  refine ⟨unaryFormulaDescriptor 3 describe,
    (native_unaryFormulaDescriptor 3 describe hd.tidy).computableInPolyTime,?_⟩
  intro x path
  cases path with
  | nil=>simp [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,descriptor]
  | cons i path=>
    by_cases hi : i=0
    · subst i
      simpa [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,child] using hSpec x path
    · simp [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,child,hi,descriptor,Nat.lt_one_iff]
lemma uniform_rational_formula_inv (f : Word → ConstantFreeRationalFormula Word)
    (hF : UniformRationalFormulaFamily f) :
    UniformRationalFormulaFamily (fun x=>.inv (f x)) := by
  obtain ⟨describe,hd,hSpec⟩:=hF
  refine ⟨unaryFormulaDescriptor 4 describe,
    (native_unaryFormulaDescriptor 4 describe hd.tidy).computableInPolyTime,?_⟩
  intro x path
  cases path with
  | nil=>simp [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,descriptor]
  | cons i path=>
    by_cases hi : i=0
    · subst i
      simpa [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,child] using hSpec x path
    · simp [unaryFormulaDescriptor,aggregationFormulaDescriptor,atPath,child,hi,descriptor,Nat.lt_one_iff]
end APSCounting893.Main
end Component_39

section Component_40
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
end Component_40

section Component_41
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma uniform_rational_formula_precompose
    (f : Word → ConstantFreeRationalFormula Word) (g : Word → Word)
    (hF : UniformRationalFormulaFamily f) (hG : ComputableTidilyInPolyTime g encBits encBits) :
    UniformRationalFormulaFamily (fun x=>f (g x)) := by
  obtain ⟨describe,hd,hSpec⟩:=hF
  refine ⟨fun q=>describe (g q.1,q.2),?_,?_⟩
  · exact (hd.tidy.comp ((hG.comp (fst encBits (encList encNat))).prod
      (snd encBits (encList encNat)))).computableInPolyTime
  · intro x path
    exact hSpec (g x) path
end APSCounting893.Main
end Component_41

section Component_42
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def differenceIndexWord (q : Word × ℕ) : Word:=frame q.1++q.2.bits
lemma native_differenceIndexWord :
    ComputableTidilyInPolyTime differenceIndexWord (encPair encBits encNat) encBits :=
  bitsAppend ((bitsFrame encBits).comp (fst encBits encNat)) (natBits.comp (snd encBits encNat))
end APSCounting893.Main
end Component_42

section Component_43
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
noncomputable def binaryRationalBranch
    (f g : Word → ConstantFreeRationalFormula Word) (z : Word) :
    ConstantFreeRationalFormula Word :=
  if ofBits (dropFrame z)=0 then f (unframe z) else g (unframe z)
noncomputable def binaryRationalFormula (prod : Bool)
    (f g : Word → ConstantFreeRationalFormula Word) (x : Word) :
    ConstantFreeRationalFormula Word :=
  if prod then .prod 2 (fun i=>binaryRationalBranch f g (differenceIndexWord (x,i.val)))
  else .sum 2 (fun i=>binaryRationalBranch f g (differenceIndexWord (x,i.val)))
lemma binary_rational_formula_uniform (prod : Bool)
    (f g : Word → ConstantFreeRationalFormula Word)
    (hF : UniformRationalFormulaFamily f) (hG : UniformRationalFormulaFamily g) :
    UniformRationalFormulaFamily (binaryRationalFormula prod f g) := by
  have hb:=uniform_rational_formula_native_conditional
    (fun z=>decide (ofBits (dropFrame z)=0))
    (decide_eq' (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame) (const 0)) _ _
    (uniform_rational_formula_precompose _ unframe hF ComputableTidilyInPolyTime.unframe)
    (uniform_rational_formula_precompose _ unframe hG ComputableTidilyInPolyTime.unframe)
  have hb' : UniformRationalFormulaFamily (binaryRationalBranch f g) := by
    change UniformRationalFormulaFamily (fun z=>if ofBits (dropFrame z)=0 then f (unframe z) else g (unframe z))
    simpa only [decide_eq_true_eq] using hb
  cases prod
  · exact uniform_rational_formula_sum (fun _ : Word=>2) differenceIndexWord _
      (const 2) native_differenceIndexWord hb'
  · exact uniform_rational_formula_prod (fun _ : Word=>2) differenceIndexWord _
      (const 2) native_differenceIndexWord hb'
lemma binary_rational_branch_zero (f g : Word → ConstantFreeRationalFormula Word) (x : Word) :
    binaryRationalBranch f g (differenceIndexWord (x,0))=f x := by
  simp only [binaryRationalBranch,differenceIndexWord,unframe_frame_append,dropFrame_frame_append,
    ofBits,Nat.foldr_bit_bits,ite_true]
lemma binary_rational_branch_one (f g : Word → ConstantFreeRationalFormula Word) (x : Word) :
    binaryRationalBranch f g (differenceIndexWord (x,1))=g x := by
  simp only [binaryRationalBranch,differenceIndexWord,unframe_frame_append,dropFrame_frame_append,
    ofBits,Nat.foldr_bit_bits,Nat.one_ne_zero,ite_false]
lemma binary_rational_formula_add_value (f g : Word → ConstantFreeRationalFormula Word)
    (x : Word) (v : Word → ℚ) :
    (binaryRationalFormula false f g x).eval v=(f x).eval v+(g x).eval v := by
  simp only [binaryRationalFormula,Bool.false_eq_true,ite_false,eval,Fin.sum_univ_two,
    Fin.val_zero,Fin.val_one,binary_rational_branch_zero,binary_rational_branch_one]
lemma binary_rational_formula_mul_value (f g : Word → ConstantFreeRationalFormula Word)
    (x : Word) (v : Word → ℚ) :
    (binaryRationalFormula true f g x).eval v=(f x).eval v*(g x).eval v := by
  simp only [binaryRationalFormula,ite_true,eval,Fin.prod_univ_two,
    Fin.val_zero,Fin.val_one,binary_rational_branch_zero,binary_rational_branch_one]
lemma binary_rational_formula_depth (prod : Bool) (f g : Word → ConstantFreeRationalFormula Word)
    (D : ℕ) (hf : ∀ x,(f x).depth ≤ D) (hg : ∀ x,(g x).depth ≤ D) (x : Word) :
    (binaryRationalFormula prod f g x).depth ≤ D+1 := by
  have hBranch : ∀ z,(binaryRationalBranch f g z).depth ≤ D := by
    intro z
    dsimp only [binaryRationalBranch]
    split_ifs
    · exact hf _
    · exact hg _
  have hh : Finset.univ.sup (fun i : Fin 2=>
      (binaryRationalBranch f g (differenceIndexWord (x,i.val))).depth)+1 ≤ D+1 :=
    Nat.add_le_add_right (Finset.sup_le (fun i hi=>hBranch _)) 1
  cases prod <;> exact hh
end APSCounting893.Main
end Component_43

section Component_44
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime ConstantFreeRationalFormula
noncomputable def repeatedProductFormula (e : Word → ℕ)
    (f : Word → ConstantFreeRationalFormula Word) (x : Word) : ConstantFreeRationalFormula Word :=
  .prod (e x) (fun _=>f x)
lemma repeated_product_formula_uniform (e : Word → ℕ)
    (f : Word → ConstantFreeRationalFormula Word)
    (he : ComputableTidilyInPolyTime e encBits encNat)
    (hf : UniformRationalFormulaFamily f) :
    UniformRationalFormulaFamily (repeatedProductFormula e f) :=
  uniform_rational_formula_prod e (fun q : Word × ℕ=>q.1) f he (fst encBits encNat) hf
lemma repeated_product_formula_value (e : Word → ℕ)
    (f : Word → ConstantFreeRationalFormula Word) (x : Word) (v : Word → ℚ) :
    (repeatedProductFormula e f x).eval v=((f x).eval v)^(e x) := by
  simp [repeatedProductFormula,eval]
lemma repeated_product_formula_depth (e : Word → ℕ)
    (f : Word → ConstantFreeRationalFormula Word) (D : ℕ)
    (hf : ∀ x,(f x).depth ≤ D) (x : Word) :
    (repeatedProductFormula e f x).depth ≤ D+1 :=
  Nat.add_le_add_right (Finset.sup_le (fun _ _=>hf x)) 1

def numeratorIndexedSource (source : Word × ℕ → Word) (u : Word) : Word :=
  source (unframe u,ofBits (dropFrame u))
def numeratorIndexedExponent (b : Word × ℕ → ℕ) (u : Word) : ℕ :=
  b (unframe u,ofBits (dropFrame u))
lemma native_numeratorIndexedSource (source : Word × ℕ → Word)
    (hs : ComputableTidilyInPolyTime source (encPair encBits encNat) encBits) :
    ComputableTidilyInPolyTime (numeratorIndexedSource source) encBits encBits :=
  hs.comp (ComputableTidilyInPolyTime.unframe.prod (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame))
lemma native_numeratorIndexedExponent (b : Word × ℕ → ℕ)
    (hb : ComputableTidilyInPolyTime b (encPair encBits encNat) encNat) :
    ComputableTidilyInPolyTime (numeratorIndexedExponent b) encBits encNat :=
  hb.comp (ComputableTidilyInPolyTime.unframe.prod (bitsToNat.comp ComputableTidilyInPolyTime.dropFrame))
noncomputable def implicitNumeratorDifference (P coord : Word × ℕ → Word) :
    Word → ConstantFreeRationalFormula Word :=
  binaryRationalFormula false (fun u=>.input (numeratorIndexedSource P u))
    (fun u=>.neg (.input (numeratorIndexedSource coord u)))
noncomputable def implicitNumeratorPowers (n : Word → ℕ) (b : Word × ℕ → ℕ)
    (P coord : Word × ℕ → Word) (x : Word) : ConstantFreeRationalFormula Word :=
  .prod (n x) (fun k=>repeatedProductFormula (numeratorIndexedExponent b)
    (implicitNumeratorDifference P coord) (differenceIndexWord (x,k.val)))
noncomputable def implicitNumeratorEvaluationFormula (n : Word → ℕ) (b : Word × ℕ → ℕ)
    (P coord : Word × ℕ → Word) (selectedCoordinate determinant : Word → Word) :
    Word → ConstantFreeRationalFormula Word :=
  binaryRationalFormula true
    (binaryRationalFormula true (fun x=>.input (selectedCoordinate x)) (implicitNumeratorPowers n b P coord))
    (fun x=>.input (determinant x))
lemma implicit_numerator_evaluation_formula_uniform (n : Word → ℕ) (b : Word × ℕ → ℕ)
    (P coord : Word × ℕ → Word) (selectedCoordinate determinant : Word → Word)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hb : ComputableTidilyInPolyTime b (encPair encBits encNat) encNat)
    (hP : ComputableTidilyInPolyTime P (encPair encBits encNat) encBits)
    (hCoord : ComputableTidilyInPolyTime coord (encPair encBits encNat) encBits)
    (hVar : ComputableTidilyInPolyTime selectedCoordinate encBits encBits)
    (hDet : ComputableTidilyInPolyTime determinant encBits encBits) :
    UniformRationalFormulaFamily (implicitNumeratorEvaluationFormula n b P coord selectedCoordinate determinant) := by
  have hDiff:=binary_rational_formula_uniform false _ _
    (uniform_native_input_formula _ (native_numeratorIndexedSource P hP))
    (uniform_rational_formula_neg _ (uniform_native_input_formula _ (native_numeratorIndexedSource coord hCoord)))
  have hPower:=repeated_product_formula_uniform (numeratorIndexedExponent b) _
    (native_numeratorIndexedExponent b hb) hDiff
  have hPowers:=uniform_rational_formula_prod n differenceIndexWord _ hn native_differenceIndexWord hPower
  exact binary_rational_formula_uniform true _ _
    (binary_rational_formula_uniform true _ _ (uniform_native_input_formula selectedCoordinate hVar) hPowers)
    (uniform_native_input_formula determinant hDet)
lemma implicit_numerator_evaluation_formula_depth (n : Word → ℕ) (b : Word × ℕ → ℕ)
    (P coord : Word × ℕ → Word) (selectedCoordinate determinant : Word → Word) (x : Word) :
    (implicitNumeratorEvaluationFormula n b P coord selectedCoordinate determinant x).depth ≤ 6 := by
  have hDiff : ∀ u,(implicitNumeratorDifference P coord u).depth ≤ 2 :=
    binary_rational_formula_depth false _ _ 1 (fun _=>by simp [depth]) (fun _=>by simp [depth])
  have hPower:=repeated_product_formula_depth (numeratorIndexedExponent b)
    (implicitNumeratorDifference P coord) 2 hDiff
  have hPowers : ∀ u,(implicitNumeratorPowers n b P coord u).depth ≤ 4 := by
    intro u
    exact Nat.add_le_add_right (Finset.sup_le (fun _ _=>hPower _)) 1
  apply binary_rational_formula_depth true _ _ 5
  · exact binary_rational_formula_depth true _ _ 4 (fun _=>by simp [depth]) hPowers
  · intro u
    simp [depth]
lemma implicit_numerator_evaluation_formula_value (n : Word → ℕ) (b : Word × ℕ → ℕ)
    (P coord : Word × ℕ → Word) (selectedCoordinate determinant : Word → Word) (x : Word)
    (v : Word → ℚ) :
    (implicitNumeratorEvaluationFormula n b P coord selectedCoordinate determinant x).eval v=
      v (selectedCoordinate x)*(∏ k : Fin (n x),(v (P (x,k.val))-v (coord (x,k.val)))^(b (x,k.val)))*
        v (determinant x) := by
  simp only [implicitNumeratorEvaluationFormula,binary_rational_formula_mul_value,eval,
    implicitNumeratorPowers,repeated_product_formula_value,implicitNumeratorDifference,
    binary_rational_formula_add_value,numeratorIndexedSource,numeratorIndexedExponent,
    differenceIndexWord,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits,
    sub_eq_add_neg]
end APSCounting893.Main
end Component_44

section Component_45
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
def numeratorRowNode (q : Word × ℕ) : Word:=formulaNodeCode (frame q.1++q.2.bits) []
lemma native_numeratorRowNode :
    ComputableTidilyInPolyTime numeratorRowNode (encPair encBits encNat) encBits := by
  have hw:=bitsAppend ((bitsFrame encBits).comp (fst encBits encNat))
    (natBits.comp (snd encBits encNat))
  exact native_formulaNodeCode.comp (hw.prod (const (encMid:=encList encNat) []))
lemma independent_grid_implicit_root_numerator_evaluation_with_retained_oracle_proof
    (F n B W a I : Word → ℕ) (b : Word × ℕ → ℕ)
    (coeff : Word × (ℕ × ℕ) → Word) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hW : ComputableTidilyInPolyTime W encBits encNat)
    (ha : ComputableTidilyInPolyTime a encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat)
    (hb : ComputableTidilyInPolyTime b (encPair encBits encNat) encNat)
    (hCoeff : ComputableTidilyInPolyTime coeff (encPair encBits (encPair encNat encNat)) encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+79948) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 41 true++x)=F x) ∧
      ∀ (x : Word) (P : Fin (n x) → MvPolynomial (Fin (n x+1)) ℚ) (i : Fin (n x)),
        n x+1 ≤ x.length → 0 < B x → I x=i.val →
        (∀ k,∀ e∈(P k).support,∀ l,e l < B x) →
        (∀ (k : Fin (n x)) (t : Fin ((B x)^(n x+1))),
          rationalNodeValue F (coeff (x,(k.val,t.val)))=
            (P k).coeff (Finsupp.equivFunOnFinite.symm (fun l=>t.val/(B x)^l.val%B x))) →
        let Delta:=(Matrix.of (fun k l : Fin (n x)=>MvPolynomial.pderiv l.succ (P k))).det
        let R:=MvPolynomial.X i.succ*
          (∏ k : Fin (n x),(P k-MvPolynomial.X k.succ)^(b (x,k.val)))*Delta
        rationalNodeValue G (formulaNodeCode x [])=
          MvPolynomial.eval (fun l : Fin (n x+1)=>(a x : ℚ)^((W x)^l.val)) R := by
  obtain ⟨J,cj,dj,hJ,hJHeight,hJPos,hJCarry,hRow⟩:=
    independent_grid_row_evaluation_dictionary F coeff (fun x=>n x+1) B W a j c d
      hBits hHeight hPositive hCoeff (binary_add' hn (const 1)) hB hW ha
  obtain ⟨K,ck,dk,hK,hKHeight,hKPos,hKCarry,hKOld,hKNew⟩:=
    merge_retained_rational_nodes F J 9 (j+17766) cj dj hJ hJHeight hPositive hJPos hJCarry
  have hKLevel : j+17766+2=j+17768:=by omega
  rw [hKLevel] at hK
  let kCoeff : Word × (ℕ × ℕ) → Word:=fun q=>true::coeff q
  have hkCoeff : ComputableTidilyInPolyTime kCoeff (encPair encBits (encPair encNat encNat)) encBits :=
    bitsCons (const true) hCoeff
  obtain ⟨L,cl,dl,hL,hLHeight,hLPos,hLCarry,hDet⟩:=
    independent_grid_local_selected_jacobian_evaluation K kCoeff n (fun x=>n x+1) B W a
      (fun q : Word × ℕ=>q.2+1) (j+17768) ck dk hK hKHeight hKPos hkCoeff hn
      (binary_add' hn (const 1)) hB hW ha (binary_add' (snd encBits encNat) (const 1))
  have hLLevel : j+17768+31093=j+48861:=by omega
  rw [hLLevel] at hL
  obtain ⟨M,cm,dm,hM,hMHeight,hMPos,hMCarry,hMOld,hMNew⟩:=
    merge_retained_rational_nodes K L 17 (j+48861) cl dl hL hLHeight hKPos hLPos hLCarry
  have hMLevel : j+48861+2=j+48863:=by omega
  rw [hMLevel] at hM
  obtain ⟨N,cn,dn,hN,hNHeight,hNPos,hNCarry,hPower⟩:=
    kronecker_point_powers_with_retained_oracle M W a (j+48863) cm dm hM hMHeight hW ha
  have hNLevel : j+48863+4445=j+53308:=by omega
  rw [hNLevel] at hN
  obtain ⟨O,co,do_,hO,hOHeight,hOPos,hOCarry,hOOld,hONew⟩:=
    merge_retained_rational_nodes M N 4 (j+53308) cn dn hN hNHeight hMPos hNPos hNCarry
  have hOLevel : j+53308+2=j+53310:=by omega
  rw [hOLevel] at hO
  let pSource : Word × ℕ → Word:=fun q=>true::true::false::numeratorRowNode q
  let coordinate : Word × ℕ → Word:=fun q=>false::numeratorRowNode (q.1,q.2+1)
  let selected : Word → Word:=fun x=>false::numeratorRowNode (x,I x+1)
  let determinant : Word → Word:=fun x=>true::false::formulaNodeCode x []
  have hpSource : ComputableTidilyInPolyTime pSource (encPair encBits encNat) encBits :=
    bitsCons (const true) (bitsCons (const true) (bitsCons (const false) native_numeratorRowNode))
  have hCoordinate : ComputableTidilyInPolyTime coordinate (encPair encBits encNat) encBits :=
    bitsCons (const false) (native_numeratorRowNode.comp
      ((fst encBits encNat).prod (binary_add' (snd encBits encNat) (const 1))))
  have hSelected : ComputableTidilyInPolyTime selected encBits encBits :=
    bitsCons (const false) (native_numeratorRowNode.comp
      ((id' (encIn:=encBits)).prod (binary_add' hI (const 1))))
  have hDetQuery : ComputableTidilyInPolyTime determinant encBits encBits :=
    bitsCons (const true) (bitsCons (const false)
      (native_formulaNodeCode.comp ((id' (encIn:=encBits)).prod (const (encMid:=encList encNat) []))))
  let mag : Word × Word → Word:=fun q=>rationalNodeMagnitude q.2
  let sign : Word × Word → Word:=fun q=>rationalNodeSign q.2
  let den : Word × Word → Word:=fun q=>rationalNodeDenominator q.2
  obtain ⟨G,C,D,hG,hGHeight,hGPos,hGCarry,hValue⟩:=
    uniform_rational_formula_with_retained_oracle O
      (implicitNumeratorEvaluationFormula n b pSource coordinate selected determinant)
      mag sign den 6 (j+53310) co do_ hO hOHeight (fun _ u=>hOPos u)
      (native_rationalNodeMagnitude.comp (snd encBits encBits))
      (native_rationalNodeSign.comp (snd encBits encBits))
      (native_rationalNodeDenominator.comp (snd encBits encBits))
      (implicit_numerator_evaluation_formula_uniform n b pSource coordinate selected determinant
        hn hb hpSource hCoordinate hSelected hDetQuery)
      (implicit_numerator_evaluation_formula_depth n b pSource coordinate selected determinant)
  refine ⟨G,C,D,?_,hGHeight,hGPos,?_,?_⟩
  · have hLevel : j+53310+4+4439*6=j+79948:=by omega
    rw [hLevel] at hG
    exact hG
  · intro x
    have hh:=hGCarry (List.replicate 33 true++x)
    change G (List.replicate 41 true++x)=O (true::(List.replicate 32 true++x)) at hh
    rw [hOCarry] at hh
    change G (List.replicate 41 true++x)=N (List.replicate 4 true++(true::(List.replicate 27 true++x))) at hh
    rw [hNCarry,hMCarry] at hh
    change G (List.replicate 41 true++x)=L (List.replicate 17 true++(true::(List.replicate 9 true++x))) at hh
    rw [hLCarry,hKCarry,hJCarry] at hh
    exact hh
  · intro x P i hLength hBase hIndex hSupport hCoeffs
    dsimp only
    let z : Fin (n x+1) → ℚ:=fun l=>(a x : ℚ)^((W x)^l.val)
    let Delta:=(Matrix.of (fun k l : Fin (n x)=>MvPolynomial.pderiv l.succ (P k))).det
    have hPValue (k : Fin (n x)) :
        rationalNodeValue O (pSource (x,k.val))=MvPolynomial.eval z (P k) := by
      change rationalNodeValue O (true::true::false::numeratorRowNode (x,k.val))=_
      rw [hOOld,hMOld,hKNew]
      exact hRow x k.val (P k) hLength (hSupport k) (hCoeffs k)
    have hCoordinatePower (k : ℕ) (hk : k ≤ x.length) :
        rationalNodeValue O (false::numeratorRowNode (x,k))=(a x : ℚ)^((W x)^k) := by
      rw [hONew]
      let w:=frame x++k.bits
      have hBound : ofBits (dropFrame w) ≤ (unframe w).length := by
        simpa only [w,unframe_frame_append,dropFrame_frame_append,ofBits,Nat.foldr_bit_bits] using hk
      have hp:=hPower w hBound
      simpa only [numeratorRowNode,w,unframe_frame_append,dropFrame_frame_append,ofBits,
        Nat.foldr_bit_bits,formulaNodeCode] using hp
    have hCoordValue (k : Fin (n x)) :
        rationalNodeValue O (coordinate (x,k.val))=z k.succ :=
      hCoordinatePower (k.val+1) (by have hh:=k.isLt;omega)
    have hSelectedValue : rationalNodeValue O (selected x)=z i.succ := by
      dsimp only [selected]
      rw [hIndex]
      exact hCoordinatePower (i.val+1) (by have hh:=i.isLt;omega)
    have hDetValue : rationalNodeValue O (determinant x)=MvPolynomial.eval z Delta := by
      change rationalNodeValue O (true::false::formulaNodeCode x [])=_
      rw [hOOld,hMNew]
      apply hDet x P Fin.succ (by omega) hLength hBase (fun _=>rfl) hSupport
      intro k t
      change rationalNodeValue K (true::coeff (x,(k.val,t.val)))=_
      rw [hKOld]
      exact hCoeffs k t
    have hv:=hValue x
    change rationalNodeValue G (formulaNodeCode x [])=_ at hv
    rw [hv,implicit_numerator_evaluation_formula_value]
    change rationalNodeValue O (selected x)*
      (∏ k : Fin (n x),(rationalNodeValue O (pSource (x,k.val))-
        rationalNodeValue O (coordinate (x,k.val)))^(b (x,k.val)))*
        rationalNodeValue O (determinant x)=_
    rw [hSelectedValue,hDetValue]
    simp only [map_mul,map_prod,map_pow,map_sub,MvPolynomial.eval_X]
    congr 1
    apply congrArg (fun q=>z i.succ*q)
    apply Finset.prod_congr rfl
    intro k hk
    rw [hPValue,hCoordValue]
end APSCounting893.Main
end Component_45

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution
    (F n B W a I : Word → ℕ) (b : Word × ℕ → ℕ)
    (coeff : Word × (ℕ × ℕ) → Word) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hW : ComputableTidilyInPolyTime W encBits encNat)
    (ha : ComputableTidilyInPolyTime a encBits encNat)
    (hI : ComputableTidilyInPolyTime I encBits encNat)
    (hb : ComputableTidilyInPolyTime b (encPair encBits encNat) encNat)
    (hCoeff : ComputableTidilyInPolyTime coeff (encPair encBits (encPair encNat encNat)) encBits) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+79948) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 41 true++x)=F x) ∧
      ∀ (x : Word) (P : Fin (n x) → MvPolynomial (Fin (n x+1)) ℚ) (i : Fin (n x)),
        n x+1 ≤ x.length → 0 < B x → I x=i.val →
        (∀ k,∀ e∈(P k).support,∀ l,e l < B x) →
        (∀ (k : Fin (n x)) (t : Fin ((B x)^(n x+1))),
          rationalNodeValue F (coeff (x,(k.val,t.val)))=
            (P k).coeff (Finsupp.equivFunOnFinite.symm (fun l=>t.val/(B x)^l.val%B x))) →
        let Delta:=(Matrix.of (fun k l : Fin (n x)=>MvPolynomial.pderiv l.succ (P k))).det
        let R:=MvPolynomial.X i.succ*
          (∏ k : Fin (n x),(P k-MvPolynomial.X k.succ)^(b (x,k.val)))*Delta
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          MvPolynomial.eval (fun l : Fin (n x+1)=>(a x : ℚ)^((W x)^l.val)) R := by
  exact independent_grid_implicit_root_numerator_evaluation_with_retained_oracle_proof F n B W a I b coeff j c d hBits hHeight hPositive hn hB hW ha hI hb hCoeff
