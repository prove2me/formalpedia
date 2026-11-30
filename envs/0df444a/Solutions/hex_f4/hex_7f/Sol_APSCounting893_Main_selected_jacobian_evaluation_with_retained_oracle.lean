-- Prove2me | solution 1 for APSCounting893.Main.selected_jacobian_evaluation_with_retained_oracle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T00:14:38.421136+00:00
-- url     : https://prove2.me/submissions/17e43179-a209-4dd8-ba82-71f1118f5de9

import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Theorems.hex_65.hex_fa.Thm_APSCounting893_Main_derivative_polynomial_evaluation_with_retained_oracle
import Theorems.hex_7c.hex_8f.Thm_APSCounting893_Main_determinant_evaluation_with_retained_oracle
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
end Component_1

section Component_2
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma selected_jacobian_evaluation_with_retained_oracle_proof
    (F : Word → ℕ) (coeff : Word × (ℕ × ℕ) → Word) (m v B a : Word → ℕ)
    (column : Word × ℕ → ℕ) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hCoeff : ComputableTidilyInPolyTime coeff (encPair encBits (encPair encNat encNat)) encBits)
    (hm : ComputableTidilyInPolyTime m encBits encNat)
    (hv : ComputableTidilyInPolyTime v encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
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
          MvPolynomial.eval (fun k : Fin (v x)=>(a x : ℚ)^((B x)^k.val))
            (Matrix.of (fun i k : Fin (m x)=>MvPolynomial.pderiv (s k) (H i))).det := by
  let v' : Word → ℕ:=fun y=>v (unframe y)
  let B' : Word → ℕ:=fun y=>B (unframe y)
  let a' : Word → ℕ:=fun y=>a (unframe y)
  let I : Word → ℕ:=fun y=>column (unframe y,jacobianEntryColumn y)
  have hI : ComputableTidilyInPolyTime I encBits encNat:=
    hColumn.comp (ComputableTidilyInPolyTime.unframe.prod native_jacobianEntryColumn)
  obtain ⟨J,cj,dj,hJ,hJHeight,hJPos,hJCarry,hDerivative⟩:=
    derivative_polynomial_evaluation_with_retained_oracle F
      (jacobianCoefficientSource coeff) v' B' I a' j c d
      hBits hHeight hPositive (native_jacobianCoefficientSource coeff hCoeff)
      (hv.comp ComputableTidilyInPolyTime.unframe) (hB.comp ComputableTidilyInPolyTime.unframe)
      hI (ha.comp ComputableTidilyInPolyTime.unframe)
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
          MvPolynomial.eval (fun u : Fin (v x)=>(a x : ℚ)^((B x)^u.val))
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
            MvPolynomial.eval (fun k : Fin (v root)=>(a root : ℚ)^((B root)^k.val))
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
          (fun u : Fin (v x)=>(a x : ℚ)^((B x)^u.val)) (MvPolynomial.pderiv (s k) (H i))) := by
      apply Matrix.ext
      intro i k
      exact hEntries i k
    rw [hMat]
    symm
    rw [RingHom.map_det]
    rfl
end APSCounting893.Main
end Component_2

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution
    (F : Word → ℕ) (coeff : Word × (ℕ × ℕ) → Word) (m v B a : Word → ℕ)
    (column : Word × ℕ → ℕ) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hCoeff : ComputableTidilyInPolyTime coeff (encPair encBits (encPair encNat encNat)) encBits)
    (hm : ComputableTidilyInPolyTime m encBits encNat)
    (hv : ComputableTidilyInPolyTime v encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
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
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=
          MvPolynomial.eval (fun k : Fin (v x)=>(a x : ℚ)^((B x)^k.val))
            (Matrix.of (fun i k : Fin (m x)=>MvPolynomial.pderiv (s k) (H i))).det := by
  exact selected_jacobian_evaluation_with_retained_oracle_proof F coeff m v B a column j c d hBits hHeight hPositive hCoeff hm hv hB ha hColumn hRows hVariables
