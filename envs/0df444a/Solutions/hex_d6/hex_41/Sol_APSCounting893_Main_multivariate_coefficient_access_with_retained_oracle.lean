-- Prove2me | solution 1 for APSCounting893.Main.multivariate_coefficient_access_with_retained_oracle
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T23:54:48.339133+00:00
-- url     : https://prove2.me/submissions/b1802693-7589-4b90-adfb-84e0bbfa4506

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_9e.hex_ec.Def_APSCounting893_Main_KroneckerPackingData
import Definitions.hex_8d.hex_55.Def_APSCounting893_Main_UniformRationalFormulas
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Theorems.hex_24.hex_8e.Thm_APSCounting893_Main_univariate_coefficient_access_with_retained_oracle
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
namespace APSCounting893.Main
open Turing.MultiTapeTM
def formulaNodeCode (x : Word) (path : List ℕ) : Word := encPair encBits (encList encNat) (x,path)
end APSCounting893.Main
end Component_0

section Component_1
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
end Component_1

section Component_2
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
end Component_2

section Component_3
set_option autoImplicit false
namespace APSCounting893.Main
open MvPolynomial

lemma kroneckerPolynomial_monomial {R : Type} [CommSemiring R] {n : ℕ}
    (B : ℕ) (e : Fin n →₀ ℕ) (a : R) :
    kroneckerPolynomial B (MvPolynomial.monomial e a)=
      Polynomial.monomial (kroneckerExponent B e) a := by
  classical
  unfold kroneckerPolynomial
  rw [MvPolynomial.eval₂Hom_monomial]
  have hp : e.prod (fun (i : Fin n) (k : ℕ)=>((Polynomial.X : Polynomial R)^(B^i.val))^k)=
      (Polynomial.X : Polynomial R)^(kroneckerExponent B e) := by
    rw [Finsupp.prod_fintype]
    · simp only [←pow_mul,Finset.prod_pow_eq_pow_sum]
      congr 1
      unfold kroneckerExponent
      apply Finset.sum_congr rfl
      intro i hi
      rw [Nat.mul_comm]
    · intro i
      simp
  rw [hp,Polynomial.C_mul_X_pow_eq_monomial]

lemma kroneckerPolynomial_coeff {R : Type} [CommSemiring R] {n : ℕ}
    (B : ℕ) (hB : 0 < B) (p : MvPolynomial (Fin n) R) (e : Fin n →₀ ℕ)
    (hSupport : ∀ f ∈ p.support,∀ i,f i < B) (he : ∀ i,e i < B) :
    (kroneckerPolynomial B p).coeff (kroneckerExponent B e)=p.coeff e := by
  classical
  have hExpand : kroneckerPolynomial B p=∑ f ∈ p.support,
      Polynomial.monomial (kroneckerExponent B f) (p.coeff f) := by
    unfold kroneckerPolynomial
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro f hf
    exact kroneckerPolynomial_monomial B f (p.coeff f)
  rw [hExpand,Polynomial.finsetSum_coeff]
  calc
    _ = (Polynomial.monomial (kroneckerExponent B e) (p.coeff e)).coeff (kroneckerExponent B e) := by
      apply Finset.sum_eq_single e
      · intro f hf hfe
        rw [Polynomial.coeff_monomial]
        have hneq : kroneckerExponent B f≠kroneckerExponent B e := by
          intro hh
          apply hfe
          apply Finsupp.ext
          exact congrFun (kroneckerExponent_injective B hB f e (hSupport f hf) he hh)
        simp only [hneq,ite_false]
      · intro hnot
        simp only [Polynomial.coeff_monomial,ite_true]
        exact not_not.mp (fun hz => hnot (MvPolynomial.mem_support_iff.mpr hz))
    _ = p.coeff e := by simp
end APSCounting893.Main

end Component_3

section Component_4
set_option autoImplicit false
namespace APSCounting893.Main

lemma kroneckerPolynomial_degree_lt {R : Type} [CommSemiring R] {n : ℕ}
    (B : ℕ) (hB : 0 < B) (p : MvPolynomial (Fin n) R)
    (hSupport : ∀ f ∈ p.support,∀ i,f i < B) :
    (kroneckerPolynomial B p).degree < (B^n : ℕ) := by
  classical
  unfold kroneckerPolynomial
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  apply (Polynomial.degree_sum_le _ _).trans_lt
  apply (Finset.sup_lt_iff (WithBot.bot_lt_coe (B^n))).mpr
  intro f hf
  change (kroneckerPolynomial B (MvPolynomial.monomial f (p.coeff f))).degree < _
  rw [kroneckerPolynomial_monomial]
  exact (Polynomial.degree_monomial_le (kroneckerExponent B f) (p.coeff f)).trans_lt (by
    exact WithBot.coe_lt_coe.mpr (kroneckerExponent_lt B hB f (hSupport f hf)))
end APSCounting893.Main
end Component_4

section Component_5
set_option autoImplicit false
namespace APSCounting893.Main
lemma kroneckerPolynomial_eval {R : Type} [CommSemiring R] {n : ℕ}
    (B : ℕ) (p : MvPolynomial (Fin n) R) (z : R) :
    (kroneckerPolynomial B p).eval z=MvPolynomial.eval (fun i=>z^(B^i.val)) p := by
  unfold kroneckerPolynomial
  change (Polynomial.evalRingHom z) ((MvPolynomial.eval₂Hom Polynomial.C
    (fun i=>Polynomial.X^(B^i.val))) p)=_
  rw [MvPolynomial.map_eval₂Hom]
  have hC : (Polynomial.evalRingHom z).comp Polynomial.C=RingHom.id R := by
    ext a
    simp [Polynomial.coe_evalRingHom]
  rw [hC]
  simp only [map_pow,Polynomial.coe_evalRingHom,Polynomial.eval_X]
  rfl
end APSCounting893.Main
end Component_5

section Component_6
set_option autoImplicit false
set_option maxRecDepth 4096
namespace APSCounting893.Main
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableTidilyInPolyTime
lemma multivariate_coefficient_access_with_retained_oracle_proof
    (F : Word → ℕ) (V : Word × ℕ → Word) (n B E : Word → ℕ) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hV : ComputableTidilyInPolyTime V (encPair encBits encNat) encBits)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hE : ComputableTidilyInPolyTime E encBits encNat) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+9951) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 6 true++x)=F x) ∧
      ∀ (x : Word) (p : MvPolynomial (Fin (n x)) ℚ) (e : Fin (n x) →₀ ℕ),
        n x ≤ x.length → 0 < B x →
        (∀ a∈p.support,∀ i,a i < B x) → (∀ i,e i < B x) →
        E x=(∑ i : Fin (n x),e i*(B x)^i.val) →
        (∀ a : Fin ((B x)^(n x)+1),
          rationalNodeValue F (V (x,a.val))=
            MvPolynomial.eval (fun i : Fin (n x)=>((a.val : ℚ)+1)^((B x)^i.val)) p) →
        rationalNodeValue G (formulaNodeCode x [])=p.coeff e := by
  let N : Word → ℕ:=fun x=>boundedKroneckerPower (x,(B x,n x))
  have hN : ComputableTidilyInPolyTime N encBits encNat :=
    native_boundedKroneckerPower.comp ((id' (encIn:=encBits)).prod (hB.prod hn))
  obtain ⟨G,C,D,hG,hGHeight,hGPos,hCarry,hValue⟩:=
    univariate_coefficient_access_with_retained_oracle F V N E j c d
      hBits hHeight hPositive hV hN hE
  refine ⟨G,C,D,hG,hGHeight,hGPos,hCarry,?_⟩
  intro x p e hnLength hBase hSupport he hIndex hValues
  have hNExact : N x=(B x)^(n x):=boundedKroneckerPower_of_le x (B x) (n x) hnLength
  have hDegree : (kroneckerPolynomial (B x) p).natDegree ≤ N x := by
    rw [hNExact]
    exact Polynomial.natDegree_le_iff_degree_le.mpr
      (kroneckerPolynomial_degree_lt (B x) hBase p hSupport).le
  have hVals : ∀ a : Fin (N x+1),rationalNodeValue F (V (x,a.val))=
      (kroneckerPolynomial (B x) p).eval ((a.val : ℚ)+1) := by
    intro a
    rw [kroneckerPolynomial_eval]
    exact hValues ⟨a.val,by rw [←hNExact];exact a.isLt⟩
  have h:=hValue x (kroneckerPolynomial (B x) p) hDegree hVals
  change E x=kroneckerExponent (B x) e at hIndex
  rw [hIndex,kroneckerPolynomial_coeff (B x) hBase p e hSupport he] at h
  exact h
end APSCounting893.Main
end Component_6

open APSCounting893.Main
open Turing.MultiTapeTM
theorem solution
    (F : Word → ℕ) (V : Word × ℕ → Word) (n B E : Word → ℕ) (j c d : ℕ)
    (hBits : AtCHLevel j (NaturalBitLanguage F))
    (hHeight : ∀ x,(F x).bits.length ≤ 2^polyBound c d x.length)
    (hPositive : RationalNodeDenominatorsPositive F)
    (hV : ComputableTidilyInPolyTime V (encPair encBits encNat) encBits)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hB : ComputableTidilyInPolyTime B encBits encNat)
    (hE : ComputableTidilyInPolyTime E encBits encNat) :
    ∃ (G : Word → ℕ) (C D : ℕ),
      AtCHLevel (j+9951) (NaturalBitLanguage G) ∧
      (∀ z,(G z).bits.length ≤ 2^polyBound C D z.length) ∧
      RationalNodeDenominatorsPositive G ∧
      (∀ x,G (List.replicate 6 true++x)=F x) ∧
      ∀ (x : Word) (p : MvPolynomial (Fin (n x)) ℚ) (e : Fin (n x) →₀ ℕ),
        n x ≤ x.length → 0 < B x →
        (∀ a∈p.support,∀ i,a i < B x) → (∀ i,e i < B x) →
        E x=(∑ i : Fin (n x),e i*(B x)^i.val) →
        (∀ a : Fin ((B x)^(n x)+1),
          rationalNodeValue F (V (x,a.val))=
            MvPolynomial.eval (fun i : Fin (n x)=>((a.val : ℚ)+1)^((B x)^i.val)) p) →
        rationalNodeValue G (encPair encBits (encList encNat) (x,[]))=p.coeff e := by
  exact multivariate_coefficient_access_with_retained_oracle_proof F V n B E j c d hBits hHeight hPositive hV hn hB hE
