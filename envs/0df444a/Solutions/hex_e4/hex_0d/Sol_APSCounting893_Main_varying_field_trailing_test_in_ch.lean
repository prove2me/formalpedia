-- Prove2me | solution 1 for APSCounting893.Main.varying_field_trailing_test_in_ch
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T00:31:55.29195+00:00
-- url     : https://prove2.me/submissions/981c485d-0ea8-4429-8bbf-dc47d7f8a48d

import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Theorems.hex_e4.hex_c8.Thm_APSCounting893_Main_characteristic_free_trailing_test_in_ch
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0

set_option autoImplicit false
open MvPolynomial
namespace APSCounting893.Main

lemma coefficientIn_zero {K : Type} [CommRing K] {n : ℕ} (v : Fin n) (k : ℕ) :
    coefficientIn v k (0 : MvPolynomial (Fin n) K) = 0 := by
  simp [coefficientIn]

lemma coefficientIn_monomial {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (e : Fin n →₀ ℕ) (a : K) :
    coefficientIn v k (monomial e a) =
      if e v = k then monomial (e - Finsupp.single v k) a else 0 := by
  classical
  by_cases ha : a = 0
  · simp [ha, coefficientIn_zero]
  · simp [coefficientIn, support_monomial, ha]

lemma coefficientIn_add {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (p q : MvPolynomial (Fin n) K) :
    coefficientIn v k (p + q) = coefficientIn v k p + coefficientIn v k q := by
  classical
  change Finsupp.sum (AddMonoidAlgebra.coeff (p + q))
    (fun e a => if e v = k then monomial (e - Finsupp.single v k) a else 0) =
    Finsupp.sum (AddMonoidAlgebra.coeff p)
      (fun e a => if e v = k then monomial (e - Finsupp.single v k) a else 0) +
    Finsupp.sum (AddMonoidAlgebra.coeff q)
      (fun e a => if e v = k then monomial (e - Finsupp.single v k) a else 0)
  rw [AddMonoidAlgebra.coeff_add]
  apply Finsupp.sum_add_index
  · intro e; split_ifs <;> simp
  · intro e a b; split_ifs <;> simp

lemma coefficientIn_sum {K : Type} [CommRing K] {n : ℕ} {ι : Type}
    (v : Fin n) (k : ℕ) (s : Finset ι) (p : ι → MvPolynomial (Fin n) K) :
    coefficientIn v k (∑ i ∈ s, p i) = ∑ i ∈ s, coefficientIn v k (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coefficientIn_zero]
  | @insert i s hi ih => simp [hi, coefficientIn_add, ih]

lemma coefficientIn_coeff {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (p : MvPolynomial (Fin n) K) (e : Fin n →₀ ℕ) :
    (coefficientIn v k p).coeff e =
      if e v = 0 then p.coeff (e + Finsupp.single v k) else 0 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [coefficientIn_add, coeff_add, hp, hq, coeff_add]
    split_ifs <;> simp
  | monomial d a =>
    rw [coefficientIn_monomial]
    by_cases hd : d v = k
    · rw [if_pos hd]
      by_cases he : e v = 0
      · rw [if_pos he, coeff_monomial, coeff_monomial]
        have hle : Finsupp.single v k ≤ d := Finsupp.single_le_iff.mpr hd.ge
        have hi : d - Finsupp.single v k = e ↔ d = e + Finsupp.single v k := by
          constructor
          · intro h; rw [← h, tsub_add_cancel_of_le hle]
          · intro h; simp [h]
        simp only [hi]
      · rw [if_neg he, coeff_monomial]
        have hi : d - Finsupp.single v k ≠ e := by
          intro h
          have := congrArg (fun f : Fin n →₀ ℕ => f v) h
          simp [Finsupp.tsub_apply, hd] at this
          exact he this.symm
        simp [hi]
    · rw [if_neg hd, coeff_zero]
      split_ifs with he
      · rw [coeff_monomial]
        have hi : d ≠ e + Finsupp.single v k := by
          intro h; apply hd
          simpa [he] using congrArg (fun f : Fin n →₀ ℕ => f v) h
        simp [hi]
      · rfl

lemma coefficientIn_ne_zero_iff {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (p : MvPolynomial (Fin n) K) :
    coefficientIn v k p ≠ 0 ↔ ∃ e ∈ p.support, e v = k := by
  classical
  constructor
  · intro h
    obtain ⟨e, he⟩ := exists_coeff_ne_zero h
    rw [coefficientIn_coeff] at he
    split_ifs at he with hv
    · refine ⟨e + Finsupp.single v k, mem_support_iff.mpr he, ?_⟩
      simp [hv]
    · exact (he rfl).elim
  · rintro ⟨e, he, hv⟩ h
    have ha : (e - Finsupp.single v k) v = 0 := by simp [Finsupp.tsub_apply, hv]
    have hb : e - Finsupp.single v k + Finsupp.single v k = e :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hv.ge)
    have := congrArg (coeff (e - Finsupp.single v k)) h
    simpa [coefficientIn_coeff, ha, hb, mem_support_iff.mp he] using this

lemma trailingCoefficient_ne_zero {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) (hp : p ≠ 0) :
    trailingCoefficient v p ≠ 0 := by
  classical
  have hs : p.support.Nonempty := support_nonempty.mpr hp
  rw [trailingCoefficient, dif_pos hs, coefficientIn_ne_zero_iff]
  exact Finset.mem_image.mp (Finset.min'_mem _ (hs.image _))

lemma coefficientIn_totalDegree_le {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (p : MvPolynomial (Fin n) K) :
    (coefficientIn v k p).totalDegree ≤ p.totalDegree := by
  classical
  unfold totalDegree
  apply Finset.sup_le
  intro e he
  have hc := mem_support_iff.mp he
  rw [coefficientIn_coeff] at hc
  split_ifs at hc with hv
  · have hd := le_totalDegree (mem_support_iff.mpr hc)
    have hadd : (e + Finsupp.single v k).sum (fun _ a => a) =
        e.sum (fun _ a => a) + k := by
      simp [Finsupp.sum_add_index']
    rw [hadd] at hd
    exact (Nat.le_add_right _ _).trans hd
  · exact (hc rfl).elim

lemma trailingCoefficient_totalDegree_le {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) :
    (trailingCoefficient v p).totalDegree ≤ p.totalDegree := by
  classical
  unfold trailingCoefficient
  split_ifs
  · exact coefficientIn_totalDegree_le ..
  · simp

lemma trailingCoefficient_eq_of_min {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) (k : ℕ)
    (hk : coefficientIn v k p ≠ 0)
    (hmin : ∀ j < k, coefficientIn v j p = 0) :
    trailingCoefficient v p = coefficientIn v k p := by
  classical
  obtain ⟨e, he, hv⟩ := (coefficientIn_ne_zero_iff v k p).mp hk
  have hs : p.support.Nonempty := ⟨e, he⟩
  rw [trailingCoefficient, dif_pos hs]
  congr 1
  apply le_antisymm
  · apply Finset.min'_le
    exact Finset.mem_image.mpr ⟨e, he, hv⟩
  · by_contra h
    have hlt := Nat.lt_of_not_ge h
    obtain ⟨d, hd, heq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hs.image (fun e => e v)))
    have hz := hmin _ hlt
    exact ((coefficientIn_ne_zero_iff v _ p).mpr ⟨d, hd, heq⟩) hz

lemma coefficientIn_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (v : Fin n) (k : ℕ) (p : MvPolynomial (Fin n) K) :
    coefficientIn v k (MvPolynomial.map f p) =
      MvPolynomial.map f (coefficientIn v k p) := by
  classical
  ext e
  simp only [coefficientIn_coeff, coeff_map]
  split_ifs <;> simp

lemma trailingCoefficient_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (v : Fin n) (p : MvPolynomial (Fin n) K)
    (hp : MvPolynomial.map f (trailingCoefficient v p) ≠ 0) :
    trailingCoefficient v (MvPolynomial.map f p) =
      MvPolynomial.map f (trailingCoefficient v p) := by
  classical
  have hs : p.support.Nonempty := by
    by_contra h
    simp [trailingCoefficient, h] at hp
  let k := (p.support.image (fun e => e v)).min' (hs.image _)
  have htc : trailingCoefficient v p = coefficientIn v k p := by
    simp [trailingCoefficient, hs, k]
  rw [htc] at hp ⊢
  rw [← coefficientIn_map] at hp ⊢
  apply trailingCoefficient_eq_of_min v _ k hp
  intro j hj
  rw [coefficientIn_map]
  have hz : coefficientIn v j p = 0 := by
    by_contra h
    obtain ⟨e, he, hv⟩ := (coefficientIn_ne_zero_iff v j p).mp h
    have hkj : k ≤ j := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨e, he, hv⟩)
    omega
  simp [hz]

end APSCounting893.Main
end Component_0

section Component_1
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma coefficientIn_zero_pattern {K L : Type} [CommRing K] [CommRing L]
    {n : ℕ} (v : Fin n) (j : ℕ)
    (p : MvPolynomial (Fin n) K) (q : MvPolynomial (Fin n) L)
    (hZero : ∀ e,p.coeff e=0 ↔ q.coeff e=0) :
    ∀ e,(coefficientIn v j p).coeff e=0 ↔ (coefficientIn v j q).coeff e=0 := by
  intro e
  rw [coefficientIn_coeff,coefficientIn_coeff]
  split_ifs <;> simp only [hZero,iff_self]
lemma trailingCoefficient_zero_pattern {K L : Type} [CommRing K] [CommRing L]
    {n : ℕ} (v : Fin n)
    (p : MvPolynomial (Fin n) K) (q : MvPolynomial (Fin n) L)
    (hZero : ∀ e,p.coeff e=0 ↔ q.coeff e=0) :
    ∀ e,(trailingCoefficient v p).coeff e=0 ↔ (trailingCoefficient v q).coeff e=0 := by
  classical
  have hSupport : p.support=q.support := by
    ext e
    simp only [MvPolynomial.mem_support_iff,not_congr (hZero e)]
  intro e
  simp only [trailingCoefficient,hSupport]
  split_ifs with h
  · exact coefficientIn_zero_pattern v _ p q hZero e
  · simp
lemma trailing_zero_support_invariant {K L : Type} [CommRing K] [CommRing L]
    {n : ℕ} (order : List (Fin n)) (horder : order.Nodup)
    (p : MvPolynomial (Fin n) K) (q : MvPolynomial (Fin n) L)
    (hZero : ∀ e,p.coeff e=0 ↔ q.coeff e=0) :
    MvPolynomial.eval (fun _ => (0 : K)) (nestedTrailing order p)=0 ↔
      MvPolynomial.eval (fun _ => (0 : L)) (nestedTrailing order q)=0 := by
  induction order generalizing p q with
  | nil => simpa only [nestedTrailing,List.foldl_nil,MvPolynomial.eval_zero',MvPolynomial.constantCoeff_eq] using hZero 0
  | cons v vs ih =>
      change MvPolynomial.eval (fun _ => (0 : K))
        (nestedTrailing vs (trailingCoefficient v p))=0 ↔ _
      exact ih (List.nodup_cons.mp horder).2 (trailingCoefficient v p)
        (trailingCoefficient v q) (trailingCoefficient_zero_pattern v p q hZero)
end APSCounting893.Main
end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
open MvPolynomial
noncomputable def supportPolynomialShadow {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) K) : MvPolynomial (Fin n) ℚ :=
  ∑ e∈p.support,MvPolynomial.monomial e 1
open Classical in
lemma support_polynomial_shadow_coeff {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) K) (e : Fin n →₀ ℕ) :
    (supportPolynomialShadow p).coeff e=if p.coeff e=0 then 0 else 1 := by
  classical
  unfold supportPolynomialShadow
  simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp only [MvPolynomial.mem_support_iff]
  by_cases h:p.coeff e=0 <;> simp [h]
lemma support_polynomial_shadow_support {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) K) : (supportPolynomialShadow p).support=p.support := by
  classical
  ext e
  rw [MvPolynomial.mem_support_iff,MvPolynomial.mem_support_iff,support_polynomial_shadow_coeff]
  by_cases h:p.coeff e=0 <;> simp [h]
lemma support_polynomial_shadow_degree {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) K) : (supportPolynomialShadow p).totalDegree=p.totalDegree := by
  classical
  simp only [MvPolynomial.totalDegree,support_polynomial_shadow_support]
lemma support_polynomial_shadow_nonzero {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) K) (hp:p≠0) : supportPolynomialShadow p≠0 := by
  intro h
  have hs:=support_polynomial_shadow_support p
  rw [h,MvPolynomial.support_zero] at hs
  exact hp (MvPolynomial.support_eq_empty.mp hs.symm)
lemma support_polynomial_shadow_trailing {K : Type} [CommRing K] {n : ℕ}
    (order : List (Fin n)) (horder:order.Nodup) (p : MvPolynomial (Fin n) K) :
    MvPolynomial.eval (fun _=>(0:K)) (nestedTrailing order p)=0 ↔
      MvPolynomial.eval (fun _=>(0:ℚ)) (nestedTrailing order (supportPolynomialShadow p))=0 := by
  apply trailing_zero_support_invariant order horder
  intro e
  rw [support_polynomial_shadow_coeff]
  by_cases h:p.coeff e=0 <;> simp [h]
end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 100000
namespace APSCounting893.Main
lemma varying_field_trailing_test_in_ch_proof
    (K : Word → Type) [∀ x, CommRing (K x)]
    (R : ∀ x : Word, MvPolynomial (Fin 4) (K x)) (c d : ℕ)
    (hNonzero : ∀ x, R x ≠ 0)
    (hDegree : ∀ x, (R x).totalDegree ≤ 2^polyBound c d x.length)
    (Z : Language) (hZ : InCountingHierarchy Z)
    (hZero : ∀ x e, Z (coefficientQuery x e .numerator 0) ↔ (R x).coeff e = 0) :
    ∃ L : Language, InCountingHierarchy L ∧
      ∀ x, L x ↔ MvPolynomial.eval (fun _ => (0 : K x))
        (nestedTrailing [0,1,2] (R x)) = 0 := by
  classical
  let Q : Word → MvPolynomial (Fin 4) ℚ := fun x => supportPolynomialShadow (R x)
  have hQN : ∀ x, Q x ≠ 0 :=
    fun x => support_polynomial_shadow_nonzero (R x) (hNonzero x)
  have hQD : ∀ x, (Q x).totalDegree ≤ 2^polyBound c d x.length := by
    intro x
    exact (support_polynomial_shadow_degree (R x)).le.trans (hDegree x)
  have hQZero : ∀ x e, Z (coefficientQuery x e .numerator 0) ↔ (Q x).coeff e = 0 := by
    intro x e
    rw [hZero x e]
    change (R x).coeff e = 0 ↔ (supportPolynomialShadow (R x)).coeff e = 0
    rw [support_polynomial_shadow_coeff]
    by_cases h : (R x).coeff e = 0 <;> simp [h]
  obtain ⟨L, hL, hTest⟩ :=
    characteristic_free_trailing_test_in_ch Q c d hQN hQD Z hZ hQZero
  refine ⟨L, hL, ?_⟩
  intro x
  exact (hTest x).trans
    (support_polynomial_shadow_trailing [0,1,2] (by decide) (R x)).symm
end APSCounting893.Main
end Component_3

open APSCounting893.Main
theorem solution
    (K : Word → Type) [∀ x, CommRing (K x)]
    (R : ∀ x : Word, MvPolynomial (Fin 4) (K x)) (c d : ℕ)
    (hNonzero : ∀ x, R x ≠ 0)
    (hDegree : ∀ x, (R x).totalDegree ≤ 2^polyBound c d x.length)
    (Z : Language) (hZ : InCountingHierarchy Z)
    (hZero : ∀ x e, Z (coefficientQuery x e .numerator 0) ↔ (R x).coeff e = 0) :
    ∃ L : Language, InCountingHierarchy L ∧
      ∀ x, L x ↔ MvPolynomial.eval (fun _ => (0 : K x))
        (nestedTrailing [0,1,2] (R x)) = 0 := by
  exact varying_field_trailing_test_in_ch_proof K R c d hNonzero hDegree Z hZ hZero

