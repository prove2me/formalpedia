-- Prove2me | solution 1 for APSCounting893.Main.auxiliary_generic_product
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T00:21:13.312763+00:00
-- url     : https://prove2.me/submissions/a22662e7-b63c-4550-a13b-bc36bc2ead79

import Definitions.hex_44.hex_ad.Def_APSCounting893_Main_AuxiliaryResultantData
import Definitions.hex_bb.hex_88.Def_APSCounting893_Main_FieldLineGeometry
import Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
import Definitions.hex_19.hex_c9.Def_APSCounting893_Main_Resultant
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Theorems.hex_45.hex_1f.Thm_APSCounting893_Main_field_generic_line_system_finite_nonempty
import Theorems.hex_a8.hex_50.Thm_APSCounting893_Main_finite_zero_resultant_base_change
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
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

noncomputable def splitVariable {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) : Polynomial (MvPolynomial (Fin n) K) :=
  ∑ e ∈ p.support, Polynomial.monomial (e v) (MvPolynomial.monomial (e.erase v) (p.coeff e))

lemma splitVariable_zero {K : Type} [CommRing K] {n : ℕ} (v : Fin n) :
    splitVariable v (0 : MvPolynomial (Fin n) K) = 0 := by simp [splitVariable]

lemma splitVariable_monomial {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (e : Fin n →₀ ℕ) (a : K) :
    splitVariable v (monomial e a) = Polynomial.monomial (e v) (monomial (e.erase v) a) := by
  classical
  by_cases ha : a = 0
  · simp [ha, splitVariable_zero]
  · simp [splitVariable, support_monomial, ha]

lemma splitVariable_add {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p q : MvPolynomial (Fin n) K) :
    splitVariable v (p + q) = splitVariable v p + splitVariable v q := by
  classical
  change Finsupp.sum (AddMonoidAlgebra.coeff (p + q))
    (fun e a => Polynomial.monomial (e v) (monomial (e.erase v) a)) =
      Finsupp.sum (AddMonoidAlgebra.coeff p) (fun e a => Polynomial.monomial (e v) (monomial (e.erase v) a)) +
      Finsupp.sum (AddMonoidAlgebra.coeff q) (fun e a => Polynomial.monomial (e v) (monomial (e.erase v) a))
  rw [AddMonoidAlgebra.coeff_add]
  apply Finsupp.sum_add_index
  · intro e; simp
  · intro e a b; simp

lemma splitVariable_mul {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p q : MvPolynomial (Fin n) K) :
    splitVariable v (p * q) = splitVariable v p * splitVariable v q := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p r hp hr => simp only [add_mul, splitVariable_add, hp, hr]
  | monomial e a =>
    induction q using MvPolynomial.induction_on' with
    | add q r hq hr => simp only [mul_add, splitVariable_add, hq, hr]
    | monomial f b =>
      rw [monomial_mul, splitVariable_monomial, splitVariable_monomial, splitVariable_monomial,
        Polynomial.monomial_mul_monomial, monomial_mul]
      simp only [Finsupp.add_apply, Finsupp.erase_add]

lemma splitVariable_coeff {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) (k : ℕ) :
    (splitVariable v p).coeff k = coefficientIn v k p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [splitVariable_add, Polynomial.coeff_add, hp, hq, coefficientIn_add]
  | monomial e a =>
    rw [splitVariable_monomial, Polynomial.coeff_monomial, coefficientIn_monomial]
    have he : e.erase v = e - Finsupp.single v (e v) := by
      ext i
      by_cases hi : i = v
      · subst i; simp
      · simp [hi]
    split_ifs with h
    · rw [h] at he
      rw [he]
    · rfl

lemma splitVariable_eval {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) :
    Polynomial.eval (X v) (splitVariable v p) = p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [splitVariable_add, Polynomial.eval_add, hp, hq]
  | monomial e a =>
    rw [splitVariable_monomial, Polynomial.eval_monomial]
    rw [X_pow_eq_monomial, monomial_mul, mul_one]
    rw [Finsupp.erase_add_single]

lemma splitVariable_ne_zero {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) (hp : p ≠ 0) : splitVariable v p ≠ 0 := by
  intro h
  have hh := splitVariable_eval v p
  rw [h, Polynomial.eval_zero] at hh
  exact hp hh.symm

end APSCounting893.Main
end Component_1

section Component_2

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

noncomputable def splitBivariate {K : Type} [CommRing K] :
    MvPolynomial (Fin 2) K →+* Polynomial (Polynomial K) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
    (fun j => if j = 0 then Polynomial.X else Polynomial.C Polynomial.X)

noncomputable def bivariateOther {K : Type} [CommRing K] :
    MvPolynomial (Fin 2) K →+* Polynomial K :=
  MvPolynomial.eval₂Hom Polynomial.C (fun j => if j = 0 then 0 else Polynomial.X)

lemma splitBivariate_monomial {K : Type} [CommRing K] (e : Fin 2 →₀ ℕ) (a : K) :
    splitBivariate (monomial e a) = Polynomial.monomial (e 0) (Polynomial.monomial (e 1) a) := by
  change MvPolynomial.eval₂ _ _ (monomial e a) = _
  rw [MvPolynomial.eval₂_monomial, e.prod_fintype _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp only [RingHom.comp_apply, ite_true, ite_false, one_ne_zero]
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
    map_mul, map_pow]
  ring

lemma bivariateOther_monomial {K : Type} [CommRing K] (e : Fin 2 →₀ ℕ) (a : K) :
    bivariateOther (monomial e a) = if e 0 = 0 then Polynomial.monomial (e 1) a else 0 := by
  change MvPolynomial.eval₂ _ _ (monomial e a) = _
  rw [MvPolynomial.eval₂_monomial, e.prod_fintype _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp only [ite_true, ite_false, one_ne_zero]
  by_cases h : e 0 = 0
  · simp only [h, pow_zero, one_mul, ite_true]
    exact Polynomial.C_mul_X_pow_eq_monomial
  · simp [h, zero_pow h]

lemma splitBivariate_coeff {K : Type} [CommRing K] (p : MvPolynomial (Fin 2) K) (k : ℕ) :
    (splitBivariate p).coeff k = bivariateOther (coefficientIn 0 k p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, coefficientIn_add, map_add, hp, hq]
  | monomial e a =>
    rw [splitBivariate_monomial, Polynomial.coeff_monomial, coefficientIn_monomial]
    by_cases h : e 0 = k
    · simp [h, bivariateOther_monomial, Finsupp.tsub_apply, Finsupp.single_apply]
    · simp only [h, Ne.symm h, ite_false, map_zero]

noncomputable def unsplitBivariate {K : Type} [CommRing K] :
    Polynomial (Polynomial K) →+* MvPolynomial (Fin 2) K :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)) (MvPolynomial.X 0)

lemma unsplit_splitBivariate {K : Type} [CommRing K] (p : MvPolynomial (Fin 2) K) :
    unsplitBivariate (splitBivariate p) = p := by
  have hh : (unsplitBivariate (K := K)).comp splitBivariate = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [unsplitBivariate, splitBivariate]
    · intro j
      fin_cases j <;> simp [unsplitBivariate, splitBivariate]
  exact RingHom.congr_fun hh p

lemma splitBivariate_injective {K : Type} [CommRing K] :
    Function.Injective (splitBivariate (K := K)) := by
  intro p q hpq
  rw [← unsplit_splitBivariate p, ← unsplit_splitBivariate q, hpq]

end APSCounting893.Main
end Component_2

section Component_3

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma trailingCoefficient_eq_split {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) :
    trailingCoefficient v p = (splitVariable v p).trailingCoeff := by
  classical
  by_cases hp : p = 0
  · subst p
    simp [trailingCoefficient, splitVariable_zero]
  · have hsplit := splitVariable_ne_zero v p hp
    rw [Polynomial.trailingCoeff]
    rw [splitVariable_coeff]
    apply trailingCoefficient_eq_of_min
    · rw [← splitVariable_coeff]
      exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hsplit
    · intro j hj
      rw [← splitVariable_coeff]
      exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hj

lemma trailingCoefficient_mul {K : Type} [CommRing K] [NoZeroDivisors K] {n : ℕ}
    (v : Fin n) (p q : MvPolynomial (Fin n) K) :
    trailingCoefficient v (p * q) = trailingCoefficient v p * trailingCoefficient v q := by
  rw [trailingCoefficient_eq_split, splitVariable_mul, Polynomial.trailingCoeff_mul,
    ← trailingCoefficient_eq_split, ← trailingCoefficient_eq_split]

lemma splitVariable_C {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (a : K) : splitVariable v (C a) = Polynomial.C (C a) := by
  change splitVariable v (monomial 0 a) = _
  rw [splitVariable_monomial]
  simp

lemma trailingCoefficient_C {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (a : K) : trailingCoefficient v (C a) = C a := by
  rw [trailingCoefficient_eq_split, splitVariable_C]
  simp [Polynomial.trailingCoeff, Polynomial.natTrailingDegree_C]

noncomputable def trailingCoefficientHom {K : Type} [CommRing K] [NoZeroDivisors K] {n : ℕ}
    (v : Fin n) : MvPolynomial (Fin n) K →* MvPolynomial (Fin n) K where
  toFun := trailingCoefficient v
  map_one' := by simpa using trailingCoefficient_C v (1 : K)
  map_mul' := trailingCoefficient_mul v

lemma trailingCoefficient_pow {K : Type} [CommRing K] [NoZeroDivisors K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) (m : ℕ) :
    trailingCoefficient v (p ^ m) = trailingCoefficient v p ^ m :=
  (trailingCoefficientHom v).map_pow p m

lemma trailingCoefficient_prod {K : Type} [CommRing K] [NoZeroDivisors K] {n : ℕ}
    {ι : Type} (v : Fin n) (s : Finset ι) (p : ι → MvPolynomial (Fin n) K) :
    trailingCoefficient v (∏ i ∈ s, p i) = ∏ i ∈ s, trailingCoefficient v (p i) :=
  map_prod (trailingCoefficientHom v) p s

end APSCounting893.Main
end Component_3

section Component_4

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma coefficientIn_zero_mul {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p q : MvPolynomial (Fin n) K) :
    coefficientIn v 0 (p * q) = coefficientIn v 0 p * coefficientIn v 0 q := by
  rw [← splitVariable_coeff, splitVariable_mul, Polynomial.mul_coeff_zero,
    splitVariable_coeff, splitVariable_coeff]

lemma coefficientIn_zero_C {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (a : K) : coefficientIn v 0 (C a) = C a := by
  rw [← splitVariable_coeff, splitVariable_C, Polynomial.coeff_C_zero]

lemma coefficientIn_neg {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (p : MvPolynomial (Fin n) K) :
    coefficientIn v k (-p) = -coefficientIn v k p := by
  classical
  ext e
  simp only [coefficientIn_coeff, coeff_neg]
  split_ifs <;> simp

lemma coefficientIn_sub {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (p q : MvPolynomial (Fin n) K) :
    coefficientIn v k (p - q) = coefficientIn v k p - coefficientIn v k q := by
  rw [sub_eq_add_neg, coefficientIn_add, coefficientIn_neg, sub_eq_add_neg]

lemma coefficientIn_zero_X {K : Type} [CommRing K] {n : ℕ}
    (v j : Fin n) : coefficientIn v 0 (X j : MvPolynomial (Fin n) K) =
      if j = v then 0 else X j := by
  classical
  change coefficientIn v 0 (monomial (Finsupp.single j 1) (1 : K)) = _
  rw [coefficientIn_monomial]
  by_cases hj : j = v
  · subst j; simp
  · simp [Finsupp.single_apply, hj, Ne.symm hj]
    rfl

lemma coefficientIn_zero_pow {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) (m : ℕ) :
    coefficientIn v 0 (p ^ m) = coefficientIn v 0 p ^ m := by
  induction m with
  | zero => simpa using coefficientIn_zero_C v (1 : K)
  | succ m ih => rw [pow_succ, coefficientIn_zero_mul, ih, pow_succ]

lemma trailingCoefficient_eq_of_zero_coeff {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) (hp : coefficientIn v 0 p ≠ 0) :
    trailingCoefficient v p = coefficientIn v 0 p :=
  trailingCoefficient_eq_of_min v p 0 hp (fun j hj => False.elim (Nat.not_lt_zero j hj))

end APSCounting893.Main
end Component_4

section Component_5

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

noncomputable def coefficientZeroHom {K : Type} [CommRing K] {n : ℕ} (v : Fin n) :
    MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) K where
  toFun := coefficientIn v 0
  map_zero' := coefficientIn_zero _ _
  map_one' := coefficientIn_zero_C v 1
  map_add' := coefficientIn_add v 0
  map_mul' := coefficientIn_zero_mul v

lemma bivariateOther_recover {K : Type} [CommRing K] (p : MvPolynomial (Fin 2) K) :
    Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X 1) (bivariateOther p) = coefficientIn 0 0 p := by
  have hh : (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (1 : Fin 2))).comp bivariateOther =
      coefficientZeroHom (K := K) 0 := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, bivariateOther, MvPolynomial.eval₂Hom_C,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      exact (coefficientIn_zero_C _ _).symm
    · intro j
      fin_cases j <;> simp [bivariateOther, coefficientZeroHom, coefficientIn_zero_X]
  exact RingHom.congr_fun hh p

lemma coefficientIn_zero_idempotent {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (k : ℕ) (p : MvPolynomial (Fin n) K) :
    coefficientIn v 0 (coefficientIn v k p) = coefficientIn v k p := by
  ext e
  simp only [coefficientIn_coeff, Finsupp.single_zero, add_zero]
  split_ifs <;> rfl

lemma bivariateOther_coefficient_ne_zero {K : Type} [CommRing K]
    (k : ℕ) (p : MvPolynomial (Fin 2) K) (hp : coefficientIn 0 k p ≠ 0) :
    bivariateOther (coefficientIn 0 k p) ≠ 0 := by
  intro hz
  have hh := bivariateOther_recover (coefficientIn 0 k p)
  rw [hz, Polynomial.eval₂_zero, coefficientIn_zero_idempotent] at hh
  exact hp hh.symm

lemma bivariate_trailingCoeff {K : Type} [CommRing K] (p : MvPolynomial (Fin 2) K) :
    (splitBivariate p).trailingCoeff = bivariateOther (trailingCoefficient 0 p) := by
  classical
  by_cases hp : p = 0
  · simp [hp, trailingCoefficient]
  have hs : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  let k := (p.support.image (fun e => e 0)).min' (hs.image _)
  have hcoef : coefficientIn 0 k p ≠ 0 := by
    apply (coefficientIn_ne_zero_iff 0 k p).mpr
    exact Finset.mem_image.mp (Finset.min'_mem _ (hs.image _))
  have hsplit : splitBivariate p ≠ 0 := fun hz => hp (splitBivariate_injective (by simpa using hz))
  have hcoeff : (splitBivariate p).coeff k ≠ 0 := by
    rw [splitBivariate_coeff]
    exact bivariateOther_coefficient_ne_zero k p hcoef
  have hlower : ∀ j < k, (splitBivariate p).coeff j = 0 := by
    intro j hj
    rw [splitBivariate_coeff]
    have hz : coefficientIn 0 j p = 0 := by
      by_contra hn
      obtain ⟨e, he, hev⟩ := (coefficientIn_ne_zero_iff 0 j p).mp hn
      have hkj : k ≤ j := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨e, he, hev⟩)
      omega
    rw [hz, map_zero]
  have hdeg : (splitBivariate p).natTrailingDegree = k :=
    le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero hcoeff)
      (Polynomial.le_natTrailingDegree hsplit hlower)
  rw [Polynomial.trailingCoeff, hdeg, splitBivariate_coeff]
  rw [trailingCoefficient, dif_pos hs]

end APSCounting893.Main
end Component_5

section Component_6

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace APSCounting893.Main

lemma polynomial_trailingCoeff_map_injective {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) (p : Polynomial R) :
    (p.map f).trailingCoeff = f p.trailingCoeff := by
  by_cases hp : p = 0
  · simp [hp, Polynomial.trailingCoeff, Polynomial.natTrailingDegree_zero]
  have hm : (p.map f).coeff p.natTrailingDegree ≠ 0 := by
    rw [Polynomial.coeff_map]
    exact fun h => (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp) (hf (h.trans f.map_zero.symm))
  have hp' : p.map f ≠ 0 := fun h => hm (by simp [h])
  have hd : (p.map f).natTrailingDegree = p.natTrailingDegree :=
    le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero hm)
      (Polynomial.le_natTrailingDegree hp' (fun j hj => by
        rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hj, map_zero]))
  rw [Polynomial.trailingCoeff, hd, Polynomial.coeff_map]
  rfl

end APSCounting893.Main
end Component_6

section Component_7

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma splitVariable_X {K : Type} [CommRing K] {n : ℕ} (v j : Fin n) :
    splitVariable v (MvPolynomial.X j : MvPolynomial (Fin n) K) =
      if j = v then Polynomial.X else Polynomial.C (MvPolynomial.X j) := by
  classical
  change splitVariable v (monomial (Finsupp.single j 1) (1 : K)) = _
  rw [splitVariable_monomial]
  by_cases hj : j = v
  · subst j
    simp
    exact Polynomial.monomial_one_one_eq_X
  · simp [hj, Ne.symm hj, Finsupp.single_apply]
    rfl

noncomputable def splitVariableRingHom {K : Type} [CommRing K] {n : ℕ} (v : Fin n) :
    MvPolynomial (Fin n) K →+* Polynomial (MvPolynomial (Fin n) K) where
  toFun := splitVariable v
  map_zero' := splitVariable_zero v
  map_one' := by simpa using splitVariable_C v (1 : K)
  map_add' := splitVariable_add v
  map_mul' := splitVariable_mul v

lemma splitVariable_fin_zero {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin (n+1)) K) :
    splitVariable 0 p = Polynomial.map (MvPolynomial.rename Fin.succ).toRingHom
      (MvPolynomial.finSuccEquiv K n p) := by
  have hh : (splitVariableRingHom (K := K) (0 : Fin (n+1))) =
      (Polynomial.mapRingHom (MvPolynomial.rename Fin.succ).toRingHom).comp (MvPolynomial.finSuccEquiv K n).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change splitVariable 0 (MvPolynomial.C c) = _
      rw [splitVariable_C]
      have hc : MvPolynomial.finSuccEquiv K n (MvPolynomial.C c) =
          Polynomial.C (MvPolynomial.C c) := (MvPolynomial.finSuccEquiv K n).commutes c
      change Polynomial.C (MvPolynomial.C c) = Polynomial.map _ (MvPolynomial.finSuccEquiv K n (MvPolynomial.C c))
      rw [hc, Polynomial.map_C]
      change Polynomial.C (MvPolynomial.C c) = Polynomial.C (MvPolynomial.rename Fin.succ (MvPolynomial.C c))
      rw [MvPolynomial.rename_C]
    · intro j
      change splitVariable 0 (MvPolynomial.X j) = _
      rw [splitVariable_X]
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [MvPolynomial.finSuccEquiv_X_zero]
      · simp [MvPolynomial.finSuccEquiv_X_succ]
  exact RingHom.congr_fun hh p

lemma trailingCoefficient_fin_zero {K : Type} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin (n+1)) K) :
    trailingCoefficient 0 p = MvPolynomial.rename Fin.succ (MvPolynomial.finSuccEquiv K n p).trailingCoeff := by
  rw [trailingCoefficient_eq_split, splitVariable_fin_zero,
    polynomial_trailingCoeff_map_injective _ (MvPolynomial.rename_injective _ (Fin.succ_injective n))]
  rfl

end APSCounting893.Main
end Component_7

section Component_8

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main

lemma splitVariable_rename_succ {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) :
    splitVariable v.succ (MvPolynomial.rename Fin.succ p) =
      Polynomial.map (MvPolynomial.rename Fin.succ).toRingHom (splitVariable v p) := by
  have hh : (splitVariableRingHom (K := K) v.succ).comp (MvPolynomial.rename Fin.succ).toRingHom =
      (Polynomial.mapRingHom (MvPolynomial.rename Fin.succ).toRingHom).comp (splitVariableRingHom v) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change splitVariable v.succ (MvPolynomial.rename Fin.succ (MvPolynomial.C c)) = _
      rw [MvPolynomial.rename_C, splitVariable_C]
      change Polynomial.C (MvPolynomial.C c) = Polynomial.map _ (splitVariable v (MvPolynomial.C c))
      rw [splitVariable_C, Polynomial.map_C]
      change Polynomial.C (MvPolynomial.C c) = Polynomial.C (MvPolynomial.rename Fin.succ (MvPolynomial.C c))
      rw [MvPolynomial.rename_C]
    · intro j
      change splitVariable v.succ (MvPolynomial.rename Fin.succ (MvPolynomial.X j)) = _
      rw [MvPolynomial.rename_X, splitVariable_X]
      change (if j.succ = v.succ then Polynomial.X else Polynomial.C (MvPolynomial.X j.succ)) =
        Polynomial.map _ (splitVariable v (MvPolynomial.X j))
      rw [splitVariable_X]
      simp only [Fin.succ_inj]
      by_cases hj : j = v
      · simp [hj]
      · simp [hj]
  exact RingHom.congr_fun hh p

lemma trailingCoefficient_rename_succ {K : Type} [CommRing K] {n : ℕ}
    (v : Fin n) (p : MvPolynomial (Fin n) K) :
    trailingCoefficient v.succ (MvPolynomial.rename Fin.succ p) =
      MvPolynomial.rename Fin.succ (trailingCoefficient v p) := by
  rw [trailingCoefficient_eq_split, splitVariable_rename_succ,
    polynomial_trailingCoeff_map_injective _ (MvPolynomial.rename_injective _ (Fin.succ_injective n)),
    ← trailingCoefficient_eq_split]
  rfl

end APSCounting893.Main
end Component_8

section Component_9
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open MvPolynomial
namespace APSCounting893.Main
noncomputable def bivariateParameter {K E : Type} [CommRing K] [CommRing E]
    (phi : Polynomial K →+* E) : MvPolynomial (Fin 2) K →+* Polynomial E :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (phi.comp Polynomial.C))
    (fun j => if j = 0 then Polynomial.C (phi Polynomial.X) else Polynomial.X)

lemma bivariateParameter_split_swap {K E : Type} [CommRing K] [CommRing E]
    (phi : Polynomial K →+* E) (p : MvPolynomial (Fin 2) K) :
    bivariateParameter phi p =
      Polynomial.map phi (splitBivariate
        (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) p)) := by
  have h : bivariateParameter phi =
      (Polynomial.mapRingHom phi).comp
        ((splitBivariate (K := K)).comp
          (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)).toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change bivariateParameter phi (C c) =
        Polynomial.map phi (splitBivariate (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (C c)))
      simp [bivariateParameter, splitBivariate]
    · intro j
      change bivariateParameter phi (X j) =
        Polynomial.map phi (splitBivariate (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (X j)))
      fin_cases j <;> simp [bivariateParameter, splitBivariate]
  exact RingHom.congr_fun h p

lemma bivariateParameter_injective {K E : Type} [CommRing K] [CommRing E]
    (phi : Polynomial K →+* E) (hPhi : Function.Injective phi) :
    Function.Injective (bivariateParameter phi) := by
  intro p q hpq
  apply MvPolynomial.rename_injective (Equiv.swap (0 : Fin 2) 1) (Equiv.swap _ _).injective
  apply splitBivariate_injective
  apply Polynomial.map_injective phi hPhi
  rw [← bivariateParameter_split_swap, ← bivariateParameter_split_swap, hpq]

noncomputable def threeVariableParameter {K E : Type} [CommRing K] [CommRing E]
    (phi : Polynomial K →+* E) : MvPolynomial (Fin 3) K →+* MvPolynomial (Fin 2) E :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (phi.comp Polynomial.C))
    (fun j => if j = 0 then MvPolynomial.X 0 else
      if j = 1 then MvPolynomial.C (phi Polynomial.X) else MvPolynomial.X 1)

lemma split_threeVariableParameter {K E : Type} [CommRing K] [CommRing E]
    (phi : Polynomial K →+* E) (p : MvPolynomial (Fin 3) K) :
    splitBivariate (threeVariableParameter phi p) =
      Polynomial.map (bivariateParameter phi) (MvPolynomial.finSuccEquiv K 2 p) := by
  have h : (splitBivariate (K := E)).comp (threeVariableParameter phi) =
      (Polynomial.mapRingHom (bivariateParameter phi)).comp (MvPolynomial.finSuccEquiv K 2).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change splitBivariate (threeVariableParameter phi (C c)) =
        Polynomial.map (bivariateParameter phi) (MvPolynomial.finSuccEquiv K 2 (C c))
      have hc : MvPolynomial.finSuccEquiv K 2 (C c) = Polynomial.C (C c) :=
        (MvPolynomial.finSuccEquiv K 2).commutes c
      rw [hc]
      simp [threeVariableParameter, splitBivariate, bivariateParameter]
    · intro j
      refine Fin.cases ?_ (fun i => ?_) j
      · simp [threeVariableParameter, splitBivariate, bivariateParameter, MvPolynomial.finSuccEquiv_X_zero]
      · change splitBivariate (threeVariableParameter phi (X i.succ)) =
          Polynomial.map (bivariateParameter phi) (MvPolynomial.finSuccEquiv K 2 (X i.succ))
        rw [MvPolynomial.finSuccEquiv_X_succ]
        fin_cases i <;> simp [threeVariableParameter, splitBivariate, bivariateParameter]
  exact RingHom.congr_fun h p

lemma threeVariableParameter_injective {K E : Type} [CommRing K] [CommRing E]
    (phi : Polynomial K →+* E) (hPhi : Function.Injective phi) :
    Function.Injective (threeVariableParameter phi) := by
  intro p q hpq
  apply (MvPolynomial.finSuccEquiv K 2).injective
  apply Polynomial.map_injective (bivariateParameter phi) (bivariateParameter_injective phi hPhi)
  rw [← split_threeVariableParameter, ← split_threeVariableParameter, hpq]

lemma threeVariableParameter_trailing {K E : Type} [CommRing K] [CommRing E]
    (phi : Polynomial K →+* E) (hPhi : Function.Injective phi)
    (p : MvPolynomial (Fin 3) K) :
    bivariateOther (trailingCoefficient 0 (threeVariableParameter phi p)) =
      bivariateParameter phi (MvPolynomial.finSuccEquiv K 2 p).trailingCoeff := by
  rw [← bivariate_trailingCoeff, split_threeVariableParameter,
    polynomial_trailingCoeff_map_injective _ (bivariateParameter_injective phi hPhi)]

noncomputable def epsilonFormalOver {K : Type} [CommRing K]
    (R : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 3) K :=
  (MvPolynomial.finSuccEquiv K 3 R).trailingCoeff

noncomputable def wFormalOver {K : Type} [CommRing K]
    (R : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 2) K :=
  (MvPolynomial.finSuccEquiv K 2 (epsilonFormalOver R)).trailingCoeff

noncomputable def epsilonParameterHom {K E : Type} [CommRing K] [CommRing E]
    (phi : Polynomial K →+* E) :
    MvPolynomial (Fin 4) K →+* Polynomial (MvPolynomial (Fin 2) E) :=
  (Polynomial.mapRingHom (threeVariableParameter phi)).comp (MvPolynomial.finSuccEquiv K 3).toRingHom

lemma epsilonParameterHom_trailingCoeff {K E : Type} [CommRing K] [CommRing E]
    (phi : Polynomial K →+* E) (hPhi : Function.Injective phi)
    (R : MvPolynomial (Fin 4) K) :
    (epsilonParameterHom phi R).trailingCoeff =
      threeVariableParameter phi (epsilonFormalOver R) := by
  change (Polynomial.map (threeVariableParameter phi) (MvPolynomial.finSuccEquiv K 3 R)).trailingCoeff = _
  rw [polynomial_trailingCoeff_map_injective _ (threeVariableParameter_injective phi hPhi)]
  rfl

lemma epsilon_w_parameter_extraction {K E : Type} [CommRing K] [CommRing E]
    (phi : Polynomial K →+* E) (hPhi : Function.Injective phi)
    (R : MvPolynomial (Fin 4) K) :
    bivariateOther (trailingCoefficient 0 (epsilonParameterHom phi R).trailingCoeff) =
      bivariateParameter phi (wFormalOver R) := by
  rw [epsilonParameterHom_trailingCoeff phi hPhi, threeVariableParameter_trailing phi hPhi]
  rfl

lemma epsilonParameterHom_C {K E : Type} [CommRing K] [CommRing E]
    (phi : Polynomial K →+* E) (c : K) :
    epsilonParameterHom phi (C c) = Polynomial.C (C (phi (Polynomial.C c))) := by
  change Polynomial.map (threeVariableParameter phi) (MvPolynomial.finSuccEquiv K 3 (C c)) = _
  rw [show MvPolynomial.finSuccEquiv K 3 (C c) = Polynomial.C (C c) from
    (MvPolynomial.finSuccEquiv K 3).commutes c, Polynomial.map_C]
  simp [threeVariableParameter]

lemma epsilonParameterHom_X {K E : Type} [CommRing K] [CommRing E]
    (phi : Polynomial K →+* E) (j : Fin 4) :
    epsilonParameterHom phi (X j) =
      if j = 0 then Polynomial.X else
      if j = 1 then Polynomial.C (X 0) else
      if j = 2 then Polynomial.C (C (phi Polynomial.X)) else Polynomial.C (X 1) := by
  change Polynomial.map (threeVariableParameter phi) (MvPolynomial.finSuccEquiv K 3 (X j)) = _
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [MvPolynomial.finSuccEquiv_X_zero]
  · rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
    fin_cases i <;> simp [threeVariableParameter]
end APSCounting893.Main
end Component_9

section Component_10
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
noncomputable def polynomialAuxiliaryParameter (K : Type) [CommRing K] :
    Polynomial K →+* MvPolynomial (Fin 4) K :=
  Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (2 : Fin 4))

noncomputable def parameterLineEquations {K : Type} [Field K] (F : FieldGeometry.RawMap K)
    (c alpha : Affine K F.n) (i : Fin (F.n+(F.n+1))) :
    MvPolynomial (Fin (F.n+(F.n+1))) (Polynomial K) :=
  FieldGeometry.affineLineEquations F c alpha (Fin.cast (Nat.add_comm _ _) i)

lemma auxiliaryEquation_parameter_map {K : Type} [Field K]
    (F : FieldGeometry.RawMap K) (c alpha : Affine K F.n)
    (i : Fin (F.n+(F.n+1))) :
    auxiliaryEquation F.F c alpha i =
      MvPolynomial.map (polynomialAuxiliaryParameter K) (parameterLineEquations F c alpha i) := by
  have hC : (polynomialAuxiliaryParameter K).comp Polynomial.C = MvPolynomial.C := by
    apply RingHom.ext
    intro c
    simp [polynomialAuxiliaryParameter]
  unfold auxiliaryEquation parameterLineEquations FieldGeometry.affineLineEquations
  generalize hJ : Fin.cast (Nat.add_comm F.n (F.n+1)) i = j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [Fin.addCases_left, map_sub, MvPolynomial.map_X,
      MvPolynomial.map_rename, MvPolynomial.map_map, hC]
  · simp only [Fin.addCases_right, map_sub, map_mul, MvPolynomial.map_C,
      MvPolynomial.map_X, polynomialAuxiliaryParameter, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, Polynomial.eval₂_mul, Polynomial.eval₂_X]

lemma epsilonParameterHom_polynomialAuxiliaryParameter
    {K E : Type} [CommRing K] [CommRing E] (phi : Polynomial K →+* E) :
    (epsilonParameterHom phi).comp (polynomialAuxiliaryParameter K) =
      (Polynomial.C : MvPolynomial (Fin 2) E →+* Polynomial (MvPolynomial (Fin 2) E)).comp
        ((MvPolynomial.C : E →+* MvPolynomial (Fin 2) E).comp phi) := by
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply, polynomialAuxiliaryParameter, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, epsilonParameterHom_C]
  · simp [polynomialAuxiliaryParameter, epsilonParameterHom_X]

lemma auxiliaryEquation_epsilon_parameter_map
    {K E : Type} [Field K] [CommRing E] (phi : Polynomial K →+* E)
    (F : FieldGeometry.RawMap K) (c alpha : Affine K F.n)
    (i : Fin (F.n+(F.n+1))) :
    MvPolynomial.map (epsilonParameterHom phi) (auxiliaryEquation F.F c alpha i) =
      MvPolynomial.map
        ((Polynomial.C : MvPolynomial (Fin 2) E →+* Polynomial (MvPolynomial (Fin 2) E)).comp
          ((MvPolynomial.C : E →+* MvPolynomial (Fin 2) E).comp phi))
        (parameterLineEquations F c alpha i) := by
  rw [auxiliaryEquation_parameter_map, MvPolynomial.map_map,
    epsilonParameterHom_polynomialAuxiliaryParameter]
end APSCounting893.Main
end Component_10

section Component_11
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma resultant_map_any_ring {R S : Type} [CommRing R] [CommRing S]
    (φ : R →+* S) {n : ℕ} (d : Fin n → ℕ) (G : Fin n → MvPolynomial (Fin n) R) :
    φ (homogeneousResultant d G)=homogeneousResultant d (fun i => MvPolynomial.map φ (G i)) := by
  unfold homogeneousResultant
  rw [MvPolynomial.eval₂_comp_left]
  have hcast : φ.comp (Int.castRingHom R)=Int.castRingHom S := by ext z; simp
  rw [hcast]
  apply MvPolynomial.eval₂Hom_congr rfl _ rfl
  funext v
  rw [MvPolynomial.coeff_map]
  rfl
end APSCounting893.Main
end Component_11

section Component_12
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
noncomputable def polynomialResultant {K σ : Type} [CommRing K] {n : ℕ}
    (d : Fin n → ℕ) (G : Fin n → MvPolynomial (Fin (n+1)) (Polynomial K))
    (H : MvPolynomial (Fin (n+1)) (MvPolynomial σ K)) : Polynomial (MvPolynomial σ K) :=
  homogeneousResultant (Fin.lastCases 2 d)
    (Fin.lastCases (MvPolynomial.map Polynomial.C H)
      (fun i => MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C : K →+* MvPolynomial σ K)) (G i)))

lemma polynomial_resultant_evaluation {K E σ : Type} [CommRing K] [CommRing E] {n : ℕ}
    (f : K →+* E) (t : E) (d : Fin n → ℕ)
    (G : Fin n → MvPolynomial (Fin (n+1)) (Polynomial K))
    (H : MvPolynomial (Fin (n+1)) (MvPolynomial σ K)) :
    Polynomial.eval₂ (MvPolynomial.map f) (MvPolynomial.C t) (polynomialResultant d G H) =
      homogeneousResultant (Fin.lastCases 2 d)
        (Fin.lastCases (MvPolynomial.map (MvPolynomial.map f) H)
          (fun i => MvPolynomial.map (MvPolynomial.C : E →+* MvPolynomial σ E)
            (MvPolynomial.map (Polynomial.eval₂RingHom f t) (G i)))) := by
  let φ : Polynomial (MvPolynomial σ K) →+* MvPolynomial σ E :=
    Polynomial.eval₂RingHom (MvPolynomial.map f) (MvPolynomial.C t)
  have hC : φ.comp Polynomial.C = MvPolynomial.map f := by
    apply RingHom.ext
    intro p
    exact Polynomial.eval₂_C _ _
  have hP : φ.comp (Polynomial.mapRingHom (MvPolynomial.C : K →+* MvPolynomial σ K)) =
      (MvPolynomial.C : E →+* MvPolynomial σ E).comp (Polynomial.eval₂RingHom f t) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      change Polynomial.eval₂ (MvPolynomial.map f) (MvPolynomial.C t)
        (Polynomial.map (MvPolynomial.C : K →+* MvPolynomial σ K) (Polynomial.C c)) =
        MvPolynomial.C (f c)
      rw [Polynomial.map_C, Polynomial.eval₂_C, MvPolynomial.map_C]
    · simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      change Polynomial.eval₂ (MvPolynomial.map f) (MvPolynomial.C t)
        (Polynomial.map (MvPolynomial.C : K →+* MvPolynomial σ K) Polynomial.X) = MvPolynomial.C t
      rw [Polynomial.map_X, Polynomial.eval₂_X]
  change φ (homogeneousResultant (Fin.lastCases 2 d) _) = _
  rw [resultant_map_any_ring]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.lastCases_last, MvPolynomial.map_map, hC]
  · simp only [Fin.lastCases_castSucc, MvPolynomial.map_map, hP]
end APSCounting893.Main
end Component_12

section Component_13
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma trailingCoefficient_map_injective {R S : Type} [CommRing R] [CommRing S]
    {n : ℕ} (f : R →+* S) (hf : Function.Injective f)
    (v : Fin n) (p : MvPolynomial (Fin n) R) :
    trailingCoefficient v (MvPolynomial.map f p) =
      MvPolynomial.map f (trailingCoefficient v p) := by
  classical
  unfold trailingCoefficient
  simp only [MvPolynomial.support_map_of_injective p hf]
  split_ifs
  · exact coefficientIn_map f v _ p
  · simp

lemma polynomial_resultant_map {R S σ : Type} [CommRing R] [CommRing S] {n : ℕ}
    (f : R →+* S) (d : Fin n → ℕ)
    (G : Fin n → MvPolynomial (Fin (n+1)) (Polynomial R))
    (H : MvPolynomial (Fin (n+1)) (MvPolynomial σ R)) :
    Polynomial.map (MvPolynomial.map f) (polynomialResultant d G H) =
      polynomialResultant d
        (fun i => MvPolynomial.map (Polynomial.mapRingHom f) (G i))
        (MvPolynomial.map (MvPolynomial.map f) H) := by
  let phi : Polynomial (MvPolynomial σ R) →+* Polynomial (MvPolynomial σ S) :=
    Polynomial.mapRingHom (MvPolynomial.map f)
  have hC : phi.comp Polynomial.C =
      (Polynomial.C : MvPolynomial σ S →+* Polynomial (MvPolynomial σ S)).comp
        (MvPolynomial.map f) := by
    apply RingHom.ext
    intro p
    change Polynomial.map (MvPolynomial.map f) (Polynomial.C p) =
      Polynomial.C (MvPolynomial.map f p)
    exact Polynomial.map_C _
  have hP : phi.comp (Polynomial.mapRingHom (MvPolynomial.C : R →+* MvPolynomial σ R)) =
      (Polynomial.mapRingHom (MvPolynomial.C : S →+* MvPolynomial σ S)).comp
        (Polynomial.mapRingHom f) := by
    apply Polynomial.ringHom_ext
    · intro c
      change Polynomial.map (MvPolynomial.map f)
          (Polynomial.map (MvPolynomial.C : R →+* MvPolynomial σ R) (Polynomial.C c)) =
        Polynomial.map (MvPolynomial.C : S →+* MvPolynomial σ S)
          (Polynomial.map f (Polynomial.C c))
      simp only [Polynomial.map_C, MvPolynomial.map_C]
    · change Polynomial.map (MvPolynomial.map f)
          (Polynomial.map (MvPolynomial.C : R →+* MvPolynomial σ R) Polynomial.X) =
        Polynomial.map (MvPolynomial.C : S →+* MvPolynomial σ S)
          (Polynomial.map f Polynomial.X)
      simp only [Polynomial.map_X]
  change phi (homogeneousResultant (Fin.lastCases 2 d) _) = _
  rw [resultant_map_any_ring]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.lastCases_last, MvPolynomial.map_map, hC]
  · simp only [Fin.lastCases_castSucc, MvPolynomial.map_map, hP]

lemma filtered_polynomial_resultant_map_injective
    {R S : Type} [CommRing R] [CommRing S] {n : ℕ}
    (f : R →+* S) (hf : Function.Injective f) (d : Fin n → ℕ)
    (G : Fin n → MvPolynomial (Fin (n+1)) (Polynomial R))
    (H : MvPolynomial (Fin (n+1)) (MvPolynomial (Fin 2) R)) :
    trailingCoefficient (0 : Fin 2)
      (polynomialResultant d
        (fun i => MvPolynomial.map (Polynomial.mapRingHom f) (G i))
        (MvPolynomial.map (MvPolynomial.map f) H)).trailingCoeff =
      MvPolynomial.map f
        (trailingCoefficient (0 : Fin 2) (polynomialResultant d G H).trailingCoeff) := by
  rw [← polynomial_resultant_map]
  rw [polynomial_trailingCoeff_map_injective (MvPolynomial.map f)
    (MvPolynomial.map_injective f hf)]
  exact trailingCoefficient_map_injective f hf _ _
end APSCounting893.Main
end Component_13

section Component_14
set_option autoImplicit false
set_option maxHeartbeats 500000
open MvPolynomial
namespace APSCounting893.Main

lemma homogenizeAll_coefficient_map {K L : Type} [CommRing K] [CommRing L] {n : ℕ}
    (f : K →+* L) (d : ℕ) (p : MvPolynomial (Fin n) K) :
    MvPolynomial.map f (homogenizeAll d p)=homogenizeAll d (MvPolynomial.map f p) := by
  classical
  unfold homogenizeAll
  rw [map_sum]
  simp only [MvPolynomial.map_monomial,MvPolynomial.coeff_map]
  apply (Finset.sum_subset (MvPolynomial.support_map_subset f p) ?_).symm
  intro e he hne
  have hz : f (p.coeff e)=0 := by
    by_contra hn
    exact hne (by simpa only [MvPolynomial.mem_support_iff,MvPolynomial.coeff_map] using hn)
  rw [hz]
  exact MvPolynomial.monomial_zero

end APSCounting893.Main
end Component_14

section Component_15
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
noncomputable def homogenizedMonomialPerturbation {K : Type} [CommRing K] {N : ℕ}
    (f : Fin N → MvPolynomial (Fin N) K) (d : Fin N → ℕ) (i : Fin N) :
    MvPolynomial (Fin (N+1)) (Polynomial K) :=
  homogenizeAll (d i) (MvPolynomial.map Polynomial.C (f i)) +
    C Polynomial.X * X i.succ ^ d i

lemma mapped_polynomial_degree_bound {R S σ : Type} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (p : MvPolynomial σ R) :
    (MvPolynomial.map f p).totalDegree ≤ p.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro e he
  exact MvPolynomial.le_totalDegree (MvPolynomial.support_map_subset f p he)

end APSCounting893.Main
end Component_15

section Component_16
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
noncomputable def parametricSeparatingQuadratic {K : Type} [CommRing K] {N : ℕ}
    (lam : Fin N → K) : MvPolynomial (Fin (N+1)) (MvPolynomial (Fin 2) K) :=
  C (X 1) * X 0 ^ 2 - X 0 * (∑ j : Fin N, C (C (lam j)) * X j.succ) +
    ∑ j : Fin N, C (X 0 ^ (j.val+1)) * X j.succ ^ 2

end APSCounting893.Main
end Component_16

section Component_17
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma homogenizedMonomialPerturbation_coefficient_map
    {R S : Type} [CommRing R] [CommRing S] {N : ℕ}
    (phi : R →+* S) (f : Fin N → MvPolynomial (Fin N) R) (d : Fin N → ℕ) (i : Fin N) :
    MvPolynomial.map (Polynomial.mapRingHom phi) (homogenizedMonomialPerturbation f d i) =
      homogenizedMonomialPerturbation (fun j => MvPolynomial.map phi (f j)) d i := by
  have hC : (Polynomial.mapRingHom phi).comp Polynomial.C =
      (Polynomial.C : S →+* Polynomial S).comp phi := by
    apply RingHom.ext
    intro c
    change Polynomial.map phi (Polynomial.C c) = Polynomial.C (phi c)
    exact Polynomial.map_C _
  have hX : (Polynomial.mapRingHom phi) Polynomial.X = Polynomial.X := by
    change Polynomial.map phi Polynomial.X = Polynomial.X
    exact Polynomial.map_X _
  simp only [homogenizedMonomialPerturbation, map_add, homogenizeAll_coefficient_map,
    MvPolynomial.map_map, hC, map_mul, MvPolynomial.map_C, hX, map_pow, MvPolynomial.map_X]

lemma parametricSeparatingQuadratic_coefficient_map
    {R S : Type} [CommRing R] [CommRing S] {N : ℕ}
    (phi : R →+* S) (lam : Fin N → R) :
    MvPolynomial.map (MvPolynomial.map phi) (parametricSeparatingQuadratic lam) =
      parametricSeparatingQuadratic (fun j => phi (lam j)) := by
  simp only [parametricSeparatingQuadratic, map_add, map_sub, map_mul, map_pow, map_sum,
    MvPolynomial.map_C, MvPolynomial.map_X]

end APSCounting893.Main
end Component_17

section Component_18
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma auxiliaryPerturbedEquation_epsilon_parameter_map
    {K E : Type} [Field K] [CommRing E] (phi : Polynomial K →+* E)
    (F : FieldGeometry.RawMap K) (c alpha : Affine K F.n)
    (d : Fin (F.n+(F.n+1)) → ℕ) (i : Fin (F.n+(F.n+1))) :
    MvPolynomial.map (epsilonParameterHom phi) (auxiliaryPerturbedEquation F.F c alpha d i) =
      MvPolynomial.map (Polynomial.mapRingHom (MvPolynomial.C : E →+* MvPolynomial (Fin 2) E))
        (homogenizedMonomialPerturbation
          (fun j => MvPolynomial.map phi (parameterLineEquations F c alpha j)) d i) := by
  have hEps : epsilonParameterHom phi (X (0 : Fin 4)) = Polynomial.X := by
    simpa using epsilonParameterHom_X phi (0 : Fin 4)
  rw [homogenizedMonomialPerturbation_coefficient_map]
  simp only [auxiliaryPerturbedEquation, map_add, homogenizeAll_coefficient_map,
    auxiliaryEquation_epsilon_parameter_map, map_mul, MvPolynomial.map_C, hEps,
    map_pow, MvPolynomial.map_X, homogenizedMonomialPerturbation,
    MvPolynomial.map_map, RingHom.comp_assoc]

lemma auxiliaryHForm_epsilon_parameter_map
    {K E : Type} [Field K] [CommRing E] (phi : Polynomial K →+* E)
    (n : ℕ) (lam : Fin (n+1) → K) :
    MvPolynomial.map (epsilonParameterHom phi) (auxiliaryHForm lam) =
      MvPolynomial.map
        (Polynomial.C : MvPolynomial (Fin 2) E →+* Polynomial (MvPolynomial (Fin 2) E))
        (parametricSeparatingQuadratic
          (Fin.addCases (fun _ : Fin n => (0 : E)) (fun j => phi (Polynomial.C (lam j))))) := by
  have hW : epsilonParameterHom phi (X (1 : Fin 4)) = Polynomial.C (X (0 : Fin 2)) := by
    simpa using epsilonParameterHom_X phi (1 : Fin 4)
  have hT : epsilonParameterHom phi (X (3 : Fin 4)) = Polynomial.C (X (1 : Fin 2)) := by
    simpa using epsilonParameterHom_X phi (3 : Fin 4)
  have hBlock :
      (∑ j : Fin (n+(n+1)),
        C (C (Fin.addCases (fun _ : Fin n => (0 : E))
          (fun j => phi (Polynomial.C (lam j))) j)) * X j.succ :
        MvPolynomial (Fin (n+(n+1)+1)) (MvPolynomial (Fin 2) E)) =
      ∑ j : Fin (n+1), C (C (phi (Polynomial.C (lam j)))) * X (j.natAdd n).succ := by
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, map_zero, zero_mul,
      Finset.sum_const_zero, zero_add]
  unfold parametricSeparatingQuadratic
  rw [hBlock]
  simp only [auxiliaryHForm, map_add, map_sub, map_mul, map_pow, map_sum,
    MvPolynomial.map_C, MvPolynomial.map_X, hW, hT, epsilonParameterHom_C]

lemma auxiliaryResultant_epsilon_parameter_map
    {K E : Type} [Field K] [CommRing E] (phi : Polynomial K →+* E)
    (F : FieldGeometry.RawMap K) (c alpha : Affine K F.n) (lam : Fin (F.n+1) → K)
    (d : Fin (F.n+(F.n+1)) → ℕ) :
    epsilonParameterHom phi (auxiliaryResultant F.F c alpha lam d) =
      polynomialResultant d
        (homogenizedMonomialPerturbation
          (fun j => MvPolynomial.map phi (parameterLineEquations F c alpha j)) d)
        (parametricSeparatingQuadratic
          (Fin.addCases (fun _ : Fin F.n => (0 : E))
            (fun j => phi (Polynomial.C (lam j))))) := by
  unfold auxiliaryResultant polynomialResultant
  rw [resultant_map_any_ring]
  congr 1
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.lastCases_last]
    exact auxiliaryHForm_epsilon_parameter_map phi F.n lam
  · simp only [Fin.lastCases_castSucc]
    exact auxiliaryPerturbedEquation_epsilon_parameter_map phi F c alpha d j
end APSCounting893.Main
end Component_18

section Component_19
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma auxiliary_filtered_base_change
    {K E : Type} [Field K] [CommRing E] (phi : Polynomial K →+* E)
    (hPhi : Function.Injective phi) (F : FieldGeometry.RawMap K)
    (c alpha : Affine K F.n) (lam : Fin (F.n+1) → K)
    (d : Fin (F.n+(F.n+1)) → ℕ) :
    trailingCoefficient (0 : Fin 2)
      (epsilonParameterHom phi (auxiliaryResultant F.F c alpha lam d)).trailingCoeff =
      MvPolynomial.map phi
        (trailingCoefficient (0 : Fin 2)
          (polynomialResultant d (homogenizedMonomialPerturbation (parameterLineEquations F c alpha) d)
            (parametricSeparatingQuadratic
              (Fin.addCases (fun _ : Fin F.n => (0 : Polynomial K))
                (fun j => Polynomial.C (lam j))))).trailingCoeff) := by
  let lamR : Fin (F.n+(F.n+1)) → Polynomial K :=
    Fin.addCases (fun _ : Fin F.n => 0) (fun j => Polynomial.C (lam j))
  let fE := fun j => MvPolynomial.map phi (parameterLineEquations F c alpha j)
  have hG : (fun i => MvPolynomial.map (Polynomial.mapRingHom phi)
      (homogenizedMonomialPerturbation (parameterLineEquations F c alpha) d i)) =
      homogenizedMonomialPerturbation fE d := by
    funext i
    exact homogenizedMonomialPerturbation_coefficient_map phi _ d i
  have hLam : (fun j => phi (lamR j)) =
      Fin.addCases (fun _ : Fin F.n => (0 : E)) (fun j => phi (Polynomial.C (lam j))) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [lamR]
  have hMap := filtered_polynomial_resultant_map_injective phi hPhi d
    (homogenizedMonomialPerturbation (parameterLineEquations F c alpha) d)
    (parametricSeparatingQuadratic lamR)
  rw [hG, parametricSeparatingQuadratic_coefficient_map, hLam] at hMap
  rw [auxiliaryResultant_epsilon_parameter_map]
  exact hMap
end APSCounting893.Main
end Component_19

section Component_20
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
open scoped LaurentSeries RatFunc
namespace APSCounting893.Main.LaurentValuationData
lemma parameter_order {K : Type} [Field K] (D : LaurentValuationData K) :
    D.valuation D.parameter.val=1 := by
  change D.valuation (algebraMap (LaurentSeries K) (AlgebraicLaurentField K)
    (HahnSeries.single (1 : ℤ) (1 : K)))=1
  rw [D.base_order,HahnSeries.orderTop_single one_ne_zero,WithTop.map_coe]
  norm_num
@[simp] lemma residue_parameter {K : Type} [Field K] (D : LaurentValuationData K) :
    D.residue D.parameter=0 := by
  apply (D.residue_positive D.parameter).mpr
  rw [parameter_order]
  norm_num
lemma polynomial_map_residue {K : Type} [Field K] (D : LaurentValuationData K) (p : Polynomial K) :
    D.residue (D.polynomialMap p)=p.eval 0 := by
  have he : D.residue.comp D.polynomialMap=Polynomial.evalRingHom (0 : K) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp [polynomialMap]
    · simp [polynomialMap]
  exact RingHom.congr_fun he p
lemma polynomial_to_laurent_constant {K : Type} [Field K] (c : K) :
    algebraMap (Polynomial K) (LaurentSeries K) (Polynomial.C c)=HahnSeries.C c := by
  change algebraMap (Polynomial K) (LaurentSeries K) (algebraMap K (Polynomial K) c)=_
  rw [HahnSeries.algebraMap_apply',
    ←IsScalarTower.algebraMap_apply K (Polynomial K) (PowerSeries K)]
  simp only [HahnSeries.algebraMap_apply',PowerSeries.algebraMap_apply,
    Algebra.algebraMap_self,RingHom.id_apply,HahnSeries.ofPowerSeries_C]
lemma polynomial_to_laurent_X {K : Type} [Field K] :
    algebraMap (Polynomial K) (LaurentSeries K) Polynomial.X=HahnSeries.single (1 : ℤ) (1 : K) := by
  rw [IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K)]
  exact RatFunc.coe_X
lemma polynomial_map_underlying {K : Type} [Field K] (D : LaurentValuationData K) :
    D.ring.subtype.comp D.polynomialMap=
      (algebraMap (LaurentSeries K) (AlgebraicLaurentField K)).comp
        (algebraMap (Polynomial K) (LaurentSeries K)) := by
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply,polynomialMap,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
      coefficient_val,polynomial_to_laurent_constant]
    rfl
  · simp only [RingHom.comp_apply,polynomialMap,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,
      polynomial_to_laurent_X]
    rfl
lemma polynomial_map_injective {K : Type} [Field K] (D : LaurentValuationData K) :
    Function.Injective D.polynomialMap := by
  have hBase : Function.Injective (algebraMap (Polynomial K) (LaurentSeries K)) := by
    have he : algebraMap (Polynomial K) (LaurentSeries K)=
        (algebraMap (RatFunc K) (LaurentSeries K)).comp (algebraMap (Polynomial K) (RatFunc K)) := by
      apply RingHom.ext
      intro p
      exact IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (LaurentSeries K) p
    rw [he]
    exact (algebraMap (RatFunc K) (LaurentSeries K)).injective.comp
      (IsFractionRing.injective (Polynomial K) (RatFunc K))
  have h := (algebraMap (LaurentSeries K) (AlgebraicLaurentField K)).injective.comp hBase
  have hComp : Function.Injective (D.ring.subtype.comp D.polynomialMap) := by
    rw [polynomial_map_underlying]
    exact h
  exact fun x y hxy => hComp (congrArg D.ring.subtype hxy)
end APSCounting893.Main.LaurentValuationData
end Component_20

section Component_21
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main.LaurentValuationData
lemma coefficient_algebra_map (K : Type) [Field K] :
    algebraMap K (AlgebraicLaurentField K) = constantEmbedding K := by
  apply RingHom.ext
  intro c
  rw [IsScalarTower.algebraMap_apply K (LaurentSeries K) (AlgebraicLaurentField K)]
  change algebraMap (LaurentSeries K) (AlgebraicLaurentField K)
      (algebraMap K (LaurentSeries K) c) =
    algebraMap (LaurentSeries K) (AlgebraicLaurentField K) (HahnSeries.C c)
  congr 1
  simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, HahnSeries.ofPowerSeries_C]

lemma parameter_transcendental {K : Type} [Field K] (V : LaurentValuationData K) :
    Transcendental K V.parameter.val := by
  apply transcendental_iff_injective.mpr
  have hEq : (Polynomial.aeval V.parameter.val).toRingHom =
      V.ring.subtype.comp V.polynomialMap := by
    apply Polynomial.ringHom_ext
    · intro c
      change (Polynomial.aeval V.parameter.val) (Polynomial.C c) =
        V.ring.subtype (V.polynomialMap (Polynomial.C c))
      rw [Polynomial.aeval_C, coefficient_algebra_map]
      simp only [polynomialMap, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      rfl
    · change (Polynomial.aeval V.parameter.val) Polynomial.X =
        V.ring.subtype (V.polynomialMap Polynomial.X)
      rw [Polynomial.aeval_X]
      simp only [polynomialMap, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      rfl
  change Function.Injective (Polynomial.aeval V.parameter.val).toRingHom
  rw [hEq]
  exact Subtype.val_injective.comp V.polynomial_map_injective
end APSCounting893.Main.LaurentValuationData
end Component_21

section Component_22
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma auxiliary_generic_product_proof
    (K : Type) [Field K] [IsAlgClosed K] (V : LaurentValuationData K)
    (F : FieldGeometry.ReducedMap K) (D : FieldGeometry.LineData F)
    (lam : Fin (F.n+1) → K) (d : Fin (F.n+(F.n+1)) → ℕ)
    (hd : ∀ i, 0 < d i)
    (hDegree : ∀ i, (parameterLineEquations F.toRawMap D.c D.alpha i).totalDegree ≤ d i) :
    ∃ (S : Finset (Fin (F.n+(F.n+1)) → AlgebraicLaurentField K))
      (M : (Fin (F.n+(F.n+1)) → AlgebraicLaurentField K) → ℕ)
      (c : AlgebraicLaurentField K),
      c ≠ 0 ∧ S.Nonempty ∧
      (S : Set _) = {z | ∀ i, eval₂ (V.ring.subtype.comp V.polynomialMap) z
        (FieldGeometry.affineLineEquations F.toRawMap D.c D.alpha i) = 0} ∧
      (∀ z ∈ S, 0 < M z) ∧
      bivariateParameter (V.ring.subtype.comp V.polynomialMap)
        (wFormalOver (auxiliaryResultant F.F D.c D.alpha lam d)) =
        Polynomial.C c * ∏ z ∈ S,
          (Polynomial.X - Polynomial.C
            (∑ j : Fin (F.n+1),
              LaurentValuationData.constantEmbedding K (lam j) * z (j.natAdd F.n))) ^ M z := by
  classical
  let E := AlgebraicLaurentField K
  let phi : Polynomial K →+* E := V.ring.subtype.comp V.polynomialMap
  have hPhi : Function.Injective phi := Subtype.val_injective.comp V.polynomial_map_injective
  have hPhiC (c : K) : phi (Polynomial.C c) = LaurentValuationData.constantEmbedding K c := by
    simp only [phi, RingHom.comp_apply, LaurentValuationData.polynomialMap,
      Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    rfl
  obtain ⟨hFinite, hNonempty⟩ := field_generic_line_system_finite_nonempty K V F D
  let S := hFinite.toFinset
  have hSRaw : (S : Set _) = {z | ∀ i, eval₂ phi z
      (FieldGeometry.affineLineEquations F.toRawMap D.c D.alpha i) = 0} := by
    ext z
    change (z ∈ hFinite.toFinset) ↔ _
    rw [Set.Finite.mem_toFinset]
  have hSNonempty : S.Nonempty := by
    obtain ⟨z, hz⟩ := hNonempty
    refine ⟨z, ?_⟩
    change z ∈ hFinite.toFinset
    rw [Set.Finite.mem_toFinset]
    exact hz
  let fR := parameterLineEquations F.toRawMap D.c D.alpha
  have hEval (z : Fin (F.n+(F.n+1)) → E) (i : Fin (F.n+(F.n+1))) :
      eval z (MvPolynomial.map phi (fR i)) = eval₂ phi z (fR i) := by
    change eval₂ (RingHom.id E) z (MvPolynomial.map phi (fR i)) = _
    rw [MvPolynomial.eval₂_map]
    rfl
  have hSMapped : (S : Set _) = {z | ∀ i, eval z (MvPolynomial.map phi (fR i)) = 0} := by
    rw [hSRaw]
    ext z
    simp only [Set.mem_setOf_eq, hEval]
    constructor
    · intro hz i
      exact hz (Fin.cast (Nat.add_comm _ _) i)
    · intro hz j
      let i : Fin (F.n+(F.n+1)) := Fin.cast (Nat.add_comm (F.n+1) F.n) j
      have hji : Fin.cast (Nat.add_comm F.n (F.n+1)) i = j := Fin.ext rfl
      have h := hz i
      change eval₂ phi z
        (FieldGeometry.affineLineEquations F.toRawMap D.c D.alpha
          (Fin.cast (Nat.add_comm F.n (F.n+1)) i)) = 0 at h
      rwa [hji] at h
  let lamR : Fin (F.n+(F.n+1)) → Polynomial K :=
    Fin.addCases (fun _ : Fin F.n => 0) (fun j => Polynomial.C (lam j))
  obtain ⟨M, c, hc, hM, hFactor⟩ :=
    finite_zero_resultant_base_change (Polynomial K) E phi hPhi
      (F.n+(F.n+1)) (by omega) fR d hd hDegree S hSMapped lamR
  change MvPolynomial.map phi
      (trailingCoefficient (0 : Fin 2)
        (polynomialResultant d (homogenizedMonomialPerturbation fR d)
          (parametricSeparatingQuadratic lamR)).trailingCoeff) = _ at hFactor
  have hAux := auxiliary_filtered_base_change phi hPhi F.toRawMap D.c D.alpha lam d
  change trailingCoefficient (0 : Fin 2)
      (epsilonParameterHom phi (auxiliaryResultant F.F D.c D.alpha lam d)).trailingCoeff =
    MvPolynomial.map phi
      (trailingCoefficient (0 : Fin 2)
        (polynomialResultant d (homogenizedMonomialPerturbation fR d)
          (parametricSeparatingQuadratic lamR)).trailingCoeff) at hAux
  have hProduct := hAux.trans hFactor
  have hLinear (z : Fin (F.n+(F.n+1)) → E) :
      (∑ j : Fin (F.n+(F.n+1)), phi (lamR j) * z j) =
      ∑ j : Fin (F.n+1), LaurentValuationData.constantEmbedding K (lam j) * z (j.natAdd F.n) := by
    rw [Fin.sum_univ_add]
    simp only [lamR, Fin.addCases_left, Fin.addCases_right, map_zero, zero_mul,
      Finset.sum_const_zero, zero_add, hPhiC]
  simp only [hLinear] at hProduct
  have hPolynomial := congrArg (bivariateOther (K := E)) hProduct
  rw [epsilon_w_parameter_extraction phi hPhi] at hPolynomial
  simp only [map_mul, map_prod, map_pow, map_sub, bivariateOther,
    MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', show (1 : Fin 2) ≠ 0 by decide,
    ite_false] at hPolynomial
  exact ⟨S, M, c, hc, hSNonempty, hSRaw, hM, hPolynomial⟩
end APSCounting893.Main
end Component_22

section Component_23
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
open MvPolynomial
lemma bivariateParameter_laurent {K : Type} [Field K] (V : LaurentValuationData K) :
    bivariateParameter (V.ring.subtype.comp V.polynomialMap) =
      MvPolynomial.eval₂Hom (Polynomial.C.comp (LaurentValuationData.constantEmbedding K))
        (fun j : Fin 2 => if j = 0 then Polynomial.C V.parameter.val else Polynomial.X) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [bivariateParameter, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
      LaurentValuationData.polynomialMap, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    rfl
  · intro j
    simp only [bivariateParameter, MvPolynomial.eval₂Hom_X']
    split_ifs with hj
    · congr 1
      simp only [RingHom.comp_apply, LaurentValuationData.polynomialMap,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      rfl
    · rfl
end APSCounting893.Main
end Component_23

section Component_24
set_option autoImplicit false
end Component_24

open APSCounting893.Main
open MvPolynomial
theorem solution
    (K : Type) [Field K] [IsAlgClosed K] (V : LaurentValuationData K)
    (F : FieldGeometry.ReducedMap K) (D : FieldGeometry.LineData F)
    (lam : Fin (F.n+1) → K) (d : Fin (F.n+(F.n+1)) → ℕ)
    (hd : ∀ i, 0 < d i)
    (hDegree : ∀ i, (FieldGeometry.affineLineEquations F.toRawMap D.c D.alpha (Fin.cast (Nat.add_comm F.n (F.n+1)) i)).totalDegree ≤ d i) :
    ∃ (S : Finset (Fin (F.n+(F.n+1)) → AlgebraicLaurentField K))
      (M : (Fin (F.n+(F.n+1)) → AlgebraicLaurentField K) → ℕ)
      (c : AlgebraicLaurentField K),
      c ≠ 0 ∧ S.Nonempty ∧
      (S : Set _) = {z | ∀ i, eval₂ (V.ring.subtype.comp V.polynomialMap) z
        (FieldGeometry.affineLineEquations F.toRawMap D.c D.alpha i) = 0} ∧
      (∀ z ∈ S, 0 < M z) ∧
      MvPolynomial.eval₂Hom
        (Polynomial.C.comp (LaurentValuationData.constantEmbedding K))
        (fun j : Fin 2 => if j = 0 then Polynomial.C V.parameter.val else Polynomial.X)
        (MvPolynomial.finSuccEquiv K 2
          (MvPolynomial.finSuccEquiv K 3
            (auxiliaryResultant F.F D.c D.alpha lam d)).trailingCoeff).trailingCoeff =
        Polynomial.C c * ∏ z ∈ S,
          (Polynomial.X - Polynomial.C
            (∑ j : Fin (F.n+1),
              LaurentValuationData.constantEmbedding K (lam j) * z (j.natAdd F.n))) ^ M z := by
  obtain ⟨S, M, c, hc, hSNonempty, hS, hM, hFactor⟩ :=
    auxiliary_generic_product_proof K V F D lam d hd hDegree
  refine ⟨S, M, c, hc, hSNonempty, hS, hM, ?_⟩
  rw [bivariateParameter_laurent V] at hFactor
  simpa only [wFormalOver, epsilonFormalOver] using hFactor
