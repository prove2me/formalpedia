-- Prove2me | solution 1 for CaiZhuInfo.Matrix.exact_prediction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:07:24.973124+00:00
-- url     : https://prove2.me/submissions/1e1472ad-5a2b-411f-82d2-81264648e8ae

import Mathlib
import Definitions.hex_63.hex_b4.Def_CaiZhuInfo_Matrix_matrixProduct

open MeasureTheory
open scoped Classical ENNReal

namespace CZ_PRED
open CaiZhuInfo.Matrix

theorem mass_nonneg {A : Type} (p : PMF A) (a : A) : 0 ≤ mass p a := ENNReal.toReal_nonneg

theorem sum_mass {A : Type} [Fintype A] (p : PMF A) : ∑ a, mass p a = 1 := by
  unfold mass
  rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a)]
  have h := PMF.tsum_coe p
  rw [tsum_fintype] at h
  rw [h, ENNReal.toReal_one]

theorem mass_map {A B : Type} [Fintype A] (p : PMF A) (g : A → B) (b : B) :
    mass (p.map g) b = ∑ a, if g a = b then mass p a else 0 := by
  unfold mass
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun a _ => by split_ifs <;> simp [p.apply_ne_top])]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : g a = b
  · simp [h]
  · rw [if_neg (Ne.symm h), if_neg h]; simp

theorem mass_uniform {A : Type} [Fintype A] [Nonempty A] (a : A) :
    mass (uniformLaw A) a = 1 / (Fintype.card A : ℝ) := by
  unfold mass uniformLaw
  rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

theorem gibbs_core {A : Type} [Fintype A] (p r : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hp1 : ∑ a, p a = 1) (hr : ∀ a, 0 ≤ r a) (hpos : ∀ a, p a ≠ 0 → 0 < r a) :
    ∑ a, p a * (Real.log (r a) - Real.log (p a)) ≤ ∑ a, r a - 1 := by
  have key : ∀ a, p a * (Real.log (r a) - Real.log (p a)) ≤ r a - p a := by
    intro a
    rcases (hp a).eq_or_lt with h0 | h0
    · rw [← h0]; simp [hr a]
    · have hra := hpos a h0.ne'
      have := Real.log_le_sub_one_of_pos (div_pos hra h0)
      rw [Real.log_div hra.ne' h0.ne'] at this
      calc p a * (Real.log (r a) - Real.log (p a)) ≤ p a * (r a / p a - 1) :=
            mul_le_mul_of_nonneg_left this h0.le
        _ = r a - p a := by field_simp
  calc ∑ a, p a * (Real.log (r a) - Real.log (p a)) ≤ ∑ a, (r a - p a) :=
        Finset.sum_le_sum fun a _ => key a
    _ = ∑ a, r a - 1 := by rw [Finset.sum_sub_distrib, hp1]

theorem entropy_le_log_card {A : Type} [Fintype A] (p : PMF A) (S : Finset A)
    (hS : ∀ a, mass p a ≠ 0 → a ∈ S) :
    finiteEntropy p ≤ logTwo (S.card : ℝ) := by
  have hne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sum_mass p
    have h0 : ∀ a, mass p a = 0 := fun a => by
      by_contra ha; have := hS a ha; simp [h] at this
    simp [h0] at this
  have hc : (0 : ℝ) < S.card := by exact_mod_cast hne.card_pos
  have g := gibbs_core (mass p) (fun a => if a ∈ S then 1 / (S.card : ℝ) else 0)
    (mass_nonneg p) (sum_mass p) (fun a => by split_ifs <;> positivity)
    (fun a ha => by rw [if_pos (hS a ha)]; positivity)
  have hsum : ∑ a, (if a ∈ S then 1 / (S.card : ℝ) else 0) = 1 := by
    rw [← Finset.sum_filter]; simp; field_simp
  rw [hsum, sub_self] at g
  have expand : ∀ a, mass p a * (Real.log (if a ∈ S then 1 / (S.card : ℝ) else 0) -
      Real.log (mass p a)) = - mass p a * Real.log (S.card : ℝ) - mass p a * Real.log (mass p a) := by
    intro a
    by_cases ha : mass p a = 0
    · simp [ha]
    · rw [if_pos (hS a ha), one_div, Real.log_inv]; ring
  simp only [expand] at g
  have g2 : -∑ a, mass p a * Real.log (mass p a) ≤ Real.log (S.card : ℝ) := by
    have e1 : ∑ a, (-mass p a * Real.log (S.card : ℝ) - mass p a * Real.log (mass p a)) =
        -Real.log (S.card : ℝ) - ∑ a, mass p a * Real.log (mass p a) := by
      rw [Finset.sum_sub_distrib]
      have : ∑ a, -mass p a * Real.log (S.card : ℝ) = -Real.log (S.card : ℝ) := by
        rw [← Finset.sum_mul, Finset.sum_neg_distrib, sum_mass p]; ring
      rw [this]
    rw [e1] at g; linarith
  unfold finiteEntropy FuchsVdGraaf.entropy logTwo
  simp only [Real.logb]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have : -∑ x, mass p x * (Real.log (mass p x) / Real.log 2) =
      (-∑ x, mass p x * Real.log (mass p x)) / Real.log 2 := by
    rw [neg_div, Finset.sum_div]; congr 1; refine Finset.sum_congr rfl fun x _ => ?_; ring
  rw [this]
  exact div_le_div_of_nonneg_right g2 hl2.le

theorem mean_eq {A : Type} [Fintype A] (p : PMF A) (f : A → ℝ) :
    mean p f = ∑ a, mass p a * f a := rfl

theorem ivm_eq {F : Type} [Field F] [Fintype F] {m : ℕ} (p : PMF (Vec F m)) (y : Vec F m) (a : F) :
    innerValueMass p y a = ∑ x, if innerProduct x y = a then mass p x else 0 := by
  unfold innerValueMass; rw [mass_map]

theorem err_eq {F : Type} [Field F] [Fintype F] {m : ℕ} (p q : PMF (Vec F m)) (w : Vec F m → F) :
    mean p (fun x => mean q (fun y => if innerProduct x y = w y then 0 else 1)) =
      ∑ y, mass q y * (1 - innerValueMass p y (w y)) := by
  simp only [mean_eq, ivm_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_sub, mul_one]
  rw [show mass q y - mass q y * ∑ x, (if innerProduct x y = w y then mass p x else 0) =
      ∑ x, (mass q y * mass p x - mass q y * (if innerProduct x y = w y then mass p x else 0)) from by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_mass, mul_one]]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

theorem err_eq' {F : Type} [Field F] [Fintype F] {m : ℕ} (p q : PMF (Vec F m)) (w : Vec F m → F) :
    predictionError p q innerProduct w =
      ∑ y, mass q y * (1 - innerValueMass p y (w y)) := by
  rw [← err_eq]; unfold predictionError
  congr 1; funext x; congr 1; funext y
  by_cases h : innerProduct x y = w y
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem ivm_le_max {F : Type} [Field F] [Fintype F] {m : ℕ} (p : PMF (Vec F m)) (y : Vec F m) (a : F) :
    innerValueMass p y a ≤ (Finset.univ.image (innerValueMass p y)).max' (by simp) :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))

theorem card_gt_one (F : Type) [Field F] [Fintype F] : (1 : ℝ) < (Fintype.card F : ℝ) := by
  exact_mod_cast Fintype.one_lt_card

theorem adv_ge {F : Type} [Field F] [Fintype F] {m : ℕ} (p q : PMF (Vec F m)) (z : Vec F m → F) :
    1 - (Fintype.card F : ℝ) / ((Fintype.card F : ℝ) - 1) * predictionError p q innerProduct z ≤
      mean q (predictionAdvantage p) := by
  rw [err_eq', mean_eq]
  have hq := card_gt_one F
  set c : ℝ := (Fintype.card F : ℝ)
  have hc : 0 < c - 1 := by linarith
  have e1 : 1 - c / (c - 1) * ∑ y, mass q y * (1 - innerValueMass p y (z y)) =
      ∑ y, mass q y * ((c * innerValueMass p y (z y) - 1) / (c - 1)) := by
    have e2 : ∀ y, mass q y * ((c * innerValueMass p y (z y) - 1) / (c - 1)) =
        mass q y - c / (c - 1) * (mass q y * (1 - innerValueMass p y (z y))) := by
      intro y; field_simp; ring
    rw [Finset.sum_congr rfl fun y _ => e2 y, Finset.sum_sub_distrib, sum_mass, Finset.mul_sum]
  rw [e1]
  refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (mass_nonneg q y)
  unfold predictionAdvantage
  apply div_le_div_of_nonneg_right _ hc.le
  have := ivm_le_max p y (z y)
  nlinarith


theorem logTwo_pow_card (F : Type) [Fintype F] (k : ℕ) :
    logTwo ((Fintype.card F : ℝ) ^ k) = k * logTwo (Fintype.card F) := by
  unfold logTwo; rw [Real.logb_pow]

theorem card_vec (F : Type) [Fintype F] (m : ℕ) :
    (Fintype.card (Vec F m) : ℝ) = (Fintype.card F : ℝ) ^ m := by
  simp [Vec, Fintype.card_fun]

theorem card_submodule_eq {F : Type} [Field F] [Fintype F] {m : ℕ} (K : Submodule F (Vec F m)) :
    ((Finset.univ.filter fun y : Vec F m => y ∈ K).card : ℝ) =
      (Fintype.card F : ℝ) ^ Module.finrank F K := by
  have h1 : (Finset.univ.filter fun y : Vec F m => y ∈ K).card = Fintype.card K := by
    rw [Fintype.card_subtype]
  have h2 := Module.card_eq_pow_finrank (K := F) (V := K)
  rw [h1, h2]; push_cast; rfl

theorem exact_core {F : Type} [Field F] [Fintype F]
    (m : ℕ) (p q : PMF (Vec F m)) (z : Vec F m → F)
    (hz : ∀ x y, mass p x ≠ 0 → mass q y ≠ 0 → z y = innerProduct x y) :
    (m : ℝ) * logTwo (Fintype.card F) ≤ uniformDivergence p + uniformDivergence q := by
  obtain ⟨x0, hx0⟩ : ∃ x0, mass p x0 ≠ 0 := by
    by_contra h; push Not at h
    have := sum_mass p; simp [h] at this
  let W : Submodule F (Vec F m) := Submodule.span F {v | ∃ x, mass p x ≠ 0 ∧ v = x - x0}
  let ℓ : Vec F m → Vec F m →ₗ[F] F := fun y =>
    { toFun := fun x => innerProduct x y
      map_add' := fun a b => by simp [innerProduct, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => by simp [innerProduct, Finset.mul_sum, mul_assoc] }
  have hW : ∀ y, mass q y ≠ 0 → W ≤ LinearMap.ker (ℓ y) := by
    intro y hy
    rw [Submodule.span_le]
    rintro v ⟨x, hx, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub]
    show innerProduct x y - innerProduct x0 y = 0
    rw [← hz x y hx hy, ← hz x0 y hx0 hy, sub_self]
  set r := Module.finrank F W
  let b := Module.finBasis F W
  let M : Matrix (Fin r) (Fin m) F := fun i => (b i : Vec F m)
  have hli : LinearIndependent F M.row := by
    have := b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
    exact this
  have hrank : M.rank = r := by rw [hli.rank_matrix, Fintype.card_fin]
  let K := LinearMap.ker M.mulVecLin
  have hK : Module.finrank F K = m - r := by
    show Module.finrank F (LinearMap.ker M.mulVecLin) = m - r
    have := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have h3 : Module.finrank F (Fin m → F) = m := by simp
    have h2 : Module.finrank F (LinearMap.range M.mulVecLin) = r := hrank
    omega
  have hrm : r ≤ m := by
    have := Submodule.finrank_le W
    simpa [r, Module.finrank_fintype_fun_eq_card] using this
  have hqK : ∀ y, mass q y ≠ 0 → y ∈ K := by
    intro y hy
    simp only [K, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext i
    have hb : (b i : Vec F m) ∈ LinearMap.ker (ℓ y) := hW y hy (b i).2
    rw [LinearMap.mem_ker] at hb
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have : ℓ y (b i) = ∑ j, (b i : Vec F m) j * y j := rfl
    rw [← hb, this]
  have hHq : finiteEntropy q ≤ logTwo ((Fintype.card F : ℝ) ^ (m - r)) := by
    have := entropy_le_log_card q (Finset.univ.filter fun y => y ∈ K)
      (fun y hy => by simpa using hqK y hy)
    rwa [card_submodule_eq K, hK] at this
  have hHp : finiteEntropy p ≤ logTwo ((Fintype.card F : ℝ) ^ r) := by
    have := entropy_le_log_card p ((Finset.univ.filter fun v => v ∈ W).image (fun v => v + x0))
      (fun x hx => by
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨x - x0, Submodule.subset_span ⟨x, hx, rfl⟩, by abel⟩)
    rwa [Finset.card_image_of_injective _ (add_left_injective x0), card_submodule_eq W] at this
  unfold uniformDivergence
  rw [card_vec, logTwo_pow_card] at *
  rw [Nat.cast_sub hrm] at hHq
  nlinarith

end CZ_PRED

open CaiZhuInfo.Matrix in
theorem solution {F : Type} [Field F] [Fintype F]
    (m : ℕ) (hm : 0 < m) (p q : PMF (Vec F m)) (z : Vec F m → F)
    (hz : predictionError p q innerProduct z = 0) :
    (m : ℝ) * logTwo (Fintype.card F) ≤
      uniformDivergence p + uniformDivergence q := by
  apply CZ_PRED.exact_core m p q z
  intro x y hx hy
  unfold predictionError at hz
  rw [CZ_PRED.mean_eq] at hz
  have hnn : ∀ x, 0 ≤ mean q (fun y => if z y = innerProduct x y then (0:ℝ) else 1) := by
    intro x
    rw [CZ_PRED.mean_eq]
    refine Finset.sum_nonneg fun y _ => mul_nonneg (CZ_PRED.mass_nonneg q y) ?_
    split_ifs <;> norm_num
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => mul_nonneg (CZ_PRED.mass_nonneg p x)
    (hnn x))).1 hz x (Finset.mem_univ x)
  rcases mul_eq_zero.1 h1 with h | h
  · exact absurd h hx
  rw [CZ_PRED.mean_eq] at h
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => mul_nonneg (CZ_PRED.mass_nonneg q y)
      (by split_ifs <;> norm_num))).1 h y (Finset.mem_univ y)
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd h3 hy
  by_contra hne
  rw [if_neg hne] at h3
  exact one_ne_zero h3
