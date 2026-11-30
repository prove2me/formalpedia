-- Prove2me | solution 1 for PriceCapacities.UpperBound.Support.clip_cover
-- status  : ACCEPTED   (prove)
-- author  : @sudarshan.shy
-- created : 2026-11-27T23:33:10.807871+00:00
-- url     : https://prove2.me/submissions/db5844f7-67d7-4941-ad13-5f31367f30cf

import Definitions.hex_8e.hex_92.Def_PriceCapacities_UpperBound_SamplingVectors
import Theorems.hex_fb.hex_04.Thm_PriceCapacities_UpperBound_Support_lemma_4_2
set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace CapCoreset
export PriceCapacities.UpperBound.Support (lemma_4_2)
end CapCoreset
namespace CapCoreset.RefClustering

theorem selected_spec {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k]
    {P : WSet X} {αref : ℝ} (A : RefClustering k z P αref) (j : Fin A.κ) :
    (∀ s, 0 ≤ A.t j s) ∧ (∀ s, IsBalancedPair (A.part j) (A.rz j)
        (wsum (A.part j) (A.rz j) / mass (A.part j)) (A.B j s)) ∧
      ∑ s, A.t j s = mass (A.part j) ∧
      ∑ s, (A.t j s / mass (A.part j)) • A.B j s = (mass (A.part j))⁻¹ • A.part j := by
  change IsDecomposition (A.part j) (A.rz j) (A.selected j)
  apply Classical.epsilon_spec
  obtain ⟨l, t, B, h⟩ := lemma_4_2 (A.part j) (A.nonneg j) (A.mass_pos j) (A.rz j)
  exact ⟨⟨l, t, B⟩, h⟩

end CapCoreset.RefClustering
section
namespace CapCoreset

open Finset

variable {X : Type*} {ι : Type*} [Fintype ι]

section wsum

lemma wsum_eq_sum_of_subset (W : WSet X) (f : X → ℝ) {s : Finset X}
    (hs : W.support ⊆ s) : wsum W f = ∑ x ∈ s, W x * f x := by
  unfold wsum
  apply Finset.sum_subset hs
  intro x _ hx
  simp [Finsupp.notMem_support_iff.mp hx]

@[simp] lemma wsum_zero (f : X → ℝ) : wsum (0 : WSet X) f = 0 := by simp [wsum]

lemma wsum_add (W₁ W₂ : WSet X) (f : X → ℝ) :
    wsum (W₁ + W₂) f = wsum W₁ f + wsum W₂ f := by
  classical
  have h1 := wsum_eq_sum_of_subset (W₁ + W₂) f
    (s := W₁.support ∪ W₂.support) Finsupp.support_add
  have h2 := wsum_eq_sum_of_subset W₁ f (s := W₁.support ∪ W₂.support)
    Finset.subset_union_left
  have h3 := wsum_eq_sum_of_subset W₂ f (s := W₁.support ∪ W₂.support)
    Finset.subset_union_right
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [add_mul]

lemma wsum_smul (a : ℝ) (W : WSet X) (f : X → ℝ) :
    wsum (a • W) f = a * wsum W f := by
  classical
  rw [wsum_eq_sum_of_subset (a • W) f (s := W.support) Finsupp.support_smul, wsum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [mul_assoc]

lemma wsum_finset_sum {α : Type*} (s : Finset α) (W : α → WSet X) (f : X → ℝ) :
    wsum (∑ a ∈ s, W a) f = ∑ a ∈ s, wsum (W a) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, wsum_add, ih]

lemma mass_smul (a : ℝ) (W : WSet X) : mass (a • W) = a * mass W := wsum_smul _ _ _

end wsum

lemma wsum_fadd (W : WSet X) (f g : X → ℝ) :
    wsum W (fun x => f x + g x) = wsum W f + wsum W g := by
  simp [wsum, mul_add, Finset.sum_add_distrib]

lemma wsum_fsub (W : WSet X) (f g : X → ℝ) :
    wsum W (fun x => f x - g x) = wsum W f - wsum W g := by
  simp [wsum, mul_sub, Finset.sum_sub_distrib]

lemma wsum_fsmul (W : WSet X) (c : ℝ) (f : X → ℝ) :
    wsum W (fun x => c * f x) = c * wsum W f := by
  simp [wsum, Finset.mul_sum, mul_left_comm]

lemma wsum_const (W : WSet X) (c : ℝ) : wsum W (fun _ => c) = c * mass W := by
  simp [wsum, mass, Finset.mul_sum, mul_comm]

lemma wsum_mono {W : WSet X} (hW : IsNonneg W) {f g : X → ℝ}
    (hfg : ∀ x ∈ W.support, f x ≤ g x) : wsum W f ≤ wsum W g :=
  Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hfg x hx) (hW x)

lemma wsum_nonneg {W : WSet X} (hW : IsNonneg W) {f : X → ℝ}
    (hf : ∀ x ∈ W.support, 0 ≤ f x) : 0 ≤ wsum W f :=
  Finset.sum_nonneg fun x hx => mul_nonneg (hW x) (hf x hx)

lemma mass_eq_sum (W : WSet X) : mass W = ∑ x ∈ W.support, W x := by
  simp [mass, wsum]

lemma mass_nonneg {W : WSet X} (hW : IsNonneg W) : 0 ≤ mass W :=
  wsum_nonneg hW fun _ _ => zero_le_one

variable [Nonempty ι]

lemma mem_tight {D : X → ι → ℝ} {β : ι → ℝ} {x : X} {i : ι} :
    i ∈ tight D β x ↔ D x i + β i = dualF D β x := by
  classical simp [tight]

lemma dualF_le (D : X → ι → ℝ) (β : ι → ℝ) (x : X) (i : ι) :
    dualF D β x ≤ D x i + β i :=
  Finset.inf'_le _ (Finset.mem_univ i)

lemma exists_assignL (D : X → ι → ℝ) (β : ι → ℝ) (x : X) :
    ∃ i ∈ tight D β x, assignL D β x = D x i := by
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_inf' (tight_nonempty D β x) fun i => D x i
  exact ⟨i, hi, h⟩

lemma assignL_nonneg {D : X → ι → ℝ} (hD : ∀ x i, 0 ≤ D x i) (β : ι → ℝ) (x : X) :
    0 ≤ assignL D β x := by
  obtain ⟨i, -, h⟩ := exists_assignL D β x
  rw [h]; exact hD x i

end CapCoreset
end

section
namespace CapCoreset

open Finset

lemma young_nat {s D μ : ℝ} (hs : 0 ≤ s) (hD : 0 ≤ D) (hμ : 0 < μ) (n : ℕ) :
    s * D ^ n ≤ μ ^ n * s ^ (n + 1) + μ⁻¹ * D ^ (n + 1) := by
  have h1 : 0 ≤ μ ^ n * s ^ (n + 1) := by positivity
  have h2 : 0 ≤ μ⁻¹ * D ^ (n + 1) := by positivity
  rcases le_total (μ * s) D with h | h
  · have : s ≤ μ⁻¹ * D := by rw [inv_mul_eq_div, le_div_iff₀ hμ]; linarith
    calc s * D ^ n ≤ μ⁻¹ * D * D ^ n := by gcongr
      _ = μ⁻¹ * D ^ (n + 1) := by ring
      _ ≤ _ := by linarith
  · calc s * D ^ n ≤ s * (μ * s) ^ n := by gcongr
      _ = μ ^ n * s ^ (n + 1) := by ring
      _ ≤ _ := by linarith

lemma add_pow_le_two_pow {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (n : ℕ) :
    (u + v) ^ n ≤ 2 ^ n * (u ^ n + v ^ n) := by
  rcases le_total u v with h | h
  · calc (u + v) ^ n ≤ (2 * v) ^ n := by gcongr; linarith
      _ = 2 ^ n * v ^ n := by rw [mul_pow]
      _ ≤ _ := by gcongr; linarith [pow_nonneg hu n]
  · calc (u + v) ^ n ≤ (2 * u) ^ n := by gcongr; linarith
      _ = 2 ^ n * u ^ n := by rw [mul_pow]
      _ ≤ _ := by gcongr; linarith [pow_nonneg hv n]

lemma abs_sub_le_of_between {L u A : ℝ} (h1 : min u A ≤ L) (h2 : L ≤ max u A) :
    |L - A| ≤ |u - A| := by
  rcases le_total u A with h | h
  · rw [min_eq_left h] at h1; rw [max_eq_right h] at h2
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · rw [min_eq_right h] at h1; rw [max_eq_left h] at h2
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

lemma pair_centre_bound (m : ℕ) {rx ry D dx dy Lx Ly μ : ℝ} (hrx : 0 ≤ rx) (hry : 0 ≤ ry)
    (hD : 0 ≤ D) (hdx : 0 ≤ dx) (hdy : 0 ≤ dy) (hμ : 0 < μ)
    (hx : |dx - D| ≤ rx) (hy : |dy - D| ≤ ry)
    (hLx1 : min (dx ^ (m + 2)) (D ^ (m + 2)) ≤ Lx) (hLx2 : Lx ≤ max (dx ^ (m + 2)) (D ^ (m + 2)))
    (hLy1 : min (dy ^ (m + 2)) (D ^ (m + 2)) ≤ Ly) (hLy2 : Ly ≤ max (dy ^ (m + 2)) (D ^ (m + 2))) :
    |Lx - Ly| ≤ ((m : ℝ) + 2) * 4 ^ (m + 2) *
      ((1 + μ ^ (m + 1)) * (rx + ry) ^ (m + 2) + μ⁻¹ * Ly) := by
  set z : ℝ := (m : ℝ) + 2 with hz
  have hz0 : 0 ≤ z := by positivity

  have side : ∀ {d L r : ℝ}, 0 ≤ d → 0 ≤ r → |d - D| ≤ r →
      min (d ^ (m + 2)) (D ^ (m + 2)) ≤ L → L ≤ max (d ^ (m + 2)) (D ^ (m + 2)) →
      |L - D ^ (m + 2)| ≤ z * r * (D + r) ^ (m + 1) := by
    intro d L r hd hr hdr h1 h2
    refine (abs_sub_le_of_between h1 h2).trans ?_
    have key := abs_pow_sub_pow_le d D (m + 2)
    rw [abs_of_nonneg hd, abs_of_nonneg hD] at key
    have hmax : max d D ≤ D + r := max_le (by linarith [(abs_le.mp hdr).2]) (by linarith)
    calc |d ^ (m + 2) - D ^ (m + 2)| ≤ |d - D| * ((m + 2 : ℕ) : ℝ) * max d D ^ (m + 2 - 1) :=
          key
      _ ≤ r * z * (D + r) ^ (m + 1) := by
          have : ((m + 2 : ℕ) : ℝ) = z := by push_cast; ring
          rw [this, show m + 2 - 1 = m + 1 by omega]
          gcongr
      _ = z * r * (D + r) ^ (m + 1) := by ring
  have ex := side hdx hrx hx hLx1 hLx2
  have ey := side hdy hry hy hLy1 hLy2
  set s := rx + ry with hs
  have hs0 : 0 ≤ s := by positivity
  have hsum : |Lx - Ly| ≤ z * s * (D + s) ^ (m + 1) := by
    have h1 : (D + rx) ^ (m + 1) ≤ (D + s) ^ (m + 1) := by gcongr; linarith
    have h2 : (D + ry) ^ (m + 1) ≤ (D + s) ^ (m + 1) := by gcongr; linarith
    calc |Lx - Ly| ≤ |Lx - D ^ (m + 2)| + |Ly - D ^ (m + 2)| := by
          rw [abs_sub_comm Ly]; exact abs_sub_le _ _ _
      _ ≤ z * rx * (D + rx) ^ (m + 1) + z * ry * (D + ry) ^ (m + 1) := add_le_add ex ey
      _ ≤ z * rx * (D + s) ^ (m + 1) + z * ry * (D + s) ^ (m + 1) := by gcongr
      _ = z * s * (D + s) ^ (m + 1) := by ring
  have hK : z * s * (D + s) ^ (m + 1) ≤
      z * 4 ^ (m + 2) * ((1 + μ ^ (m + 1)) * s ^ (m + 2) + μ⁻¹ * Ly) := by
    have hLy0 : 0 ≤ Ly := le_trans (le_min (by positivity) (by positivity)) hLy1
    have hμn : 0 ≤ μ ^ (m + 1) := by positivity
    rcases le_total D (2 * s) with hDs | hDs
    ·
      calc z * s * (D + s) ^ (m + 1) ≤ z * s * (4 * s) ^ (m + 1) := by gcongr; linarith
        _ = z * 4 ^ (m + 1) * s ^ (m + 2) := by ring
        _ ≤ z * 4 ^ (m + 2) * (1 * s ^ (m + 2)) := by
            rw [one_mul]; gcongr; norm_num; omega
        _ ≤ _ := by
            have h3 : 1 * s ^ (m + 2) ≤ (1 + μ ^ (m + 1)) * s ^ (m + 2) + μ⁻¹ * Ly := by
              have := mul_nonneg hμn (pow_nonneg hs0 (m + 2))
              have : 0 ≤ μ⁻¹ * Ly := by positivity
              nlinarith
            exact mul_le_mul_of_nonneg_left h3 (by positivity)
    ·
      have hry2 : ry ≤ D / 2 := by linarith
      have hDy : D / 2 ≤ dy := by linarith [(abs_le.mp hy).1]
      have hLyD : (D / 2) ^ (m + 2) ≤ Ly := by
        refine le_trans (le_min ?_ ?_) hLy1
        · exact pow_le_pow_left₀ (by positivity) hDy _
        · exact pow_le_pow_left₀ (by positivity) (by linarith) _
      have hDz : D ^ (m + 2) ≤ 2 ^ (m + 2) * Ly := by
        have : D ^ (m + 2) = 2 ^ (m + 2) * (D / 2) ^ (m + 2) := by
          rw [← mul_pow]; ring
        rw [this]; gcongr
      have hY := young_nat hs0 hD hμ (m + 1)
      calc z * s * (D + s) ^ (m + 1) ≤ z * s * (2 * D) ^ (m + 1) := by gcongr; linarith
        _ = z * 2 ^ (m + 1) * (s * D ^ (m + 1)) := by ring
        _ ≤ z * 2 ^ (m + 1) * (μ ^ (m + 1) * s ^ (m + 2) + μ⁻¹ * (2 ^ (m + 2) * Ly)) := by
            gcongr
            refine hY.trans ?_
            gcongr
        _ = z * (2 ^ (m + 1) * μ ^ (m + 1) * s ^ (m + 2) + 2 ^ (2 * m + 3) * (μ⁻¹ * Ly)) := by
            ring
        _ ≤ z * (4 ^ (m + 2) * μ ^ (m + 1) * s ^ (m + 2) + 4 ^ (m + 2) * (μ⁻¹ * Ly)) := by
            have e1 : (2 : ℝ) ^ (m + 1) ≤ 4 ^ (m + 2) := by
              calc (2 : ℝ) ^ (m + 1) ≤ 4 ^ (m + 1) := by gcongr; norm_num
                _ ≤ 4 ^ (m + 2) := by gcongr <;> norm_num
            have e2 : (2 : ℝ) ^ (2 * m + 3) ≤ 4 ^ (m + 2) := by
              calc (2 : ℝ) ^ (2 * m + 3) ≤ 2 ^ (2 * m + 4) := by gcongr <;> norm_num
                _ = 4 ^ (m + 2) := by rw [show 2 * m + 4 = 2 * (m + 2) by ring, pow_mul]; norm_num
            gcongr
        _ ≤ _ := by
            have : 0 ≤ s ^ (m + 2) := by positivity
            have : 0 ≤ (4 : ℝ) ^ (m + 2) := by positivity
            nlinarith [mul_nonneg hz0 (mul_nonneg this (pow_nonneg hs0 (m + 2)))]
  exact hsum.trans hK

lemma combine_96 (m : ℕ) {E c S lam K : ℝ} (hE : 0 ≤ E) (hc : 0 < c) (hS : 0 ≤ S)
    (hlam : 1 ≤ lam) (hK : 0 ≤ K) (h1 : E ≤ 2 * lam * c)
    (h2 : ∀ μ : ℝ, 0 < μ → E ≤ K * ((1 + μ ^ (m + 1)) * 2 ^ (m + 2) * c + μ⁻¹ * S)) :
    E ^ 2 ≤ ((K * (2 ^ (m + 3) + 1)) ^ 2 + 4) * lam ^ ((m : ℝ) / ((m : ℝ) + 1)) * c *
      (c + S) := by
  set t := (c + S) / c with ht
  have ht1 : 1 ≤ t := by rw [ht, le_div_iff₀ hc]; linarith
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  set u := t ^ (1 / ((m : ℝ) + 2)) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow ht1 (by positivity)
  have hut : u ^ (m + 2) = t := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    have : 1 / ((m : ℝ) + 2) * ((m + 2 : ℕ) : ℝ) = 1 := by push_cast; field_simp
    rw [this, Real.rpow_one]
  set w := lam ^ (1 / ((m : ℝ) + 1)) with hw
  have hw1 : 1 ≤ w := Real.one_le_rpow hlam (by positivity)
  have hwl : w ^ (m + 1) = lam := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    have : 1 / ((m : ℝ) + 1) * ((m + 1 : ℕ) : ℝ) = 1 := by push_cast; field_simp
    rw [this, Real.rpow_one]
  have hwp : w ^ m = lam ^ ((m : ℝ) / ((m : ℝ) + 1)) := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1; field_simp
  rw [← hwp]
  have hcS : c * (c + S) = c ^ 2 * u ^ (m + 2) := by
    rw [hut, ht]; field_simp
  rw [mul_assoc _ c, hcS]
  have hu0 : 0 < u := by linarith

  have hE2 : E ≤ K * (2 ^ (m + 3) + 1) * c * u ^ (m + 1) := by
    refine (h2 u hu0).trans ?_
    have hSu : u⁻¹ * S ≤ c * u ^ (m + 1) := by
      have : S ≤ c * u ^ (m + 2) := by
        rw [hut, ht, mul_div_cancel₀ _ hc.ne']; linarith
      rw [inv_mul_le_iff₀ hu0]
      calc S ≤ c * u ^ (m + 2) := this
        _ = u * (c * u ^ (m + 1)) := by ring
    have hpu : 1 ≤ u ^ (m + 1) := one_le_pow₀ hu1
    have : (1 + u ^ (m + 1)) * 2 ^ (m + 2) * c + u⁻¹ * S ≤
        (2 ^ (m + 3) + 1) * c * u ^ (m + 1) := by
      have e : (2 : ℝ) ^ (m + 3) = 2 * 2 ^ (m + 2) := by ring
      have h22 : (0 : ℝ) ≤ 2 ^ (m + 2) := by positivity
      rw [e]
      have := mul_nonneg (mul_nonneg h22 hc.le) (sub_nonneg.2 hpu)
      have : (1 + u ^ (m + 1)) * 2 ^ (m + 2) * c + u⁻¹ * S ≤
          (1 + u ^ (m + 1)) * 2 ^ (m + 2) * c + c * u ^ (m + 1) := by linarith
      nlinarith
    calc K * ((1 + u ^ (m + 1)) * 2 ^ (m + 2) * c + u⁻¹ * S)
        ≤ K * ((2 ^ (m + 3) + 1) * c * u ^ (m + 1)) := mul_le_mul_of_nonneg_left this hK
      _ = _ := by ring
  have hC0 : 0 ≤ (K * (2 ^ (m + 3) + 1)) ^ 2 := sq_nonneg _
  have hX : 0 ≤ c ^ 2 * u ^ (m + 2) * w ^ m := by positivity
  rcases le_total u w with huw | huw
  · have hum : u ^ m ≤ w ^ m := pow_le_pow_left₀ hu0.le huw m
    have : E ^ 2 ≤ (K * (2 ^ (m + 3) + 1)) ^ 2 * (c ^ 2 * u ^ (m + 2) * w ^ m) := by
      calc E ^ 2 ≤ (K * (2 ^ (m + 3) + 1) * c * u ^ (m + 1)) ^ 2 := by gcongr
        _ = (K * (2 ^ (m + 3) + 1)) ^ 2 * (c ^ 2 * u ^ (m + 2) * u ^ m) := by ring
        _ ≤ _ := by gcongr
    nlinarith
  · have hum : w ^ (m + 2) ≤ u ^ (m + 2) := pow_le_pow_left₀ (by linarith) huw _
    have : E ^ 2 ≤ 4 * (c ^ 2 * u ^ (m + 2) * w ^ m) := by
      calc E ^ 2 ≤ (2 * lam * c) ^ 2 := by gcongr
        _ = 4 * (c ^ 2 * w ^ (m + 2) * w ^ m) := by rw [← hwl]; ring
        _ ≤ _ := by gcongr
    nlinarith

section pairs

variable {X : Type*}

lemma double_sum_add (R R' : WSet X) (g h : X → ℝ) :
    ∑ x ∈ R.support, ∑ y ∈ R'.support, R x * R' y * (g x + h y) =
      wsum R g * mass R' + mass R * wsum R' h := by
  simp only [wsum, mass, mul_one, Finset.sum_mul_sum, mul_add, Finset.sum_add_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

lemma double_sum_sub (R R' : WSet X) (g h : X → ℝ) :
    ∑ x ∈ R.support, ∑ y ∈ R'.support, R x * R' y * (g x - h y) =
      wsum R g * mass R' - mass R * wsum R' h := by
  simp only [wsum, mass, mul_one, Finset.sum_mul_sum, mul_sub, Finset.sum_sub_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

lemma wsum_lin (W : WSet X) (p q : ℝ) (u v : X → ℝ) :
    wsum W (fun x => p * u x + q * v x) = p * wsum W u + q * wsum W v := by
  rw [wsum_fadd, wsum_fsmul, wsum_fsmul]

lemma mass_pos_of_wsum_pos {W : WSet X} (hW : IsNonneg W) {f : X → ℝ} (hf : 0 < wsum W f) :
    0 < mass W := by
  rcases (mass_nonneg hW).lt_or_eq with h | h
  · exact h
  · exfalso
    rw [mass_eq_sum, eq_comm, Finset.sum_eq_zero_iff_of_nonneg fun x _ => hW x] at h
    have : wsum W f = 0 := Finset.sum_eq_zero fun x hx => by rw [h x hx, zero_mul]
    linarith

variable [PseudoMetricSpace X] {ι : Type*} [Fintype ι] [Nonempty ι]

def Between96 (m : ℕ) (a : X) (C : ι → X) (L : X → ι → ℝ) (x : X) : Prop :=
  ∀ i, min (dist x (C i) ^ (m + 2)) (dist a (C i) ^ (m + 2)) ≤ L x i ∧
    L x i ≤ max (dist x (C i) ^ (m + 2)) (dist a (C i) ^ (m + 2))

lemma assignL_nonneg_of_between {m : ℕ} {a : X} {C : ι → X} {L : X → ι → ℝ} {x : X}
    (hx : Between96 m a C L x) (β : ι → ℝ) : 0 ≤ assignL L β x := by
  obtain ⟨i, -, h⟩ := exists_assignL L β x
  rw [h]; exact le_trans (le_min (by positivity) (by positivity)) (hx i).1

lemma dualF_pair_bound (m : ℕ) (a : X) (C : ι → X) (L : X → ι → ℝ) (β : ι → ℝ) {x y : X}
    (hx : Between96 m a C L x) (hy : Between96 m a C L y) {μ : ℝ} (hμ : 0 < μ) :
    |dualF L β x - dualF L β y| ≤ ((m : ℝ) + 2) * 4 ^ (m + 2) *
      ((1 + μ ^ (m + 1)) * (dist x a + dist y a) ^ (m + 2) +
        μ⁻¹ * (assignL L β x + assignL L β y)) := by
  set K : ℝ := ((m : ℝ) + 2) * 4 ^ (m + 2)
  have hK : 0 ≤ K := by positivity
  have key : ∀ {x y : X}, Between96 m a C L x → Between96 m a C L y →
      dualF L β y - dualF L β x ≤
        K * ((1 + μ ^ (m + 1)) * (dist x a + dist y a) ^ (m + 2) + μ⁻¹ * assignL L β x) := by
    intro x y hx hy
    obtain ⟨i, hi, hℓ⟩ := exists_assignL L β x
    have e1 := (mem_tight.mp hi)
    have e2 := dualF_le L β y i
    have pc := pair_centre_bound m (dist_nonneg (x := y) (y := a)) (dist_nonneg (x := x) (y := a))
      (dist_nonneg (x := a) (y := C i)) dist_nonneg dist_nonneg hμ
      (abs_dist_sub_le y a (C i)) (abs_dist_sub_le x a (C i)) (hy i).1 (hy i).2 (hx i).1 (hx i).2
    rw [← hℓ, add_comm (dist y a)] at pc
    have := (abs_le.mp pc).2
    linarith
  have ℓx := assignL_nonneg_of_between hx β
  have ℓy := assignL_nonneg_of_between hy β
  have hμi : 0 ≤ μ⁻¹ := inv_nonneg.2 hμ.le
  have k1 := key hx hy
  have k2 := key hy hx
  rw [add_comm (dist y a)] at k2
  rw [abs_le]; constructor
  · have : K * ((1 + μ ^ (m + 1)) * (dist x a + dist y a) ^ (m + 2) + μ⁻¹ * assignL L β x) ≤
        K * ((1 + μ ^ (m + 1)) * (dist x a + dist y a) ^ (m + 2) +
          μ⁻¹ * (assignL L β x + assignL L β y)) := by
      gcongr; linarith
    linarith
  · have : K * ((1 + μ ^ (m + 1)) * (dist x a + dist y a) ^ (m + 2) + μ⁻¹ * assignL L β y) ≤
        K * ((1 + μ ^ (m + 1)) * (dist x a + dist y a) ^ (m + 2) +
          μ⁻¹ * (assignL L β x + assignL L β y)) := by
      gcongr; linarith
    linarith

end pairs

theorem lemma_9_6 (z : ℕ) (hz : 2 ≤ z) :
    ∃ Cz : ℝ, 0 < Cz ∧ ∀ (X : Type) [PseudoMetricSpace X] (k : ℕ) [NeZero k] (a : X)
      (C : Fin k → X) (L : X → Fin k → ℝ) (lam : ℝ) (β : Fin k → ℝ) (R R' : WSet X)
      (c : ℝ), 1 ≤ lam → IsNonneg R → IsNonneg R' → mass R = mass R' →
      wsum R (fun x => dist x a ^ z) = c → wsum R' (fun x => dist x a ^ z) = c → 0 < c →
      (∀ x, (x ∈ R.support ∨ x ∈ R'.support) → ∀ i,
        min (dist x (C i) ^ z) (dist a (C i) ^ z) ≤ L x i ∧
        L x i ≤ max (dist x (C i) ^ z) (dist a (C i) ^ z) ∧
        |L x i - dist a (C i) ^ z| ≤ lam * dist x a ^ z) →
      (wsum R (dualF L β) - wsum R' (dualF L β)) ^ 2 ≤
        Cz * lam ^ (((z : ℝ) - 2) / ((z : ℝ) - 1)) * c *
          (c + wsum R (assignL L β) + wsum R' (assignL L β)) := by
  obtain ⟨m, rfl⟩ : ∃ m, z = m + 2 := ⟨z - 2, by omega⟩
  set K : ℝ := ((m : ℝ) + 2) * 4 ^ (m + 2) with hKdef
  have hK : 0 ≤ K := by positivity
  refine ⟨(2 * K * (2 ^ (m + 3) + 1)) ^ 2 + 4, by positivity, ?_⟩
  intro X _ k _ a C L lam β R R' c hlam hR hR' hmass hcR hcR' hc hL
  have hexp : (((m + 2 : ℕ) : ℝ) - 2) / (((m + 2 : ℕ) : ℝ) - 1) = (m : ℝ) / ((m : ℝ) + 1) := by
    push_cast; ring_nf
  rw [hexp, add_assoc]
  set F := dualF L β
  set ℓ := assignL L β
  set S := wsum R ℓ + wsum R' ℓ with hSdef
  have hbet : ∀ x, (x ∈ R.support ∨ x ∈ R'.support) → Between96 m a C L x :=
    fun x hx i => ⟨(hL x hx i).1, (hL x hx i).2.1⟩
  have hS : 0 ≤ S := add_nonneg
    (wsum_nonneg hR fun x hx => assignL_nonneg_of_between (hbet x (Or.inl hx)) β)
    (wsum_nonneg hR' fun x hx => assignL_nonneg_of_between (hbet x (Or.inr hx)) β)
  have ha : 0 < mass R := mass_pos_of_wsum_pos hR (hcR ▸ hc)
  set E := wsum R F - wsum R' F with hEdef
  rw [← sq_abs E]
  refine combine_96 m (abs_nonneg E) hc hS hlam (by positivity : 0 ≤ 2 * K) ?_ ?_
  ·
    set g : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i => dist a (C i) ^ (m + 2) + β i
    have hfg : ∀ x, (x ∈ R.support ∨ x ∈ R'.support) →
        |F x - g| ≤ lam * dist x a ^ (m + 2) := by
      intro x hx
      rw [abs_le]; constructor
      · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin k))
          fun i => L x i + β i
        have h1 : g ≤ dist a (C j) ^ (m + 2) + β j := Finset.inf'_le _ (Finset.mem_univ j)
        have h2 := (abs_le.mp (hL x hx j).2.2).1
        have h3 : F x = L x j + β j := hj
        linarith
      · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin k))
          fun i => dist a (C i) ^ (m + 2) + β i
        have h1 : F x ≤ L x j + β j := dualF_le L β x j
        have h2 := (abs_le.mp (hL x hx j).2.2).2
        have h3 : g = dist a (C j) ^ (m + 2) + β j := hj
        linarith
    have hsplit : E = wsum R (fun x => F x - g) - wsum R' (fun x => F x - g) := by
      rw [wsum_fsub, wsum_fsub, wsum_const, wsum_const, hmass]; ring
    have b1 : |wsum R (fun x => F x - g)| ≤ lam * c := by
      have u := wsum_mono hR (f := fun x => F x - g)
        (g := fun x => lam * dist x a ^ (m + 2)) fun x hx => (abs_le.mp (hfg x (Or.inl hx))).2
      have l := wsum_mono hR (f := fun x => (-lam) * dist x a ^ (m + 2))
        (g := fun x => F x - g) fun x hx => by
          have := (abs_le.mp (hfg x (Or.inl hx))).1; simp only [neg_mul]; linarith
      rw [wsum_fsmul, hcR] at u l
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have b2 : |wsum R' (fun x => F x - g)| ≤ lam * c := by
      have u := wsum_mono hR' (f := fun x => F x - g)
        (g := fun x => lam * dist x a ^ (m + 2)) fun x hx => (abs_le.mp (hfg x (Or.inr hx))).2
      have l := wsum_mono hR' (f := fun x => (-lam) * dist x a ^ (m + 2))
        (g := fun x => F x - g) fun x hx => by
          have := (abs_le.mp (hfg x (Or.inr hx))).1; simp only [neg_mul]; linarith
      rw [wsum_fsmul, hcR'] at u l
      exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [hsplit]
    calc _ ≤ |wsum R (fun x => F x - g)| + |wsum R' (fun x => F x - g)| := abs_sub _ _
      _ ≤ lam * c + lam * c := add_le_add b1 b2
      _ = 2 * lam * c := by ring
  ·
    intro μ hμ
    set A : ℝ := mass R
    have hμi : 0 ≤ μ⁻¹ := inv_nonneg.2 hμ.le
    set G : X → ℝ := fun x => (K * (1 + μ ^ (m + 1)) * 2 ^ (m + 2)) * dist x a ^ (m + 2) +
      (K * μ⁻¹) * ℓ x
    have hident : A * E = ∑ x ∈ R.support, ∑ y ∈ R'.support, R x * R' y * (F x - F y) := by
      rw [double_sum_sub, hEdef, ← hmass]; ring
    have hpt : ∀ x ∈ R.support, ∀ y ∈ R'.support, R x * R' y * |F x - F y| ≤
        R x * R' y * (G x + G y) := by
      intro x hx y hy
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hR x) (hR' y))
      refine (dualF_pair_bound m a C L β (hbet x (Or.inl hx)) (hbet y (Or.inr hy)) hμ).trans ?_
      have hp := add_pow_le_two_pow (dist_nonneg (x := x) (y := a)) (dist_nonneg (x := y) (y := a))
        (m + 2)
      have h0 : 0 ≤ K * (1 + μ ^ (m + 1)) := by positivity
      simp only [G]
      calc K * ((1 + μ ^ (m + 1)) * (dist x a + dist y a) ^ (m + 2) + μ⁻¹ * (ℓ x + ℓ y))
          = K * (1 + μ ^ (m + 1)) * (dist x a + dist y a) ^ (m + 2) + K * μ⁻¹ * (ℓ x + ℓ y) := by
            ring
        _ ≤ K * (1 + μ ^ (m + 1)) * (2 ^ (m + 2) * (dist x a ^ (m + 2) + dist y a ^ (m + 2))) +
              K * μ⁻¹ * (ℓ x + ℓ y) := by gcongr
        _ = _ := by ring
    have hAE : A * |E| ≤ A * (wsum R G + wsum R' G) := by
      rw [← abs_of_pos ha, ← abs_mul, hident, abs_of_pos ha]
      calc |∑ x ∈ R.support, ∑ y ∈ R'.support, R x * R' y * (F x - F y)|
          ≤ ∑ x ∈ R.support, ∑ y ∈ R'.support, |R x * R' y * (F x - F y)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _)
        _ = ∑ x ∈ R.support, ∑ y ∈ R'.support, R x * R' y * |F x - F y| := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [abs_mul, abs_of_nonneg (mul_nonneg (hR x) (hR' y))]
        _ ≤ ∑ x ∈ R.support, ∑ y ∈ R'.support, R x * R' y * (G x + G y) :=
            Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hpt x hx y hy
        _ = wsum R G * mass R' + mass R * wsum R' G := double_sum_add _ _ _ _
        _ = A * (wsum R G + wsum R' G) := by rw [← hmass]; ring
    have hE' : |E| ≤ wsum R G + wsum R' G := le_of_mul_le_mul_left hAE ha
    have hGR : wsum R G = K * (1 + μ ^ (m + 1)) * 2 ^ (m + 2) * c + K * μ⁻¹ * wsum R ℓ := by
      simp only [G]; rw [wsum_lin, hcR]
    have hGR' : wsum R' G = K * (1 + μ ^ (m + 1)) * 2 ^ (m + 2) * c + K * μ⁻¹ * wsum R' ℓ := by
      simp only [G]; rw [wsum_lin, hcR']
    rw [hGR, hGR'] at hE'
    have : K * μ⁻¹ * S ≤ 2 * K * (μ⁻¹ * S) := by nlinarith [mul_nonneg hK (mul_nonneg hμi hS)]
    calc |E| ≤ _ := hE'
      _ = 2 * K * ((1 + μ ^ (m + 1)) * 2 ^ (m + 2) * c) + K * μ⁻¹ * S := by rw [hSdef]; ring
      _ ≤ 2 * K * ((1 + μ ^ (m + 1)) * 2 ^ (m + 2) * c) + 2 * K * (μ⁻¹ * S) := by linarith
      _ = _ := by ring

end CapCoreset
end

section
namespace CapCoreset

open Finset RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable abbrev genSub (V₀ : Submodule ℝ E) (T : Finset E) : Submodule ℝ E :=
  V₀ ⊔ Submodule.span ℝ (T : Set E)

instance genSub_fd (V₀ : Submodule ℝ E) [FiniteDimensional ℝ V₀] (T : Finset E) :
    FiniteDimensional ℝ (genSub V₀ T) := by
  unfold genSub; infer_instance

instance genSub_hop (V₀ : Submodule ℝ E) [FiniteDimensional ℝ V₀] (T : Finset E) :
    (genSub V₀ T).HasOrthogonalProjection := inferInstance

end CapCoreset
end

section
namespace CapCoreset

open Finset

noncomputable def clip (a t : ℝ) : ℝ := max (-a) (min a t)

section packing

open MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

end packing

namespace PD83

variable {X : Type*} [PseudoMetricSpace X] (S : Finset X) (γ : ℝ) (H : ℕ)

lemma sum_choose_le (N q : ℕ) : ∑ k ∈ Iic q, N.choose k ≤ (2 * (N + 1)) ^ q := by
  calc ∑ k ∈ Iic q, N.choose k ≤ ∑ _k ∈ Iic q, (N + 1) ^ q :=
        Finset.sum_le_sum fun k hk => by
          have hk' : k ≤ q := Finset.mem_Iic.mp hk
          calc N.choose k ≤ N ^ k := Nat.choose_le_pow N k
            _ ≤ (N + 1) ^ k := Nat.pow_le_pow_left (by omega) k
            _ ≤ (N + 1) ^ q := Nat.pow_le_pow_right (by omega) hk'
    _ = (q + 1) * (N + 1) ^ q := by rw [Finset.sum_const, Nat.card_Iic, smul_eq_mul]
    _ ≤ 2 ^ q * (N + 1) ^ q := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self)
    _ = (2 * (N + 1)) ^ q := (mul_pow _ _ _).symm

end PD83

section proj
variable {d : ℕ}

end proj

open Classical in

lemma affine_patterns_card {ιp : Type*} [Fintype ιp] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ι → (ιp → ℝ) →ᵃ[ℝ] ℝ) :
    ((univ : Finset (ι → Bool)).filter
      (fun β : ι → Bool => ∃ θ, ∀ i, β i = decide (0 ≤ F i θ))).card ≤
      (2 * (Fintype.card ι + 1)) ^ (Fintype.card ιp + 1) := by
  classical
  set 𝒜 : Finset (Finset ι) :=
    (univ : Finset (Finset ι)).filter fun A => ∃ θ, A = univ.filter (fun i => 0 ≤ F i θ) with h𝒜
  have hinj : ((univ : Finset (ι → Bool)).filter
      (fun β : ι → Bool => ∃ θ, ∀ i, β i = decide (0 ≤ F i θ))).card ≤ 𝒜.card := by
    refine Finset.card_le_card_of_injOn (fun β => univ.filter (fun i => β i = true)) ?_ ?_
    · intro β hβ
      obtain ⟨θ, hθ⟩ := (Finset.mem_filter.mp hβ).2
      refine Finset.mem_filter.mpr ⟨mem_univ _, θ, ?_⟩
      ext i; simp [hθ i]
    · intro β _ β' _ h
      funext i
      have := congrArg (fun A : Finset ι => i ∈ A) h
      simp only [mem_filter, mem_univ, true_and, eq_iff_iff] at this
      cases hb : β i <;> cases hb' : β' i <;> simp_all
  have hdim : Module.finrank ℝ (Module.Dual ℝ (ιp → ℝ) × ℝ) = Fintype.card ιp + 1 := by
    rw [Module.finrank_prod, Subspace.dual_finrank_eq, Module.finrank_fintype_fun_eq_card, Module.finrank_self]
  have hvc : 𝒜.vcDim ≤ Fintype.card ιp + 1 := by
    refine Finset.sup_le fun t ht => ?_
    have hsh := Finset.mem_shatterer.mp ht
    by_contra hlt
    push Not at hlt
    let v : t → Module.Dual ℝ (ιp → ℝ) × ℝ := fun i => ((F i).linear, F i 0)
    have hnli : ¬ LinearIndependent ℝ v := by
      intro hli
      have := hli.fintype_card_le_finrank
      rw [hdim, Fintype.card_coe] at this
      omega
    obtain ⟨g, hg, i1, hi1⟩ := Fintype.not_linearIndependent_iff.mp hnli
    obtain ⟨c, hc, i0, hci0⟩ : ∃ c : t → ℝ, ∑ i, c i • v i = 0 ∧ ∃ i0, 0 < c i0 := by
      rcases lt_or_gt_of_ne hi1 with h | h
      · refine ⟨-g, ?_, i1, by simp [h]⟩
        have e : ∑ i, (-g) i • v i = (-1 : ℝ) • ∑ i, g i • v i := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul]; congr 1; simp
        rw [e, hg, smul_zero]
      · exact ⟨g, hg, i1, h⟩
    set t' : Finset ι := t.filter fun i => ∃ h : i ∈ t, c ⟨i, h⟩ < 0
    obtain ⟨u, hu, htu⟩ := hsh (show t' ⊆ t from Finset.filter_subset _ _)
    obtain ⟨θ, rfl⟩ := (Finset.mem_filter.mp hu).2
    have key : ∀ i : t, (0 ≤ F i θ ↔ c i < 0) := by
      intro i
      have h1 := congrArg (fun A : Finset ι => (i : ι) ∈ A) htu
      simp only [t', mem_inter, mem_filter, mem_univ, true_and, eq_iff_iff] at h1
      constructor
      · intro h; obtain ⟨-, _, h'⟩ := h1.mp ⟨i.2, h⟩; exact h'
      · intro h; exact (h1.mpr ⟨i.2, i.2, h⟩).2
    have hnp : ∀ i : t, c i * F i θ ≤ 0 := by
      intro i
      rcases lt_trichotomy (c i) 0 with h | h | h
      · exact mul_nonpos_of_nonpos_of_nonneg h.le ((key i).mpr h)
      · simp [h]
      · have : F i θ < 0 := by
          by_contra h'; push Not at h'; have := (key i).mp h'; linarith
        exact (mul_neg_of_pos_of_neg h this).le
    have hneg0 : c i0 * F i0 θ < 0 := by
      have : F i0 θ < 0 := by
        by_contra h'; push Not at h'; have := (key i0).mp h'; linarith
      exact mul_neg_of_pos_of_neg hci0 this
    have hsum : ∑ i, c i * F i θ = 0 := by
      have h1 := congrArg (fun w : Module.Dual ℝ (ιp → ℝ) × ℝ => w.1 θ + w.2) hc
      simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, LinearMap.coe_sum,
        Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul, Prod.fst_zero, Prod.snd_zero,
        LinearMap.zero_apply, add_zero, v] at h1
      rw [← h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : F i θ = (F i).linear θ + F i 0 := by
        simpa using congrFun (AffineMap.decomp (F i)) θ
      rw [e]; ring
    have := Finset.single_le_sum (f := fun i => -(c i * F i θ)) (fun i _ => by
      have := hnp i; show 0 ≤ -(c i * F i θ); linarith) (mem_univ i0)
    simp only [Finset.sum_neg_distrib, hsum, neg_zero] at this
    linarith
  calc _ ≤ 𝒜.card := hinj
    _ ≤ 𝒜.shatterer.card := Finset.card_le_card_shatterer 𝒜
    _ ≤ ∑ k ∈ Iic 𝒜.vcDim, (Fintype.card ι).choose k := Finset.card_shatterer_le_sum_vcDim
    _ ≤ ∑ k ∈ Iic (Fintype.card ιp + 1), (Fintype.card ι).choose k :=
        Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr hvc)
    _ ≤ _ := PD83.sum_choose_le _ _

lemma euc_norm_sq {J : Type*} [Fintype J] (x : EuclideanSpace ℝ J) : ‖x‖ ^ 2 = ∑ s, x s ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

lemma grid_net (D : ℕ) {R α : ℝ} (hR : 0 ≤ R) (hα : 0 < α) :
    ∃ G : Finset (EuclideanSpace ℝ (Fin D)), (G.card : ℝ) ≤ (2 * R * (D + 1) / α + 3) ^ D ∧
      ∀ y : EuclideanSpace ℝ (Fin D), ‖y‖ ≤ R → ∃ u ∈ G, ‖y - u‖ ≤ α := by
  classical
  set δ : ℝ := α / (D + 1) with hδ
  have hD1 : (0 : ℝ) < D + 1 := by positivity
  have hδ0 : 0 < δ := div_pos hα hD1
  set n : ℕ := ⌈R / δ⌉₊ with hn
  let pt : (Fin D → Fin (2 * n + 1)) → EuclideanSpace ℝ (Fin D) :=
    fun j => WithLp.toLp 2 (fun i => δ * (((j i : ℕ) : ℝ) - n))
  refine ⟨(univ : Finset (Fin D → Fin (2 * n + 1))).image pt, ?_, ?_⟩
  · have h1 : (((univ : Finset (Fin D → Fin (2 * n + 1))).image pt).card : ℝ) ≤
        ((2 * n + 1 : ℕ) : ℝ) ^ D := by
      have := Finset.card_image_le (s := (univ : Finset (Fin D → Fin (2 * n + 1)))) (f := pt)
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
      exact_mod_cast this
    refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ D)
    have hc : (n : ℝ) < R / δ + 1 := Nat.ceil_lt_add_one (div_nonneg hR hδ0.le)
    have e : R / δ = R * (D + 1) / α := by rw [hδ]; field_simp
    push_cast
    rw [e] at hc
    have : 2 * R * (D + 1) / α = 2 * (R * (D + 1) / α) := by ring
    linarith
  · intro y hy
    have hyi : ∀ i, |y i| ≤ R := by
      intro i
      have h1 : y i ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [euc_norm_sq]
        exact Finset.single_le_sum (f := fun i => y i ^ 2) (fun i _ => sq_nonneg _) (mem_univ i)
      have h2 : ‖y‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
      exact abs_le_of_sq_le_sq' (h1.trans h2) hR |> fun h => abs_le.mpr h
    have hRn : R / δ ≤ n := Nat.le_ceil _
    have hfl : ∀ i, -(n : ℤ) ≤ ⌊y i / δ⌋ ∧ ⌊y i / δ⌋ ≤ n := by
      intro i
      have hb := abs_le.mp (hyi i)
      have h1 : -(R / δ) ≤ y i / δ := by
        rw [← neg_div]; exact div_le_div_of_nonneg_right hb.1 hδ0.le
      have h2 : y i / δ ≤ R / δ := div_le_div_of_nonneg_right hb.2 hδ0.le
      constructor
      · rw [Int.le_floor]; push_cast; linarith
      · have := Int.floor_le (y i / δ)
        have : (⌊y i / δ⌋ : ℝ) ≤ n := by linarith
        exact_mod_cast this
    let j : Fin D → Fin (2 * n + 1) := fun i =>
      ⟨(⌊y i / δ⌋ + n).toNat, by have := hfl i; omega⟩
    refine ⟨pt j, Finset.mem_image_of_mem _ (mem_univ _), ?_⟩
    have hpt : ∀ i, (pt j) i = δ * ⌊y i / δ⌋ := by
      intro i
      show δ * ((((⌊y i / δ⌋ + n).toNat : ℕ) : ℝ) - n) = _
      have h0 : 0 ≤ ⌊y i / δ⌋ + n := by have := hfl i; omega
      have : (((⌊y i / δ⌋ + n).toNat : ℕ) : ℝ) = ((⌊y i / δ⌋ + n : ℤ) : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
      rw [this]; push_cast; ring
    have herr : ∀ i, (y i - (pt j) i) ^ 2 ≤ δ ^ 2 := by
      intro i
      rw [hpt]
      have h1 := Int.floor_le (y i / δ)
      have h2 := Int.lt_floor_add_one (y i / δ)
      have e1 : y i = δ * (y i / δ) := by field_simp
      have a1 : 0 ≤ y i - δ * ⌊y i / δ⌋ := by
        have := mul_le_mul_of_nonneg_left h1 hδ0.le; linarith
      have a2 : y i - δ * ⌊y i / δ⌋ ≤ δ := by
        have := mul_le_mul_of_nonneg_left h2.le hδ0.le; nlinarith
      exact pow_le_pow_left₀ a1 a2 2
    have hsq : ‖y - pt j‖ ^ 2 ≤ α ^ 2 := by
      rw [euc_norm_sq]
      calc ∑ s, (y - pt j) s ^ 2 ≤ ∑ _s : Fin D, δ ^ 2 :=
            Finset.sum_le_sum fun s _ => by simpa using herr s
        _ = D * δ ^ 2 := by simp
        _ ≤ α ^ 2 := by
          rw [hδ, div_pow]
          have : (D : ℝ) ≤ (D + 1) ^ 2 := by nlinarith
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          nlinarith [sq_nonneg α]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hα.le two_ne_zero).mp hsq

lemma subspace_net {J : Type*} [Fintype J] (V : Submodule ℝ (J → ℝ)) {D : ℕ}
    (hD : Module.finrank ℝ V ≤ D) {R α : ℝ} (hR : 0 ≤ R) (hα : 0 < α) :
    ∃ 𝒩 : Finset (J → ℝ), (𝒩.card : ℝ) ≤ (2 * R * (Fintype.card J + 1) / α + 3) ^ D ∧
      ∀ v ∈ V, ∑ s, v s ^ 2 ≤ R ^ 2 → ∃ u ∈ 𝒩, ∑ s, (v s - u s) ^ 2 ≤ α ^ 2 := by
  classical
  let e : (J → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ J := (WithLp.linearEquiv 2 ℝ (J → ℝ)).symm
  have he : ∀ x, ‖e x‖ ^ 2 = ∑ s, x s ^ 2 := fun x => by rw [euc_norm_sq]; rfl
  let V' : Submodule ℝ (EuclideanSpace ℝ J) := V.map (e : (J → ℝ) →ₗ[ℝ] _)
  have hD' : Module.finrank ℝ V' = Module.finrank ℝ V := LinearEquiv.finrank_map_eq e V
  let b := stdOrthonormalBasis ℝ V'
  obtain ⟨G, hG, hGnet⟩ := grid_net (Module.finrank ℝ V') hR hα
  refine ⟨G.image (fun y => e.symm ((b.repr.symm y : V') : EuclideanSpace ℝ J)), ?_, ?_⟩
  · refine (Nat.cast_le.mpr Finset.card_image_le).trans (hG.trans ?_)
    have hVN : Module.finrank ℝ V ≤ Fintype.card J := by
      have := Submodule.finrank_le V; rwa [Module.finrank_fintype_fun_eq_card] at this
    have hb1 : (1 : ℝ) ≤ 2 * R * (Fintype.card J + 1) / α + 3 := by
      have : 0 ≤ 2 * R * (Fintype.card J + 1) / α := by positivity
      linarith
    calc (2 * R * (Module.finrank ℝ V' + 1) / α + 3) ^ Module.finrank ℝ V'
        ≤ (2 * R * (Fintype.card J + 1) / α + 3) ^ Module.finrank ℝ V' := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          have : (Module.finrank ℝ V' : ℝ) ≤ Fintype.card J := by rw [hD']; exact_mod_cast hVN
          have : 2 * R * (Module.finrank ℝ V' + 1) ≤ 2 * R * (Fintype.card J + 1) := by
            have := mul_le_mul_of_nonneg_left (show (Module.finrank ℝ V' : ℝ) + 1 ≤ Fintype.card J + 1 by
              linarith) (show 0 ≤ 2 * R by linarith)
            linarith
          have := div_le_div_of_nonneg_right this hα.le
          linarith
      _ ≤ _ := pow_le_pow_right₀ hb1 (by rw [hD']; exact hD)
  · intro v hv hvR
    let w : V' := ⟨e v, Submodule.mem_map_of_mem hv⟩
    have hw : ‖b.repr w‖ ≤ R := by
      rw [LinearIsometryEquiv.norm_map]
      have h1 : ‖w‖ ^ 2 ≤ R ^ 2 := by
        show ‖e v‖ ^ 2 ≤ R ^ 2
        rw [he]; exact hvR
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero).mp h1
    obtain ⟨u, hu, hyu⟩ := hGnet _ hw
    refine ⟨_, Finset.mem_image_of_mem _ hu, ?_⟩
    have h2 : ∑ s, (v s - (e.symm ((b.repr.symm u : V') : EuclideanSpace ℝ J)) s) ^ 2 =
        ‖b.repr w - u‖ ^ 2 := by
      have : ‖b.repr w - u‖ = ‖w - b.repr.symm u‖ := by
        rw [← LinearIsometryEquiv.norm_map b.repr.symm, map_sub,
          LinearIsometryEquiv.symm_apply_apply]
      have h3 : ‖w - b.repr.symm u‖ =
          ‖e v - ((b.repr.symm u : V') : EuclideanSpace ℝ J)‖ := rfl
      have hz : ((b.repr.symm u : V') : EuclideanSpace ℝ J) =
          e (e.symm ((b.repr.symm u : V') : EuclideanSpace ℝ J)) :=
        (e.apply_symm_apply _).symm
      rw [this, h3, hz, ← map_sub, he]
      rfl
    rw [h2]
    exact pow_le_pow_left₀ (norm_nonneg _) hyu 2

lemma affine_cone_sub {ιp J : Type*} [Fintype ιp] [Fintype J] (W : (ιp → ℝ) →ᵃ[ℝ] (J → ℝ)) :
    Module.finrank ℝ (LinearMap.range W.linear ⊔ Submodule.span ℝ {W 0} :
      Submodule ℝ (J → ℝ)) ≤ Fintype.card ιp + 1 ∧
    ∀ (θ : ιp → ℝ) (lam : ℝ), lam • W θ ∈
      (LinearMap.range W.linear ⊔ Submodule.span ℝ {W 0} : Submodule ℝ (J → ℝ)) := by
  constructor
  · refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (add_le_add ?_ ?_)
    · have := LinearMap.finrank_range_le W.linear
      rwa [Module.finrank_fintype_fun_eq_card] at this
    · exact (finrank_span_le_card ({W 0} : Set (J → ℝ))).trans (by simp)
  · intro θ lam
    have e : W θ = W.linear θ + W 0 := by simpa using congrFun (AffineMap.decomp W) θ
    rw [e, smul_add, ← map_smul]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

lemma piecewise_net {ιp J : Type*} [Fintype ιp] [Fintype J] (w : (ιp → ℝ) → (J → ℝ))
    (𝒦 : Finset ((ιp → ℝ) →ᵃ[ℝ] (J → ℝ))) (h𝒦 : ∀ θ, ∃ W ∈ 𝒦, w θ = W θ)
    {R α : ℝ} (hR : 0 ≤ R) (hα : 0 < α) :
    ∃ 𝒩 : Finset (J → ℝ),
      IsNet {v | ∑ s, v s ^ 2 ≤ R ^ 2 ∧ ∃ (θ : ιp → ℝ) (lam : ℝ), v = lam • w θ} α 𝒩 ∧
      (𝒩.card : ℝ) ≤ 𝒦.card * (2 * R * (Fintype.card J + 1) / α + 3) ^ (Fintype.card ιp + 1) := by
  classical
  have hW : ∀ W : (ιp → ℝ) →ᵃ[ℝ] (J → ℝ), ∃ 𝒩 : Finset (J → ℝ),
      (𝒩.card : ℝ) ≤ (2 * R * (Fintype.card J + 1) / α + 3) ^ (Fintype.card ιp + 1) ∧
      ∀ v ∈ (LinearMap.range W.linear ⊔ Submodule.span ℝ {W 0} : Submodule ℝ (J → ℝ)),
        ∑ s, v s ^ 2 ≤ R ^ 2 → ∃ u ∈ 𝒩, ∑ s, (v s - u s) ^ 2 ≤ α ^ 2 :=
    fun W => subspace_net _ (affine_cone_sub W).1 hR hα
  choose net hnet using hW
  refine ⟨𝒦.biUnion net, ?_, ?_⟩
  · rintro v ⟨hvR, θ, lam, rfl⟩
    obtain ⟨W, hW𝒦, hWθ⟩ := h𝒦 θ
    obtain ⟨u, hu, hd⟩ := (hnet W).2 _ (hWθ ▸ (affine_cone_sub W).2 θ lam) hvR
    exact ⟨u, Finset.mem_biUnion.mpr ⟨W, hW𝒦, hu⟩, hd⟩
  · calc ((𝒦.biUnion net).card : ℝ) ≤ ∑ W ∈ 𝒦, ((net W).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _W ∈ 𝒦, (2 * R * (Fintype.card J + 1) / α + 3) ^ (Fintype.card ιp + 1) :=
          Finset.sum_le_sum fun W _ => (hnet W).1
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

def sgnOf (b1 b2 : Bool) : SignType := if b1 then (if b2 then 0 else 1) else -1

lemma sign_eq_sgnOf (t : ℝ) : SignType.sign t = sgnOf (decide (0 ≤ t)) (decide (0 ≤ -t)) := by
  rcases lt_trichotomy t 0 with h | h | h
  · have h1 : ¬ 0 ≤ t := not_le.mpr h
    simp [sgnOf, h1, sign_neg h]
  · simp [sgnOf, h]
  · have h2 : ¬ 0 ≤ -t := by linarith
    simp [sgnOf, h.le, h2, sign_pos h]

lemma clip_eq_cases (a t : ℝ) :
    clip a t = if 0 ≤ t - a then max (-a) a else if 0 ≤ t + a then t else -a := by
  unfold clip
  split_ifs with h1 h2
  · rw [min_eq_left (by linarith)]
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]

lemma bound_65 {p M K N H : ℕ} {R α : ℝ} (hα : 0 < α) (hR : 0 ≤ R) (n : ℕ)
    (hn : (n : ℝ) ≤ (2 * (2 * H + 1)) ^ (p + 1) * (2 * (2 * N + 1)) ^ (p + 1) *
      (2 * R * (N + 1) / α + 3) ^ (p + 1)) :
    Real.log n ≤ 9 * (p + 1) * Real.log ((H + M + N + 2) * (K + 1) * (1 + R / α)) := by
  set X : ℝ := H + M + N + 2
  set Q : ℝ := X * (K + 1) * (1 + R / α) with hQ
  have hRα : 0 ≤ R / α := div_nonneg hR hα.le
  have hYZ : 1 ≤ ((K : ℝ) + 1) * (1 + R / α) := by
    have : (1 : ℝ) ≤ K + 1 := by have := (K.cast_nonneg : (0 : ℝ) ≤ K); linarith
    nlinarith
  have hXQ : X ≤ Q := by
    rw [hQ, mul_assoc]; have : 0 ≤ X := by positivity
    nlinarith
  have hX2 : 2 ≤ X := by
    have : (0 : ℝ) ≤ H + M + N := by positivity
    simp only [X]; linarith
  have hQ2 : 2 ≤ Q := hX2.trans hXQ
  have hH : (H : ℝ) + 1 ≤ X := by
    have : (0 : ℝ) ≤ M + N := by positivity
    simp only [X]; linarith
  have hN : (N : ℝ) + 1 ≤ X := by
    have : (0 : ℝ) ≤ H + M := by positivity
    simp only [X]; linarith
  have h1 : 2 * (2 * (H : ℝ) + 1) ≤ 4 * Q := by linarith
  have h2 : 2 * (2 * (N : ℝ) + 1) ≤ 4 * Q := by linarith
  have h3 : 2 * R * (N + 1) / α + 3 ≤ 4 * Q := by
    have e : 2 * R * (N + 1) / α = 2 * (N + 1) * (R / α) := by ring
    have a1 : (N + 1 : ℝ) * (1 + R / α) ≤ X * ((K + 1) * (1 + R / α)) :=
      mul_le_mul hN (by have : (0 : ℝ) ≤ K := K.cast_nonneg; nlinarith) (by linarith) (by positivity)
    have a2 : 0 ≤ (N : ℝ) * (R / α) := by positivity
    rw [e, hQ, mul_assoc]; nlinarith
  have hc : (n : ℝ) ≤ (4 * Q) ^ (3 * (p + 1)) := by
    have b1 : (0 : ℝ) ≤ 2 * (2 * H + 1) := by positivity
    have b2 : (0 : ℝ) ≤ 2 * (2 * N + 1) := by positivity
    have b3 : (0 : ℝ) ≤ 2 * R * (N + 1) / α + 3 := by positivity
    calc (n : ℝ) ≤ _ := hn
      _ = (2 * (2 * H + 1) * (2 * (2 * N + 1)) * (2 * R * (N + 1) / α + 3)) ^ (p + 1) := by
          rw [mul_pow (2 * (2 * (H : ℝ) + 1) * (2 * (2 * N + 1))), mul_pow (2 * (2 * (H : ℝ) + 1))]
      _ ≤ (4 * Q * (4 * Q) * (4 * Q)) ^ (p + 1) :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul (mul_le_mul h1 h2 b2 (by linarith)) h3 b3 (by positivity)) _
      _ = (4 * Q) ^ (3 * (p + 1)) := by rw [pow_mul]; ring
  have hlogQ : 0 < Real.log Q := Real.log_pos (by linarith)
  have hlog4 : Real.log 4 ≤ 2 * Real.log Q := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]
    have := Real.log_le_log (by norm_num) hQ2
    linarith
  have hp : (0 : ℝ) ≤ p + 1 := by positivity
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
  · have := Real.log_le_log (by exact_mod_cast hpos) hc
    rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)] at this
    push_cast at this
    nlinarith

theorem lemma_6_5_gen {ιp ιM ιK ιH J : Type*} [Fintype ιp] [Fintype ιM] [Fintype ιK]
    [Fintype ιH] [Fintype J]
    (g : ιM → ιK → (ιp → ℝ) →ᵃ[ℝ] ℝ) (tests : ιH → (ιp → ℝ) →ᵃ[ℝ] ℝ)
    (sel : (ιH → SignType) → ιM → ιK) (Λ : (ιM → ℝ) →ₗ[ℝ] (J → ℝ))
    (cap : Option (J → ℝ)) (R α : ℝ) (hα : 0 < α) (hR : 0 ≤ R) :
    ∃ 𝒩 : Finset (J → ℝ),
      IsNet {v | ∑ s, v s ^ 2 ≤ R ^ 2 ∧ ∃ (θ : ιp → ℝ) (lam : ℝ),
          v = lam • (fun s => match cap with
            | none => Λ (fun x => g x (sel (fun h => SignType.sign (tests h θ)) x) θ) s
            | some a => clip (a s) (Λ (fun x => g x (sel (fun h => SignType.sign (tests h θ)) x)
                θ) s))} α 𝒩 ∧
      Real.log 𝒩.card ≤ 9 * (Fintype.card ιp + 1) * Real.log ((Fintype.card ιH +
        Fintype.card ιM + Fintype.card J + 2) * (Fintype.card ιK + 1) * (1 + R / α)) := by
  classical
  let F1 : Bool × ιH → (ιp → ℝ) →ᵃ[ℝ] ℝ := fun bh =>
    if bh.1 then tests bh.2 else -tests bh.2
  let P1 := (univ : Finset (Bool × ιH → Bool)).filter
    (fun β : Bool × ιH → Bool => ∃ θ, ∀ i, β i = decide (0 ≤ F1 i θ))
  have hP1 : (P1.card : ℝ) ≤ (2 * (2 * (Fintype.card ιH : ℝ) + 1)) ^ (Fintype.card ιp + 1) := by
    have := affine_patterns_card F1
    have hc : Fintype.card (Bool × ιH) = 2 * Fintype.card ιH := by simp [Fintype.card_prod]
    rw [hc] at this
    exact_mod_cast this
  let β1 : (ιp → ℝ) → (Bool × ιH → Bool) := fun θ i => decide (0 ≤ F1 i θ)
  have hβ1 : ∀ θ, β1 θ ∈ P1 := fun θ =>
    Finset.mem_filter.mpr ⟨mem_univ _, θ, fun _ => rfl⟩
  let σOf : (Bool × ιH → Bool) → ιH → SignType := fun β h =>
    sgnOf (β (true, h)) (β (false, h))
  have hσ : ∀ θ, σOf (β1 θ) = fun h => SignType.sign (tests h θ) := by
    intro θ; funext h
    simp [σOf, β1, F1, sign_eq_sgnOf]
  let ψ : (ιH → SignType) → (ιp → ℝ) →ᵃ[ℝ] (J → ℝ) := fun σ =>
    (Λ.toAffineMap).comp (AffineMap.pi fun x => g x (sel σ x))
  have hψ : ∀ σ θ, ψ σ θ = Λ (fun x => g x (sel σ x) θ) := fun _ _ => rfl
  have hA2 : (1 : ℝ) ≤ (2 * (2 * (Fintype.card J : ℝ) + 1)) ^ (Fintype.card ιp + 1) :=
    one_le_pow₀ (by have := ((Fintype.card J).cast_nonneg : (0 : ℝ) ≤ Fintype.card J); linarith)
  have hA3 : (0 : ℝ) ≤ (2 * R * (Fintype.card J + 1) / α + 3) ^ (Fintype.card ιp + 1) := by positivity
  cases cap with
  | none =>
    obtain ⟨𝒩, hnet, hcard⟩ := piecewise_net (fun θ => ψ (σOf (β1 θ)) θ)
      (P1.image fun β => ψ (σOf β)) (fun θ => ⟨_, Finset.mem_image_of_mem _ (hβ1 θ), rfl⟩) hR hα
    refine ⟨𝒩, fun v hv => hnet v ?_, ?_⟩
    · obtain ⟨h1, θ, lam, rfl⟩ := hv
      refine ⟨h1, θ, lam, ?_⟩
      rw [hσ θ]; rfl
    · refine bound_65 hα hR _ (hcard.trans ?_)
      have : ((P1.image fun β => ψ (σOf β)).card : ℝ) ≤ P1.card := by
        exact_mod_cast Finset.card_image_le
      have h0 : (0 : ℝ) ≤ (2 * (2 * (Fintype.card ιH : ℝ) + 1)) ^ (Fintype.card ιp + 1) := by positivity
      have := mul_le_mul_of_nonneg_right (this.trans hP1) hA3
      have := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right h0 hA2) hA3
      linarith
  | some a =>
    let coord : J → (J → ℝ) →ᵃ[ℝ] ℝ := fun s => (LinearMap.proj s).toAffineMap
    let F2 : (ιH → SignType) → Bool × J → (ιp → ℝ) →ᵃ[ℝ] ℝ := fun σ bs =>
      if bs.1 then (coord bs.2).comp (ψ σ) - AffineMap.const ℝ (ιp → ℝ) (a bs.2)
      else (coord bs.2).comp (ψ σ) + AffineMap.const ℝ (ιp → ℝ) (a bs.2)
    let P2 := fun σ => (univ : Finset (Bool × J → Bool)).filter
      (fun β : Bool × J → Bool => ∃ θ, ∀ i, β i = decide (0 ≤ F2 σ i θ))
    have hP2 : ∀ σ, ((P2 σ).card : ℝ) ≤ (2 * (2 * (Fintype.card J : ℝ) + 1)) ^ (Fintype.card ιp + 1) := by
      intro σ
      have := affine_patterns_card (F2 σ)
      have hc : Fintype.card (Bool × J) = 2 * Fintype.card J := by simp [Fintype.card_prod]
      rw [hc] at this
      exact_mod_cast this
    let Wc : (ιH → SignType) → (Bool × J → Bool) → (ιp → ℝ) →ᵃ[ℝ] (J → ℝ) :=
      fun σ β => AffineMap.pi fun s =>
        if β (true, s) then AffineMap.const ℝ (ιp → ℝ) (max (-a s) (a s))
        else if β (false, s) then (coord s).comp (ψ σ)
        else AffineMap.const ℝ (ιp → ℝ) (-a s)
    let 𝒦 := P1.biUnion fun β => (P2 (σOf β)).image (Wc (σOf β))
    have h𝒦 : ∀ θ, ∃ W ∈ 𝒦, (fun s => clip (a s) (ψ (σOf (β1 θ)) θ s)) = W θ := by
      intro θ
      set σ := σOf (β1 θ)
      let β2 : Bool × J → Bool := fun i => decide (0 ≤ F2 σ i θ)
      refine ⟨Wc σ β2, Finset.mem_biUnion.mpr ⟨β1 θ, hβ1 θ, Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨mem_univ _, θ, fun _ => rfl⟩)⟩, ?_⟩
      funext s
      rw [clip_eq_cases]
      simp [Wc, β2, F2, coord]
      split_ifs <;> rfl
    obtain ⟨𝒩, hnet, hcard⟩ := piecewise_net (fun θ s => clip (a s) (ψ (σOf (β1 θ)) θ s))
      𝒦 h𝒦 hR hα
    refine ⟨𝒩, fun v hv => hnet v ?_, ?_⟩
    · obtain ⟨h1, θ, lam, rfl⟩ := hv
      refine ⟨h1, θ, lam, ?_⟩
      rw [hσ θ]; rfl
    · refine bound_65 hα hR _ (hcard.trans ?_)
      have hK : (𝒦.card : ℝ) ≤ (2 * (2 * (Fintype.card ιH : ℝ) + 1)) ^ (Fintype.card ιp + 1) * (2 * (2 * (Fintype.card J : ℝ) + 1)) ^ (Fintype.card ιp + 1) := by
        calc (𝒦.card : ℝ) ≤ ∑ β ∈ P1, (((P2 (σOf β)).image (Wc (σOf β))).card : ℝ) := by
              exact_mod_cast Finset.card_biUnion_le
          _ ≤ ∑ _β ∈ P1, ((2 * (2 * (Fintype.card J : ℝ) + 1)) ^ (Fintype.card ιp + 1) : ℝ) := Finset.sum_le_sum fun β _ =>
              (Nat.cast_le.mpr Finset.card_image_le).trans (hP2 _)
          _ = P1.card * (2 * (2 * (Fintype.card J : ℝ) + 1)) ^ (Fintype.card ιp + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right hP1 (by positivity)
      exact mul_le_mul_of_nonneg_right hK hA3

namespace RefClustering

variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

lemma Φ_pos (j : Fin A.κ) : 0 < A.Φ j := A.cost_pos j

lemma Φtot_pos_of (j : Fin A.κ) : 0 < A.Φtot :=
  lt_of_lt_of_le (A.Φ_pos j)
    (Finset.single_le_sum (fun i _ => (A.Φ_pos i).le) (Finset.mem_univ j))

lemma sum_pair_wsum (T : ℝ) (ω : A.Ω T) (f : X → ℝ) :
    ∑ s, wsum (A.pair T ω s) f = wsum (A.sample T ω) f - wsum A.retained f := by
  rw [sample, wsum_add, wsum_finset_sum, Fintype.sum_sigma]
  simp only [pair, clusterSample, wsum_smul, wsum_finset_sum, Finset.mul_sum]
  ring

lemma pair_balanced (T : ℝ) (ω : A.Ω T) (s : A.Pairs T) :
    IsBalancedPair (A.part s.1) (A.rz s.1) (A.Φ s.1 / mass (A.part s.1))
      (A.B s.1 (ω s.1 s.2)) :=
  (A.selected_spec s.1).2.1 _

lemma pair_nonneg (T : ℝ) (ω : A.Ω T) (s : A.Pairs T) : IsNonneg (A.pair T ω s) := fun x => by
  simp only [pair, Finsupp.smul_apply, smul_eq_mul]
  exact mul_nonneg (div_nonneg (mass_nonneg (A.nonneg _)) (Nat.cast_nonneg _))
    ((A.pair_balanced T ω s).nonneg x)

lemma pair_mass (T : ℝ) (ω : A.Ω T) (s : A.Pairs T) :
    mass (A.pair T ω s) = mass (A.part s.1) / A.m T s.1 := by
  rw [pair, mass_smul, (A.pair_balanced T ω s).mass_eq, mul_one]

lemma pair_cost (T : ℝ) (ω : A.Ω T) (s : A.Pairs T) :
    wsum (A.pair T ω s) (fun x => dist x (A.center s.1) ^ z) = A.Φ s.1 / A.m T s.1 := by
  rw [pair, wsum_smul]
  change mass (A.part s.1) / A.m T s.1 * wsum _ (A.rz s.1) = _
  rw [(A.pair_balanced T ω s).cost_eq]
  have := A.mass_pos s.1
  field_simp

lemma pair_support (T : ℝ) (ω : A.Ω T) (s : A.Pairs T) :
    (A.pair T ω s).support ⊆ (A.part s.1).support :=
  (Finsupp.support_smul).trans (A.pair_balanced T ω s).supp_sub

lemma m_pos (T : ℝ) (s : A.Pairs T) : 0 < (A.m T s.1 : ℝ) := by
  have := s.2.pos; exact_mod_cast this

lemma cost_div_m_le (T : ℝ) (hT : 0 < T) (j : Fin A.κ) (hm : 0 < (A.m T j : ℝ)) :
    A.Φ j / A.m T j ≤ A.Φtot / T := by
  have hΦ := A.Φ_pos j
  have hΦt := A.Φtot_pos_of j
  have hle : T * A.Φ j / A.Φtot ≤ A.m T j := Nat.le_ceil _
  rw [div_le_div_iff₀ hm hT]
  rw [div_le_iff₀ hΦt] at hle
  nlinarith

lemma sum_cost_div_m_le (T : ℝ) : ∑ s : A.Pairs T, A.Φ s.1 / A.m T s.1 ≤ A.Φtot := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (A.m T j) with h | h
  · rw [h]; simp; exact (A.Φ_pos j).le
  · have : (0 : ℝ) < A.m T j := by exact_mod_cast h
    rw [mul_div_cancel₀ _ this.ne']

end RefClustering

namespace RefClustering

variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

end RefClustering

namespace RefClustering
variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

lemma pair_support_card (T : ℝ) (ω : A.Ω T) (s : A.Pairs T) :
    (A.pair T ω s).support.card ≤ 2 :=
  (Finset.card_le_card Finsupp.support_smul).trans (A.pair_balanced T ω s).card_le

lemma card_pairs_le (T : ℝ) (hT : 0 ≤ T) : (Fintype.card (A.Pairs T) : ℝ) ≤ T + k := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  push_cast
  rcases Nat.eq_zero_or_pos A.κ with h0 | hpos
  · have : IsEmpty (Fin A.κ) := by rw [h0]; infer_instance
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    positivity
  · have hΦt := A.Φtot_pos_of ⟨0, hpos⟩
    have h1 : ∀ j, (A.m T j : ℝ) ≤ T * A.Φ j / A.Φtot + 1 := fun j =>
      (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hT (A.Φ_pos j).le) hΦt.le)).le
    calc ∑ j, (A.m T j : ℝ) ≤ ∑ j, (T * A.Φ j / A.Φtot + 1) := Finset.sum_le_sum fun j _ => h1 j
      _ = T + A.κ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
          have : ∑ j, A.Φ j = A.Φtot := rfl
          rw [this, mul_div_assoc, div_self hΦt.ne', mul_one]
          simp
      _ ≤ T + k := by
          have : (A.κ : ℝ) ≤ k := by exact_mod_cast A.hκ
          linarith

noncomputable def pairPts (T : ℝ) (ω ω' : A.Ω T) : Finset X := by
  classical exact univ.biUnion fun s : A.Pairs T => (A.pair T ω s).support ∪ (A.pair T ω' s).support

lemma mem_pairPts (T : ℝ) (ω ω' : A.Ω T) (x : X)
    (hx : ∃ s, x ∈ (A.pair T ω s).support ∨ x ∈ (A.pair T ω' s).support) :
    x ∈ A.pairPts T ω ω' := by
  classical
  obtain ⟨s, hs⟩ := hx
  unfold pairPts
  exact Finset.mem_biUnion.mpr ⟨s, mem_univ _, Finset.mem_union.mpr hs⟩

lemma pairPts_card (T : ℝ) (ω ω' : A.Ω T) (hT : 0 ≤ T) :
    ((A.pairPts T ω ω').card : ℝ) ≤ 4 * (T + k) := by
  classical
  have h1 : (A.pairPts T ω ω').card ≤ ∑ s : A.Pairs T,
      ((A.pair T ω s).support ∪ (A.pair T ω' s).support).card := by
    unfold pairPts; exact Finset.card_biUnion_le
  have h2 : ∀ s : A.Pairs T, ((A.pair T ω s).support ∪ (A.pair T ω' s).support).card ≤ 4 :=
    fun s => (Finset.card_union_le _ _).trans (by
      have := A.pair_support_card T ω s; have := A.pair_support_card T ω' s; omega)
  have h3 : (A.pairPts T ω ω').card ≤ 4 * Fintype.card (A.Pairs T) := by
    refine h1.trans ?_
    calc _ ≤ ∑ _s : A.Pairs T, 4 := Finset.sum_le_sum fun s _ => h2 s
      _ = 4 * Fintype.card (A.Pairs T) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have h4 := A.card_pairs_le T hT
  have : ((A.pairPts T ω ω').card : ℝ) ≤ 4 * Fintype.card (A.Pairs T) := by exact_mod_cast h3
  linarith
end RefClustering

namespace L72
variable {k : ℕ} {ιM : Type*}

lemma sign_ne_neg_one {t : ℝ} : SignType.sign t ≠ -1 ↔ 0 ≤ t := by
  rw [Ne, sign_eq_neg_one_iff, not_lt]

end L72

lemma wsum_congr_supp {X : Type*} {W : WSet X} {f g : X → ℝ}
    (h : ∀ x ∈ W.support, f x = g x) : wsum W f = wsum W g :=
  Finset.sum_congr rfl fun x hx => by rw [h x hx]

namespace L94
variable {k κ z : ℕ} {ιM : Type*}

end L94
lemma log_le_poly {w c Y : ℝ} (e : ℕ) (hY : 4 ≤ Y) (hc : 1 ≤ c) (hw0 : 0 < w)
    (hw : w ≤ c * Y ^ e) : Real.log w ≤ (c + e) * plog Y := by
  have hP1 : 1 ≤ plog Y := by
    have : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hYP : Real.log Y ≤ plog Y := Real.log_le_log (by linarith) (by linarith)
  have h1 : Real.log w ≤ Real.log c + e * Real.log Y := by
    rw [← Real.log_pow, ← Real.log_mul (by linarith) (by positivity)]
    exact Real.log_le_log hw0 hw
  have h2 : Real.log c ≤ c := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h3 : c ≤ c * plog Y := le_mul_of_one_le_right (by linarith) hP1
  have h4 : (e : ℝ) * Real.log Y ≤ e * plog Y := mul_le_mul_of_nonneg_left hYP (by positivity)
  nlinarith

namespace A94

lemma sum_sq_triangle {ι : Type*} [Fintype ι] (w u vt : ι → ℝ) {α : ℝ}
    (h1 : ∑ s, (vt s - w s) ^ 2 ≤ α ^ 2 / 8) (h2 : ∑ s, (vt s - u s) ^ 2 ≤ (α / 2) ^ 2) :
    ∑ s, (w s - u s) ^ 2 ≤ α ^ 2 := by
  have : ∑ s, (w s - u s) ^ 2 ≤ ∑ s, (2 * (vt s - w s) ^ 2 + 2 * (vt s - u s) ^ 2) :=
    Finset.sum_le_sum fun s _ => by nlinarith [sq_nonneg ((vt s - u s) + (vt s - w s))]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
  nlinarith [sq_nonneg α]

lemma sum_sq_bound {ι : Type*} [Fintype ι] (w vt : ι → ℝ) {α C : ℝ} (hα1 : α ≤ 1)
    (hα0 : 0 < α) (hC : 0 ≤ C) (h1 : ∑ s, (vt s - w s) ^ 2 ≤ α ^ 2 / 8)
    (h2 : ∑ s, w s ^ 2 ≤ C) : ∑ s, vt s ^ 2 ≤ (2 + 2 * C) ^ 2 := by
  have : ∑ s, vt s ^ 2 ≤ ∑ s, (2 * (vt s - w s) ^ 2 + 2 * w s ^ 2) :=
    Finset.sum_le_sum fun s _ => by nlinarith [sq_nonneg (vt s - 2 * w s)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
  have : α ^ 2 ≤ 1 := by nlinarith
  nlinarith

end A94

end CapCoreset
end

section
namespace CapCoreset

open Finset

lemma clipI_between {A w t : ℝ} (hw : 0 ≤ w) :
    min t A ≤ clipI (A - w) (A + w) t ∧ clipI (A - w) (A + w) t ≤ max t A ∧
      |clipI (A - w) (A + w) t - A| ≤ w := by
  unfold clipI
  refine ⟨?_, ?_, ?_⟩
  · rcases le_total t A with h | h
    · rw [min_eq_left h]
      exact le_max_of_le_right (le_of_eq (min_eq_left (by linarith)).symm)
    · rw [min_eq_right h]
      exact le_max_of_le_right (le_min h (by linarith))
  · refine max_le (le_trans (by linarith : A - w ≤ A) (le_max_right _ _)) ?_
    exact le_trans (min_le_left _ _) (le_max_left _ _)
  · rw [abs_le]; constructor
    · have := le_max_left (A - w) (min t (A + w)); linarith
    · have := max_le (by linarith : A - w ≤ A + w) (min_le_right t (A + w)); linarith

lemma clipI_mono {lo hi t lo' hi' t' : ℝ} (h1 : lo ≤ lo') (h2 : hi ≤ hi') (h3 : t ≤ t') :
    clipI lo hi t ≤ clipI lo' hi' t' :=
  max_le_max h1 (min_le_min h3 h2)

lemma clipI_add (lo hi t e : ℝ) : clipI (lo + e) (hi + e) (t + e) = clipI lo hi t + e := by
  unfold clipI
  rw [min_add_add_right, max_add_add_right]

lemma clipI_shift {lo hi t lo' hi' t' e : ℝ} (h1 : lo ≤ lo') (h2 : hi ≤ hi') (h3 : t ≤ t')
    (h1' : lo' ≤ lo + e) (h2' : hi' ≤ hi + e) (h3' : t' ≤ t + e) :
    0 ≤ clipI lo' hi' t' - clipI lo hi t ∧ clipI lo' hi' t' - clipI lo hi t ≤ e := by
  refine ⟨sub_nonneg.2 (clipI_mono h1 h2 h3), ?_⟩
  have := clipI_mono h1' h2' h3'
  rw [clipI_add] at this
  linarith

section clipcost

variable {X : Type*} [PseudoMetricSpace X] {z : ℕ} {η : ℝ}

lemma clipCost_between (hη0 : 0 < η) (x a c : X) :
    min (dist x c ^ z) (dist a c ^ z) ≤ clipCost η z x a c ∧
      clipCost η z x a c ≤ max (dist x c ^ z) (dist a c ^ z) ∧
      |clipCost η z x a c - dist a c ^ z| ≤ dist x a ^ z / η ^ (z - 1) :=
  clipI_between (by positivity)

lemma clipCost_nonneg (hη0 : 0 < η) (x a c : X) : 0 ≤ clipCost η z x a c :=
  le_trans (le_min (by positivity) (by positivity)) (clipCost_between hη0 x a c).1

end clipcost

namespace RefClustering

variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

end RefClustering

theorem lemma_9_3_clip (z : ℕ) (hz : 2 ≤ z) :
    ∃ Cz : ℝ, 0 < Cz ∧ ∀ (X : Type) [PseudoMetricSpace X] (k : ℕ) [NeZero k] (P : WSet X)
      (αref : ℝ) (A : RefClustering k z P αref) (T η : ℝ) (ω ω' : A.Ω T), 1 ≤ T → 0 < η →
      η < 1 / 2 → ∀ v ∈ A.gVecs T η (A.clipMat η) ω ω', ∑ s, v s ^ 2 ≤ Cz := by
  obtain ⟨C6, hC6, h96⟩ := lemma_9_6 z hz
  have hz1 : 1 ≤ z := by omega
  set K : ℝ := z * 2 ^ z with hK
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ z := by exact_mod_cast hz1
    have : (1 : ℝ) ≤ 2 ^ z := one_le_pow₀ (by norm_num)
    nlinarith
  refine ⟨C6 * K, by positivity, ?_⟩
  intro X _ k _ P αref A T η ω ω' hT hη0 hη v hv
  obtain ⟨C, β, rfl⟩ := hv
  rcases isEmpty_or_nonempty (A.Pairs T) with hE | hne
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]; positivity
  obtain ⟨s0⟩ := hne
  have hΦt := A.Φtot_pos_of s0.1
  have hT0 : 0 < T := by linarith
  set L := A.clipMat η C
  set lam : ℝ := K / η ^ (z - 1) with hlam
  have hηp : 0 < η ^ (z - 1) := by positivity
  have hηp1 : η ^ (z - 1) ≤ 1 := pow_le_one₀ hη0.le (by linarith)
  have hlam1 : 1 ≤ lam := by rw [hlam, le_div_iff₀ hηp]; nlinarith
  set p : ℝ := ((z : ℝ) - 2) / ((z : ℝ) - 1)

  have hlamp : lam ^ p ≤ K / η ^ (z - 2) := by
    have hz' : (1 : ℝ) < z := by exact_mod_cast (by omega : 1 < z)
    have hz2 : (2 : ℝ) ≤ z := by exact_mod_cast hz
    have hp0 : 0 ≤ p := div_nonneg (by linarith) (by linarith)
    have hp1 : p ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    rw [hlam, Real.div_rpow (by positivity) hηp.le]
    have e : (η ^ (z - 1)) ^ p = η ^ (z - 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hη0.le, ← Real.rpow_natCast]
      congr 1
      rw [Nat.cast_sub hz1, Nat.cast_sub hz]
      simp only [p, Nat.cast_one, Nat.cast_ofNat]
      have : (z : ℝ) - 1 ≠ 0 := by linarith
      field_simp
    rw [e]
    gcongr
    calc K ^ p ≤ K ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK1 hp1
      _ = K := Real.rpow_one K
  set ℓ := assignL L β
  have hLnn : ∀ x i, 0 ≤ L x i := fun x i => clipCost_nonneg hη0 _ _ _
  have hℓ : ∀ x, 0 ≤ ℓ x := assignL_nonneg hLnn β
  set S : WSet X := A.sample T ω
  set S' : WSet X := A.sample T ω'
  set Den : ℝ := A.Φtot * (A.Φtot + wsum S ℓ + wsum S' ℓ) / (T * η ^ (z - 2))
  have hret : 0 ≤ wsum A.retained ℓ := wsum_nonneg A.retained_nonneg fun x _ => hℓ x
  have hP1 : 0 ≤ ∑ s, wsum (A.pair T ω s) ℓ :=
    Finset.sum_nonneg fun s _ => wsum_nonneg (A.pair_nonneg T ω s) fun x _ => hℓ x
  have hP2 : 0 ≤ ∑ s, wsum (A.pair T ω' s) ℓ :=
    Finset.sum_nonneg fun s _ => wsum_nonneg (A.pair_nonneg T ω' s) fun x _ => hℓ x
  have e1 := A.sum_pair_wsum T ω ℓ
  have e2 := A.sum_pair_wsum T ω' ℓ
  have hSℓ : 0 ≤ wsum S ℓ := by linarith
  have hSℓ' : 0 ≤ wsum S' ℓ := by linarith
  have hDen : 0 < Den := by positivity

  set diff : A.Pairs T → ℝ := fun s =>
    wsum (A.pair T ω s) (dualF L β) - wsum (A.pair T ω' s) (dualF L β)
  set cs : A.Pairs T → ℝ := fun s => A.Φ s.1 / A.m T s.1
  have hpair : ∀ s, diff s ^ 2 ≤ C6 * (K / η ^ (z - 2)) * cs s *
      (cs s + wsum (A.pair T ω s) ℓ + wsum (A.pair T ω' s) ℓ) := by
    intro s
    have hcs : 0 < cs s := div_pos (A.Φ_pos s.1) (A.m_pos T s)
    have hsupp : ∀ x, (x ∈ (A.pair T ω s).support ∨ x ∈ (A.pair T ω' s).support) →
        A.refc x = A.center s.1 := by
      intro x hx
      refine A.refc_spec s.1 x ?_
      rcases hx with hx | hx
      · exact A.pair_support T ω s hx
      · exact A.pair_support T ω' s hx
    have key := h96 X k (A.center s.1) C L lam β (A.pair T ω s) (A.pair T ω' s) (cs s) hlam1
      (A.pair_nonneg T ω s) (A.pair_nonneg T ω' s)
      (by rw [A.pair_mass, A.pair_mass]) (A.pair_cost T ω s) (A.pair_cost T ω' s) hcs
      (by
        intro x hx i
        have hr := hsupp x hx
        have e : L x i = clipCost η z x (A.center s.1) (C i) := by
          simp only [L, RefClustering.clipMat, hr]
        rw [e]
        obtain ⟨b1, b2, b3⟩ := clipCost_between (z := z) hη0 x (A.center s.1) (C i)
        refine ⟨b1, b2, b3.trans ?_⟩
        rw [hlam, div_mul_eq_mul_div, le_div_iff₀ hηp]
        have : dist x (A.center s.1) ^ z / η ^ (z - 1) * η ^ (z - 1) = dist x (A.center s.1) ^ z :=
          by field_simp
        nlinarith [pow_nonneg (dist_nonneg (x := x) (y := A.center s.1)) z])
    refine key.trans ?_
    have h0 : 0 ≤ cs s * (cs s + wsum (A.pair T ω s) ℓ + wsum (A.pair T ω' s) ℓ) := by
      have := wsum_nonneg (A.pair_nonneg T ω s) fun x _ => hℓ x
      have := wsum_nonneg (A.pair_nonneg T ω' s) fun x _ => hℓ x
      positivity
    calc C6 * lam ^ p * cs s * (cs s + wsum (A.pair T ω s) ℓ + wsum (A.pair T ω' s) ℓ)
        = C6 * lam ^ p * (cs s * (cs s + wsum (A.pair T ω s) ℓ + wsum (A.pair T ω' s) ℓ)) := by
          ring
      _ ≤ C6 * (K / η ^ (z - 2)) *
            (cs s * (cs s + wsum (A.pair T ω s) ℓ + wsum (A.pair T ω' s) ℓ)) := by gcongr
      _ = _ := by ring

  have hcsT : ∀ s, cs s ≤ A.Φtot / T := fun s => A.cost_div_m_le T hT0 s.1 (A.m_pos T s)
  have hsum : ∑ s, cs s * (cs s + wsum (A.pair T ω s) ℓ + wsum (A.pair T ω' s) ℓ) ≤
      A.Φtot / T * (A.Φtot + wsum S ℓ + wsum S' ℓ) := by
    have hl : ∀ s, 0 ≤ wsum (A.pair T ω s) ℓ + wsum (A.pair T ω' s) ℓ := fun s =>
      add_nonneg (wsum_nonneg (A.pair_nonneg T ω s) fun x _ => hℓ x)
        (wsum_nonneg (A.pair_nonneg T ω' s) fun x _ => hℓ x)
    have hc0 : ∀ s, 0 ≤ cs s := fun s => (div_pos (A.Φ_pos s.1) (A.m_pos T s)).le
    calc ∑ s, cs s * (cs s + wsum (A.pair T ω s) ℓ + wsum (A.pair T ω' s) ℓ)
        ≤ ∑ s, (A.Φtot / T * cs s + A.Φtot / T *
            (wsum (A.pair T ω s) ℓ + wsum (A.pair T ω' s) ℓ)) := by
          refine Finset.sum_le_sum fun s _ => ?_
          have := mul_le_mul_of_nonneg_right (hcsT s) (hc0 s)
          have := mul_le_mul_of_nonneg_right (hcsT s) (hl s)
          nlinarith
      _ = A.Φtot / T * (∑ s, cs s + (∑ s, wsum (A.pair T ω s) ℓ + ∑ s, wsum (A.pair T ω' s) ℓ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
          ring
      _ ≤ A.Φtot / T * (A.Φtot + (wsum S ℓ + wsum S' ℓ)) := by
          have hsc := A.sum_cost_div_m_le T
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring

  have hv : ∀ s, A.errVec T η ω ω' L β s ^ 2 = diff s ^ 2 / Den := by
    intro s
    have : A.errVec T η ω ω' L β s = diff s / Real.sqrt Den := rfl
    rw [this, div_pow, Real.sq_sqrt hDen.le]
  simp only [hv, ← Finset.sum_div]
  rw [div_le_iff₀ hDen]
  calc ∑ s, diff s ^ 2
      ≤ ∑ s, C6 * (K / η ^ (z - 2)) * cs s *
          (cs s + wsum (A.pair T ω s) ℓ + wsum (A.pair T ω' s) ℓ) :=
        Finset.sum_le_sum fun s _ => hpair s
    _ = C6 * (K / η ^ (z - 2)) *
          ∑ s, cs s * (cs s + wsum (A.pair T ω s) ℓ + wsum (A.pair T ω' s) ℓ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
    _ ≤ C6 * (K / η ^ (z - 2)) * (A.Φtot / T * (A.Φtot + wsum S ℓ + wsum S' ℓ)) := by
        gcongr
    _ = C6 * K * Den := by
        simp only [Den]
        have : η ^ (z - 2) ≠ 0 := by positivity
        field_simp

lemma inf'_sub_le_of_abs {ι : Type*} [Fintype ι] [Nonempty ι] {f g : ι → ℝ} {e : ℝ}
    (h : ∀ i, |f i - g i| ≤ e) :
    |univ.inf' univ_nonempty f - univ.inf' univ_nonempty g| ≤ e := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := ι)) f
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := ι)) g
  have h1 : univ.inf' univ_nonempty f ≤ f j := Finset.inf'_le _ (mem_univ j)
  have h2 : univ.inf' univ_nonempty g ≤ g i := Finset.inf'_le _ (mem_univ i)
  have hi' := abs_le.mp (h i)
  have hj' := abs_le.mp (h j)
  rw [abs_le]; constructor <;> linarith

lemma max_pow_le_two_pow {d D r : ℝ} (hd : 0 ≤ d) (hD : 0 ≤ D) (hr : 0 ≤ r) (hdD : |d - D| ≤ r)
    (z : ℕ) : max (d ^ z) (D ^ z) ≤ 2 ^ z * (min (d ^ z) (D ^ z) + r ^ z) := by
  have hm : max d D ≤ min d D + r := by
    rcases le_total d D with h | h
    · rw [max_eq_right h, min_eq_left h]; have := (abs_le.mp hdD).1; linarith
    · rw [max_eq_left h, min_eq_right h]; have := (abs_le.mp hdD).2; linarith
  have e1 : max (d ^ z) (D ^ z) = (max d D) ^ z := by
    rcases le_total d D with h | h
    · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ hd h z)]
    · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ hD h z)]
  have e2 : min (d ^ z) (D ^ z) = (min d D) ^ z := by
    rcases le_total d D with h | h
    · rw [min_eq_left h, min_eq_left (pow_le_pow_left₀ hd h z)]
    · rw [min_eq_right h, min_eq_right (pow_le_pow_left₀ hD h z)]
  rw [e1, e2]
  calc (max d D) ^ z ≤ (min d D + r) ^ z :=
        pow_le_pow_left₀ (le_max_of_le_left hd) hm z
    _ ≤ 2 ^ z * ((min d D) ^ z + r ^ z) := add_pow_le_two_pow (le_min hd hD) hr z

set_option maxHeartbeats 1000000 in

theorem clip_approx {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X}
    {αref : ℝ} (A : RefClustering k z P αref) (hz : 2 ≤ z) (T η ρ : ℝ) (ω ω' : A.Ω T)
    (cs : Fin k → X) (β : Fin k → ℝ) (Yh : X → Fin k → ℝ) (Ahc : X → Fin k → ℝ)
    (hT : 1 ≤ T) (hη0 : 0 < η) (hρ0 : 0 ≤ ρ)
    (hY : ∀ x, (∃ s, x ∈ (A.pair T ω s).support ∨ x ∈ (A.pair T ω' s).support) → ∀ i,
      dist x (cs i) ^ z ≤ Yh x i ∧ Yh x i ≤ (1 + ρ) * dist x (cs i) ^ z)
    (hA : ∀ x, (∃ s, x ∈ (A.pair T ω s).support ∨ x ∈ (A.pair T ω' s).support) → ∀ i,
      dist (A.refc x) (cs i) ^ z ≤ Ahc (A.refc x) i ∧
        Ahc (A.refc x) i ≤ (1 + ρ) * dist (A.refc x) (cs i) ^ z) :
    ∑ s, ((wsum (A.pair T ω s) (dualF (fun x i => clipI
          (Ahc (A.refc x) i - dist x (A.refc x) ^ z / η ^ (z - 1))
          (Ahc (A.refc x) i + dist x (A.refc x) ^ z / η ^ (z - 1)) (Yh x i)) β) -
        wsum (A.pair T ω' s) (dualF (fun x i => clipI
          (Ahc (A.refc x) i - dist x (A.refc x) ^ z / η ^ (z - 1))
          (Ahc (A.refc x) i + dist x (A.refc x) ^ z / η ^ (z - 1)) (Yh x i)) β)) /
        Real.sqrt (A.Φtot * (A.Φtot + wsum (A.sample T ω) (assignL (A.clipMat η cs) β) +
          wsum (A.sample T ω') (assignL (A.clipMat η cs) β)) / (T * η ^ (z - 2))) -
        A.errVec T η ω ω' (A.clipMat η cs) β s) ^ 2 ≤ 8 * 2 ^ z * ρ / η := by
  set wv : X → ℝ := fun x => dist x (A.refc x) ^ z / η ^ (z - 1) with hwv
  set Lhat : X → Fin k → ℝ := fun x i => clipI (Ahc (A.refc x) i - wv x)
    (Ahc (A.refc x) i + wv x) (Yh x i) with hLhat
  set L := A.clipMat η cs with hLdef
  set F := dualF L β
  set Fh := dualF Lhat β
  set ℓ := assignL L β
  set S := A.sample T ω
  set S' := A.sample T ω'
  set Den : ℝ := A.Φtot * (A.Φtot + wsum S ℓ + wsum S' ℓ) / (T * η ^ (z - 2))
  set rz : X → ℝ := fun x => dist x (A.refc x) ^ z with hrz
  set mA : X → ℝ := fun x => univ.inf' univ_nonempty fun i => dist (A.refc x) (cs i) ^ z + β i
  set mAh : X → ℝ := fun x => univ.inf' univ_nonempty fun i => Ahc (A.refc x) i + β i
  have hT0 : 0 < T := by linarith
  have hηz1 : 0 < η ^ (z - 1) := by positivity
  have hηz2 : 0 < η ^ (z - 2) := by positivity
  have hηe : η ^ (z - 1) = η ^ (z - 2) * η := by
    rw [← pow_succ]; congr 1; omega
  have hwv0 : ∀ x, 0 ≤ wv x := fun x => by positivity
  have hLe : ∀ x i, L x i = clipI (dist (A.refc x) (cs i) ^ z - wv x)
      (dist (A.refc x) (cs i) ^ z + wv x) (dist x (cs i) ^ z) := fun x i => rfl
  have hLnn : ∀ x i, 0 ≤ L x i := fun x i => clipCost_nonneg hη0 _ _ _
  have hℓ : ∀ x, 0 ≤ ℓ x := assignL_nonneg hLnn β
  set c2z : ℝ := (2:ℝ) ^ z with hc2z
  have hc2z0 : 0 ≤ c2z := by positivity

  have hpt : ∀ x, (∃ s, x ∈ (A.pair T ω s).support ∨ x ∈ (A.pair T ω' s).support) →
      0 ≤ Fh x - F x ∧ Fh x - F x ≤ ρ * c2z * (ℓ x + rz x) ∧
        |(Fh x - F x) - (mAh x - mA x)| ≤ 2 * wv x := by
    intro x hx
    have hLL : ∀ i, 0 ≤ Lhat x i - L x i ∧ Lhat x i - L x i ≤ ρ * c2z * (L x i + rz x) := by
      intro i
      obtain ⟨y1, y2⟩ := hY x hx i
      obtain ⟨a1, a2⟩ := hA x hx i
      set d := dist x (cs i)
      set D := dist (A.refc x) (cs i)
      have hdD : |d - D| ≤ dist x (A.refc x) := by
        rw [abs_le]; constructor
        · have := dist_triangle (A.refc x) x (cs i); rw [dist_comm (A.refc x) x] at this
          linarith
        · have := dist_triangle x (A.refc x) (cs i); linarith
      have hmx := max_pow_le_two_pow dist_nonneg dist_nonneg dist_nonneg hdD z
      have hbet := (clipI_between (A := D ^ z) (t := d ^ z) (hwv0 x))
      set e := ρ * max (d ^ z) (D ^ z)
      have hdz : ρ * d ^ z ≤ e := mul_le_mul_of_nonneg_left (le_max_left _ _) hρ0
      have hDz : ρ * D ^ z ≤ e := mul_le_mul_of_nonneg_left (le_max_right _ _) hρ0
      obtain ⟨s1, s2⟩ := clipI_shift (lo := D ^ z - wv x) (hi := D ^ z + wv x) (t := d ^ z)
        (lo' := Ahc (A.refc x) i - wv x) (hi' := Ahc (A.refc x) i + wv x) (t' := Yh x i) (e := e)
        (by linarith) (by linarith) y1 (by linarith) (by linarith) (by linarith)
      rw [hLe]
      refine ⟨s1, s2.trans ?_⟩
      have : max (d ^ z) (D ^ z) ≤ c2z * (clipI (D ^ z - wv x) (D ^ z + wv x) (d ^ z) + rz x) := by
        refine hmx.trans ?_
        rw [hc2z]
        exact mul_le_mul_of_nonneg_left (by simp only [hrz]; linarith [hbet.1]) (by positivity)
      calc e = ρ * max (d ^ z) (D ^ z) := rfl
        _ ≤ ρ * (c2z * (clipI (D ^ z - wv x) (D ^ z + wv x) (d ^ z) + rz x)) :=
            mul_le_mul_of_nonneg_left this hρ0
        _ = _ := by ring
    have h0 : 0 ≤ Fh x - F x := by
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin k))
        fun i => Lhat x i + β i
      have e1 : Fh x = Lhat x j + β j := hj
      have e2 : F x ≤ L x j + β j := dualF_le L β x j
      linarith [(hLL j).1]
    refine ⟨h0, ?_, ?_⟩
    · obtain ⟨i, hi, hℓi⟩ := exists_assignL L β x
      have e1 : Fh x ≤ Lhat x i + β i := dualF_le Lhat β x i
      have e2 : L x i + β i = F x := mem_tight.mp hi
      have := (hLL i).2
      have h3 : ℓ x = L x i := hℓi
      rw [h3]; linarith
    · have hF : |F x - mA x| ≤ wv x := by
        refine inf'_sub_le_of_abs fun i => ?_
        have := (clipI_between (A := dist (A.refc x) (cs i) ^ z) (t := dist x (cs i) ^ z)
          (hwv0 x)).2.2
        have e : L x i + β i - (dist (A.refc x) (cs i) ^ z + β i) =
            L x i - dist (A.refc x) (cs i) ^ z := by ring
        rw [e, hLe]; exact this
      have hFh : |Fh x - mAh x| ≤ wv x := by
        refine inf'_sub_le_of_abs fun i => ?_
        have := (clipI_between (A := Ahc (A.refc x) i) (t := Yh x i) (hwv0 x)).2.2
        have e : Lhat x i + β i - (Ahc (A.refc x) i + β i) = Lhat x i - Ahc (A.refc x) i := by
          ring
        rw [e]; exact this
      have e : (Fh x - F x) - (mAh x - mA x) = (Fh x - mAh x) - (F x - mA x) := by ring
      rw [e]
      calc |(Fh x - mAh x) - (F x - mA x)| ≤ |Fh x - mAh x| + |F x - mA x| := abs_sub _ _
        _ ≤ 2 * wv x := by linarith
  rcases isEmpty_or_nonempty (A.Pairs T) with hE | hne
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]; positivity
  obtain ⟨s0⟩ := hne
  have hΦt := A.Φtot_pos_of s0.1
  have hret : 0 ≤ wsum A.retained ℓ := wsum_nonneg A.retained_nonneg fun x _ => hℓ x
  have e1 := A.sum_pair_wsum T ω ℓ
  have e2 := A.sum_pair_wsum T ω' ℓ
  have hP1 : 0 ≤ ∑ s, wsum (A.pair T ω s) ℓ :=
    Finset.sum_nonneg fun s _ => wsum_nonneg (A.pair_nonneg T ω s) fun x _ => hℓ x
  have hP2 : 0 ≤ ∑ s, wsum (A.pair T ω' s) ℓ :=
    Finset.sum_nonneg fun s _ => wsum_nonneg (A.pair_nonneg T ω' s) fun x _ => hℓ x
  have hSℓ : 0 ≤ wsum S ℓ := by linarith
  have hSℓ' : 0 ≤ wsum S' ℓ := by linarith
  have hDen : 0 < Den := by positivity
  set cs' : A.Pairs T → ℝ := fun s => A.Φ s.1 / A.m T s.1
  set ls : A.Pairs T → ℝ := fun s => wsum (A.pair T ω s) ℓ + wsum (A.pair T ω' s) ℓ
  have hc0 : ∀ s, 0 ≤ cs' s := fun s => (div_pos (A.Φ_pos s.1) (A.m_pos T s)).le
  have hcT : ∀ s, cs' s ≤ A.Φtot / T := fun s => A.cost_div_m_le T hT0 s.1 (A.m_pos T s)
  have hls : ∀ s, 0 ≤ ls s := fun s =>
    add_nonneg (wsum_nonneg (A.pair_nonneg T ω s) fun x _ => hℓ x)
      (wsum_nonneg (A.pair_nonneg T ω' s) fun x _ => hℓ x)
  have hsumc : ∑ s, cs' s ≤ A.Φtot := A.sum_cost_div_m_le T
  have hsuml : ∑ s, ls s = wsum S ℓ + wsum S' ℓ - 2 * wsum A.retained ℓ := by
    simp only [ls]; rw [Finset.sum_add_distrib, e1, e2]; ring

  have side : ∀ (w : A.Ω T) s, (∀ x ∈ (A.pair T w s).support,
      ∃ s', x ∈ (A.pair T ω s').support ∨ x ∈ (A.pair T ω' s').support) →
      0 ≤ wsum (A.pair T w s) (fun x => Fh x - F x) ∧
        wsum (A.pair T w s) (fun x => Fh x - F x) ≤
          ρ * c2z * (wsum (A.pair T w s) ℓ + cs' s) ∧
        |wsum (A.pair T w s) (fun x => (Fh x - F x) - (mAh x - mA x))| ≤
          2 * (cs' s / η ^ (z - 1)) := by
    intro w s hw
    have hR := A.pair_nonneg T w s
    have hrc : wsum (A.pair T w s) rz = cs' s := by
      show wsum (A.pair T w s) rz = A.Φ s.1 / A.m T s.1
      rw [← A.pair_cost T w s]
      exact wsum_congr_supp fun x hx => by
        simp only [rz, A.refc_spec s.1 x (A.pair_support T w s hx)]
    refine ⟨wsum_nonneg hR fun x hx => (hpt x (hw x hx)).1, ?_, ?_⟩
    · calc wsum (A.pair T w s) (fun x => Fh x - F x)
          ≤ wsum (A.pair T w s) (fun x => ρ * c2z * (ℓ x + rz x)) :=
            wsum_mono hR fun x hx => (hpt x (hw x hx)).2.1
        _ = ρ * c2z * (wsum (A.pair T w s) ℓ + cs' s) := by
            rw [wsum_fsmul, wsum_fadd, hrc]
    · have hb : ∀ x ∈ (A.pair T w s).support,
          |(Fh x - F x) - (mAh x - mA x)| ≤ 2 * wv x := fun x hx => (hpt x (hw x hx)).2.2
      have hab : |wsum (A.pair T w s) (fun x => (Fh x - F x) - (mAh x - mA x))| ≤
          wsum (A.pair T w s) (fun x => 2 * wv x) := by
        rw [abs_le]; constructor
        · have := wsum_mono hR (f := fun x => -(2 * wv x))
            (g := fun x => (Fh x - F x) - (mAh x - mA x)) fun x hx => (abs_le.mp (hb x hx)).1
          have e : wsum (A.pair T w s) (fun x => -(2 * wv x)) =
              -wsum (A.pair T w s) (fun x => 2 * wv x) := by
            unfold wsum; rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun x _ => by ring
          linarith
        · exact wsum_mono hR fun x hx => (abs_le.mp (hb x hx)).2
      refine hab.trans (le_of_eq ?_)
      have e : (fun x => 2 * wv x) = fun x => (2 / η ^ (z - 1)) * rz x := by
        funext x; simp only [wv, rz]; ring
      rw [e, wsum_fsmul, hrc]; ring
  have hEs : ∀ s, ((wsum (A.pair T ω s) Fh - wsum (A.pair T ω' s) Fh) -
      (wsum (A.pair T ω s) F - wsum (A.pair T ω' s) F)) ^ 2 ≤
        4 * (cs' s / η ^ (z - 1)) * (ρ * c2z * (2 * cs' s + ls s)) := by
    intro s
    obtain ⟨a0, a1, a2⟩ := side ω s fun x hx => ⟨s, Or.inl hx⟩
    obtain ⟨b0, b1, b2⟩ := side ω' s fun x hx => ⟨s, Or.inr hx⟩
    set E := (wsum (A.pair T ω s) Fh - wsum (A.pair T ω' s) Fh) -
      (wsum (A.pair T ω s) F - wsum (A.pair T ω' s) F)
    have eE : E = wsum (A.pair T ω s) (fun x => Fh x - F x) -
        wsum (A.pair T ω' s) (fun x => Fh x - F x) := by
      simp only [E]; rw [wsum_fsub, wsum_fsub]; ring

    have hcan : wsum (A.pair T ω s) (fun x => mAh x - mA x) =
        wsum (A.pair T ω' s) (fun x => mAh x - mA x) := by
      have hconst : ∀ (w : A.Ω T), wsum (A.pair T w s) (fun x => mAh x - mA x) =
          ((univ.inf' univ_nonempty fun i => Ahc (A.center s.1) i + β i) -
            (univ.inf' univ_nonempty fun i => dist (A.center s.1) (cs i) ^ z + β i)) *
              mass (A.pair T w s) := by
        intro w
        rw [← wsum_const]
        refine wsum_congr_supp fun x hx => ?_
        have hr := A.refc_spec s.1 x (A.pair_support T w s hx)
        simp only [mAh, mA, hr]
      rw [hconst ω, hconst ω', A.pair_mass, A.pair_mass]
    have eE2 : E = wsum (A.pair T ω s) (fun x => (Fh x - F x) - (mAh x - mA x)) -
        wsum (A.pair T ω' s) (fun x => (Fh x - F x) - (mAh x - mA x)) := by
      have f1 := wsum_fsub (A.pair T ω s) (fun x => Fh x - F x) (fun x => mAh x - mA x)
      have f2 := wsum_fsub (A.pair T ω' s) (fun x => Fh x - F x) (fun x => mAh x - mA x)
      try simp only at f1 f2
      rw [eE, f1, f2, hcan]; ring
    have hE1 : |E| ≤ 4 * (cs' s / η ^ (z - 1)) := by
      rw [eE2]
      calc _ ≤ |wsum (A.pair T ω s) (fun x => (Fh x - F x) - (mAh x - mA x))| +
            |wsum (A.pair T ω' s) (fun x => (Fh x - F x) - (mAh x - mA x))| := abs_sub _ _
        _ ≤ 4 * (cs' s / η ^ (z - 1)) := by linarith
    have hE2 : |E| ≤ ρ * c2z * (2 * cs' s + ls s) := by
      rw [eE, abs_le]; simp only [ls]; constructor <;> nlinarith only [a0, a1, b0, b1]
    rw [← sq_abs, sq]
    have hc0s := hc0 s
    exact mul_le_mul hE1 hE2 (abs_nonneg _) (by positivity)
  have hsumE : ∑ s, ((wsum (A.pair T ω s) Fh - wsum (A.pair T ω' s) Fh) -
      (wsum (A.pair T ω s) F - wsum (A.pair T ω' s) F)) ^ 2 ≤ 8 * c2z * ρ / η * Den := by
    have hb : ∀ s, 4 * (cs' s / η ^ (z - 1)) * (ρ * c2z * (2 * cs' s + ls s)) ≤
        4 * ρ * c2z / η ^ (z - 1) * (A.Φtot / T) * (2 * cs' s + ls s) := by
      intro s
      have h1 := mul_le_mul_of_nonneg_right (hcT s) (by linarith [hc0 s, hls s] :
        (0:ℝ) ≤ 2 * cs' s + ls s)
      have h2 : 0 ≤ 4 * ρ * c2z / η ^ (z - 1) := by positivity
      have := mul_le_mul_of_nonneg_left h1 h2
      calc 4 * (cs' s / η ^ (z - 1)) * (ρ * c2z * (2 * cs' s + ls s))
          = 4 * ρ * c2z / η ^ (z - 1) * (cs' s * (2 * cs' s + ls s)) := by ring
        _ ≤ 4 * ρ * c2z / η ^ (z - 1) * (A.Φtot / T * (2 * cs' s + ls s)) := this
        _ = _ := by ring
    calc _ ≤ ∑ s, 4 * ρ * c2z / η ^ (z - 1) * (A.Φtot / T) * (2 * cs' s + ls s) :=
          Finset.sum_le_sum fun s _ => (hEs s).trans (hb s)
      _ = 4 * ρ * c2z / η ^ (z - 1) * (A.Φtot / T) * (2 * ∑ s, cs' s + ∑ s, ls s) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 4 * ρ * c2z / η ^ (z - 1) * (A.Φtot / T) * (2 * (A.Φtot + wsum S ℓ + wsum S' ℓ)) :=
          mul_le_mul_of_nonneg_left (by rw [hsuml]; linarith) (by positivity)
      _ = 8 * c2z * ρ / η * Den := by
          simp only [Den]
          rw [hηe]
          field_simp
          ring
  have hsq : ∀ y : ℝ, (y / Real.sqrt Den) ^ 2 = y ^ 2 / Den := fun y => by
    rw [div_pow, Real.sq_sqrt hDen.le]
  have hv : ∀ s, A.errVec T η ω ω' L β s =
      (wsum (A.pair T ω s) F - wsum (A.pair T ω' s) F) / Real.sqrt Den := fun s => rfl
  calc _ = (∑ s, ((wsum (A.pair T ω s) Fh - wsum (A.pair T ω' s) Fh) -
        (wsum (A.pair T ω s) F - wsum (A.pair T ω' s) F)) ^ 2) / Den := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hv, div_sub_div_same, hsq]
    _ ≤ 8 * 2 ^ z * ρ / η := by rw [div_le_iff₀ hDen]; exact hsumE

namespace C95

def pick (s : Fin 6 → Fin 6 → SignType) : Fin 6 :=
  let tY : Fin 6 := if s 0 1 ≠ -1 then 0 else 1
  let lo : Fin 6 := if s 2 4 ≠ -1 then 2 else 4
  let hi : Fin 6 := if s 2 4 ≠ -1 then 3 else 5
  let t1 : Fin 6 := if s tY hi ≠ 1 then tY else hi
  if s t1 lo ≠ -1 then t1 else lo

def six (B U bx ba w : ℝ) : Fin 6 → ℝ :=
  ![B + U, B + bx, B + (U - w), B + (U + w), B + (ba - w), B + (ba + w)]

lemma pick_val (B U bx ba w : ℝ) (hw : 0 ≤ w) :
    six B U bx ba w (pick fun t t' => SignType.sign (six B U bx ba w t - six B U bx ba w t')) =
      B + clipI (max U ba - w) (max U ba + w) (max U bx) := by
  have sn : ∀ a b : ℝ, SignType.sign (a - b) ≠ -1 ↔ b ≤ a := fun a b => by
    rw [Ne, sign_eq_neg_one_iff, not_lt, sub_nonneg]
  have sp : ∀ a b : ℝ, SignType.sign (a - b) ≠ 1 ↔ a ≤ b := fun a b => by
    rw [Ne, sign_eq_one_iff, not_lt, sub_nonpos]
  unfold six pick clipI
  simp only [sn, sp]
  by_cases c1 : B + bx ≤ B + U <;> by_cases c2 : B + (ba - w) ≤ B + (U - w) <;>
    simp [c1, c2] <;> split_ifs <;> simp_all [max_def, min_def] <;> split_ifs <;> linarith

variable {k : ℕ} {ιM : Type*}

abbrev Par (k : ℕ) := Fin k ⊕ Fin k

noncomputable def prj (p : Par k) : (Par k → ℝ) →ᵃ[ℝ] ℝ :=
  (LinearMap.proj (R := ℝ) (φ := fun _ : Par k => ℝ) p).toAffineMap

@[simp] lemma prj_apply (p : Par k) (θ : Par k → ℝ) : prj p θ = θ p := rfl

noncomputable def gAff (bx ba : Fin k → ιM → ℝ) (wv : ιM → ℝ) (x : ιM) (c : Fin k × Fin 6) :
    (Par k → ℝ) →ᵃ[ℝ] ℝ :=
  prj (Sum.inr c.1) + AffineMap.const ℝ _
      ((![0, bx c.1 x, -wv x, wv x, ba c.1 x - wv x, ba c.1 x + wv x] : Fin 6 → ℝ) c.2) +
    (if c.2 = 0 ∨ c.2 = 2 ∨ c.2 = 3 then prj (Sum.inl c.1) else 0)

lemma gAff_eq (bx ba : Fin k → ιM → ℝ) (wv : ιM → ℝ) (x : ιM) (i : Fin k) (t : Fin 6)
    (θ : Par k → ℝ) :
    gAff bx ba wv x (i, t) θ = six (θ (Sum.inr i)) (θ (Sum.inl i)) (bx i x) (ba i x) (wv x) t := by
  fin_cases t <;> simp [gAff, six] <;> ring

abbrev Tst (k : ℕ) (ιM : Type*) := ιM × (Fin k × Fin 6) × (Fin k × Fin 6)

noncomputable def tests (bx ba : Fin k → ιM → ℝ) (wv : ιM → ℝ) :
    Tst k ιM → (Par k → ℝ) →ᵃ[ℝ] ℝ :=
  fun p => gAff bx ba wv p.1 p.2.1 - gAff bx ba wv p.1 p.2.2

def cand (σ : Tst k ιM → SignType) (x : ιM) (i : Fin k) : Fin 6 :=
  pick fun t t' => σ (x, (i, t), (i, t'))

open Classical in
noncomputable def sel [NeZero k] (σ : Tst k ιM → SignType) (x : ιM) : Fin k × Fin 6 :=
  let i0 : Fin k := if h : ∃ i0, ∀ i, σ (x, (i, cand σ x i), (i0, cand σ x i0)) ≠ -1
    then h.choose else 0
  (i0, cand σ x i0)

noncomputable def cval (bx ba : Fin k → ιM → ℝ) (wv : ιM → ℝ) (θ : Par k → ℝ) (x : ιM)
    (i : Fin k) : ℝ :=
  clipI (max (θ (Sum.inl i)) (ba i x) - wv x) (max (θ (Sum.inl i)) (ba i x) + wv x)
    (max (θ (Sum.inl i)) (bx i x)) + θ (Sum.inr i)

lemma cand_val (bx ba : Fin k → ιM → ℝ) (wv : ιM → ℝ) (hw : ∀ x, 0 ≤ wv x) (θ : Par k → ℝ)
    (x : ιM) (i : Fin k) :
    gAff bx ba wv x (i, cand (fun h => SignType.sign (tests bx ba wv h θ)) x i) θ =
      cval bx ba wv θ x i := by
  have hc : cand (fun h => SignType.sign (tests bx ba wv h θ)) x i =
      pick fun t t' => SignType.sign
        (six (θ (Sum.inr i)) (θ (Sum.inl i)) (bx i x) (ba i x) (wv x) t -
          six (θ (Sum.inr i)) (θ (Sum.inl i)) (bx i x) (ba i x) (wv x) t') := by
    unfold cand
    congr 1; funext t t'
    simp only [tests, AffineMap.coe_sub, Pi.sub_apply, gAff_eq]
  rw [hc, gAff_eq, pick_val _ _ _ _ _ (hw x), cval]; ring

lemma sel_val [NeZero k] (bx ba : Fin k → ιM → ℝ) (wv : ιM → ℝ) (hw : ∀ x, 0 ≤ wv x)
    (θ : Par k → ℝ) (x : ιM) :
    gAff bx ba wv x (sel (fun h => SignType.sign (tests bx ba wv h θ)) x) θ =
      univ.inf' univ_nonempty fun i => cval bx ba wv θ x i := by
  classical
  set σ := fun h => SignType.sign (tests bx ba wv h θ)
  set mv := fun i => cval bx ba wv θ x i
  have key : ∀ i i0, σ (x, (i, cand σ x i), (i0, cand σ x i0)) ≠ -1 ↔ mv i0 ≤ mv i := by
    intro i i0
    have h1 := cand_val bx ba wv hw θ x i
    have h0 := cand_val bx ba wv hw θ x i0
    simp only [σ, tests, AffineMap.coe_sub, Pi.sub_apply, L72.sign_ne_neg_one] at h1 h0 ⊢
    rw [h1, h0, sub_nonneg]
  have hex : ∃ i0, ∀ i, σ (x, (i, cand σ x i), (i0, cand σ x i0)) ≠ -1 := by
    obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image univ mv univ_nonempty
    exact ⟨i0, fun i => (key i i0).mpr (hi0 i (mem_univ i))⟩
  unfold sel
  simp only [dif_pos hex]
  rw [cand_val bx ba wv hw]
  have hc := hex.choose_spec
  exact le_antisymm (Finset.le_inf' _ _ fun i _ => (key i _).mp (hc i))
    (Finset.inf'_le _ (mem_univ _))

end C95

lemma one_add_pow_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (z : ℕ) :
    (1 + t) ^ z ≤ 1 + z * 2 ^ z * t := by
  rcases Nat.eq_zero_or_pos z with rfl | hz
  · simp
  have key := abs_pow_sub_pow_le (1 + t) 1 z
  have hp1 : (1:ℝ) ≤ (1 + t) ^ z := one_le_pow₀ (by linarith)
  have hp0 : (0:ℝ) ≤ (1 + t) ^ z - 1 := by linarith
  have ht1' : (0:ℝ) ≤ 1 + t := by linarith
  rw [one_pow, abs_of_nonneg hp0, show (1 + t) - 1 = t by ring, abs_of_nonneg ht0,
    abs_of_nonneg ht1', abs_one, max_eq_left (by linarith)] at key
  have h1 : (1 + t) ^ (z - 1) ≤ 2 ^ (z - 1) := pow_le_pow_left₀ (by linarith) (by linarith) _
  have h2 : (2:ℝ) ^ (z - 1) ≤ 2 ^ z := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : t * z * (1 + t) ^ (z - 1) ≤ t * z * 2 ^ z :=
    mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
  nlinarith only [key, h3]

lemma max_pow_eq {u b : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ b) (z : ℕ) :
    max (u ^ z) (b ^ z) = (max u b) ^ z := by
  rcases le_total u b with h | h
  · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ hu h z)]
  · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ hb h z)]

set_option maxHeartbeats 4000000 in

theorem clip_cover (z : ℕ) (hz : 2 ≤ z) :
    ∃ Cc : ℝ, 0 < Cc ∧ ∀ (X : Type) [PseudoMetricSpace X] (k : ℕ) [NeZero k] (P : WSet X)
      (αref : ℝ) (A : RefClustering k z P αref) (Qd : ℝ), 1 ≤ Qd →
      (∀ (S : Finset X) (ρ : ℝ), 0 < ρ → ρ < 1 / 2 → ∃ 𝓑 : Finset (X → ℝ),
        (∀ b ∈ 𝓑, ∀ x, 0 ≤ b x) ∧ Real.log 𝓑.card ≤ Qd * Real.log (2 * (S.card + 1) / ρ) ∧
        ∀ c : X, ∃ b ∈ 𝓑, ∃ u : ℝ, 0 ≤ u ∧ ∀ x ∈ S,
          dist x c ≤ max u (b x) ∧ max u (b x) ≤ (1 + ρ) * dist x c) →
      ∀ (T η : ℝ) (ω ω' : A.Ω T) (α : ℝ), 1 ≤ T → 0 < α → α ≤ 1 → 0 < η → η < 1 / 2 →
      ∃ 𝒩, IsNet (A.gVecs T η (A.clipMat η) ω ω') α 𝒩 ∧
        Real.log 𝒩.card ≤ Cc * Qd * k * plog ((T + k) * k / (α * η)) := by
  obtain ⟨C93, hC93, h93⟩ := lemma_9_3_clip z hz
  set R : ℝ := 2 + 2 * C93 with hR
  have hR0 : 0 ≤ R := by positivity
  set cW : ℝ := 1057 * (1 + 2 * R) with hcW
  have hcW1 : 1 ≤ cW := by rw [hcW]; nlinarith only [hR0]
  have hzr : (2:ℝ) ≤ z := by exact_mod_cast hz
  set cB : ℝ := 768 * z * 4 ^ z with hcB
  have hcB1 : 1 ≤ cB := by
    have : (1:ℝ) ≤ 4 ^ z := one_le_pow₀ (by norm_num)
    rw [hcB]; nlinarith only [this, hzr]
  refine ⟨(cB + 2) + 27 * (cW + 3), by positivity, ?_⟩
  intro X _ k _ P αref A Qd hQd hprov T η ω ω' α hT hα0 hα1 hη0 hη
  classical
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hT0 : 0 < T := by linarith
  set S : Finset X := A.pairPts T ω ω' with hS
  have hmemS : ∀ x, (∃ s, x ∈ (A.pair T ω s).support ∨ x ∈ (A.pair T ω' s).support) → x ∈ S :=
    A.mem_pairPts T ω ω'
  have hSω : ∀ s, (A.pair T ω s).support ⊆ S := fun s x hx => hmemS x ⟨s, Or.inl hx⟩
  have hSω' : ∀ s, (A.pair T ω' s).support ⊆ S := fun s x hx => hmemS x ⟨s, Or.inr hx⟩
  have hPcard := A.card_pairs_le T (by linarith)
  have hScard : (S.card : ℝ) ≤ 4 * (T + k) := A.pairPts_card T ω ω' (by linarith)
  have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  set Sc : Finset X := S ∪ univ.image A.center with hSc
  have hSccard : (Sc.card : ℝ) ≤ 5 * (T + k) := by
    have h1 : Sc.card ≤ S.card + (univ.image A.center).card := card_union_le _ _
    have h2 : (univ.image A.center).card ≤ A.κ := card_image_le.trans (by simp)
    have h3 : (A.κ : ℝ) ≤ k := by exact_mod_cast A.hκ
    have : (Sc.card : ℝ) ≤ S.card + A.κ := by exact_mod_cast h1.trans (Nat.add_le_add_left h2 _)
    linarith

  have hjex : ∀ x, (∃ s, x ∈ (A.pair T ω s).support ∨ x ∈ (A.pair T ω' s).support) →
      A.refc x ∈ Sc := by
    intro x ⟨s, hs⟩
    have hxp : x ∈ (A.part s.1).support := by
      rcases hs with h | h
      · exact A.pair_support T ω s h
      · exact A.pair_support T ω' s h
    rw [A.refc_spec s.1 x hxp]
    exact mem_union_right _ (mem_image_of_mem _ (mem_univ _))

  set ρ : ℝ := α ^ 2 * η / (64 * 2 ^ z) with hρ
  have hρ0 : 0 < ρ := by positivity
  set ρd : ℝ := ρ / (z * 2 ^ z) with hρd
  have hρd0 : 0 < ρd := by positivity
  have hρ1 : ρ ≤ 1 / 128 := by
    rw [hρ, div_le_iff₀ (by positivity)]
    have : α ^ 2 ≤ 1 := by nlinarith
    have : (1:ℝ) ≤ 2 ^ z := one_le_pow₀ (by norm_num)
    nlinarith
  have h2z1 : (1:ℝ) ≤ 2 ^ z := one_le_pow₀ (by norm_num)
  have hz2z : (1:ℝ) ≤ z * 2 ^ z := by nlinarith only [h2z1, hzr]
  have hρd1 : ρd ≤ ρ := div_le_self hρ0.le hz2z
  have hρd2 : ρd < 1 / 2 := by linarith
  have hρdz : (1 + ρd) ^ z ≤ 1 + ρ := by
    have := one_add_pow_le hρd0.le (by linarith) z
    have e : (z:ℝ) * 2 ^ z * ρd = ρ := by rw [hρd]; field_simp
    linarith
  obtain ⟨𝓑, h𝓑nn, h𝓑log, h𝓑⟩ := hprov Sc ρd hρd0 hρd2

  let Λ : ({x // x ∈ S} → ℝ) →ₗ[ℝ] (A.Pairs T → ℝ) :=
    Matrix.mulVecLin (fun s (x : {x // x ∈ S}) => A.pair T ω s x - A.pair T ω' s x)
  have hΛ : ∀ (f : X → ℝ) s, Λ (fun x => f x) s =
      wsum (A.pair T ω s) f - wsum (A.pair T ω' s) f := by
    intro f s
    rw [wsum_eq_sum_of_subset _ f (hSω s), wsum_eq_sum_of_subset _ f (hSω' s),
      ← Finset.sum_sub_distrib]
    simp only [Λ, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    rw [← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun x _ => by ring
  set wvv : {x // x ∈ S} → ℝ := fun x => dist x.1 (A.refc x.1) ^ z / η ^ (z - 1) with hwvv
  have hwvv0 : ∀ x, 0 ≤ wvv x := fun x => by positivity
  let bxv : (Fin k → 𝓑) → Fin k → {x // x ∈ S} → ℝ := fun bv i x => (bv i).1 x.1 ^ z
  let bav : (Fin k → 𝓑) → Fin k → {x // x ∈ S} → ℝ := fun bv i x => (bv i).1 (A.refc x.1) ^ z
  choose 𝒩b h𝒩b using fun bv : Fin k → 𝓑 =>
    lemma_6_5_gen (ιp := C95.Par k) (C95.gAff (bxv bv) (bav bv) wvv)
      (C95.tests (bxv bv) (bav bv) wvv) C95.sel Λ none R (α / 2) (by positivity) hR0
  refine ⟨univ.biUnion 𝒩b, ?_, ?_⟩
  · rintro v ⟨C, β, rfl⟩
    choose bsel hbsel usel husel using fun i => h𝓑 (C i)
    let bv : Fin k → 𝓑 := fun i => ⟨bsel i, hbsel i⟩
    set Yh : X → Fin k → ℝ := fun x i => max (usel i) (bsel i x) ^ z with hYh
    set Ahc : X → Fin k → ℝ := fun a i => max (usel i) (bsel i a) ^ z with hAhc
    have hest : ∀ y ∈ Sc, ∀ i, dist y (C i) ^ z ≤ max (usel i) (bsel i y) ^ z ∧
        max (usel i) (bsel i y) ^ z ≤ (1 + ρ) * dist y (C i) ^ z := by
      intro y hy i
      obtain ⟨l1, l2⟩ := (husel i).2 y hy
      refine ⟨pow_le_pow_left₀ dist_nonneg l1 z, ?_⟩
      calc max (usel i) (bsel i y) ^ z ≤ ((1 + ρd) * dist y (C i)) ^ z :=
            pow_le_pow_left₀ (le_trans dist_nonneg l1) l2 z
        _ = (1 + ρd) ^ z * dist y (C i) ^ z := mul_pow _ _ _
        _ ≤ (1 + ρ) * dist y (C i) ^ z :=
            mul_le_mul_of_nonneg_right hρdz (by positivity)
    have h97 := clip_approx A hz T η ρ ω ω' C β Yh Ahc hT hη0 hρ0.le
      (fun x hx i => hest x (mem_union_left _ (hmemS x hx)) i)
      (fun x hx i => hest (A.refc x) (hjex x hx) i)
    set Den : ℝ := A.Φtot * (A.Φtot + wsum (A.sample T ω) (assignL (A.clipMat η C) β) +
      wsum (A.sample T ω') (assignL (A.clipMat η C) β)) / (T * η ^ (z - 2)) with hDen
    set Lhat : X → Fin k → ℝ := fun x i => clipI
      (Ahc (A.refc x) i - dist x (A.refc x) ^ z / η ^ (z - 1))
      (Ahc (A.refc x) i + dist x (A.refc x) ^ z / η ^ (z - 1)) (Yh x i) with hLhat
    let vt : A.Pairs T → ℝ := fun s => (wsum (A.pair T ω s) (dualF Lhat β) -
      wsum (A.pair T ω' s) (dualF Lhat β)) / Real.sqrt Den
    set wv := A.errVec T η ω ω' (A.clipMat η C) β
    have h97' : ∑ s, (vt s - wv s) ^ 2 ≤ α ^ 2 / 8 := by
      refine h97.trans (le_of_eq ?_)
      rw [hρ]; field_simp; ring
    have hv93 : ∑ s, wv s ^ 2 ≤ C93 := h93 X k P αref A T η ω ω' hT hη0 hη _ ⟨C, β, rfl⟩
    have hvt2 : ∑ s, vt s ^ 2 ≤ R ^ 2 := A94.sum_sq_bound wv vt hα1 hα0 hC93.le h97' hv93
    let θ : C95.Par k → ℝ := Sum.elim (fun i => usel i ^ z) β
    have hsel : (fun x : {x // x ∈ S} => C95.gAff (bxv bv) (bav bv) wvv x
        (C95.sel (fun h => SignType.sign (C95.tests (bxv bv) (bav bv) wvv h θ)) x) θ) =
          fun x : {x // x ∈ S} => dualF Lhat β x := by
      funext x
      rw [C95.sel_val _ _ _ hwvv0]
      unfold dualF
      congr 1; funext i
      have hu := (husel i).1
      have hb := h𝓑nn _ (hbsel i)
      simp only [C95.cval, θ, Sum.elim_inl, Sum.elim_inr, bxv, bav, bv, Lhat, Yh, Ahc, wvv,
        max_pow_eq hu (hb _)]
    obtain ⟨u, hu, hvu⟩ := (h𝒩b bv).1 vt ⟨hvt2, θ, (Real.sqrt Den)⁻¹, by
      funext s
      show vt s = (Real.sqrt Den)⁻¹ * Λ (fun x => C95.gAff (bxv bv) (bav bv) wvv x
        (C95.sel (fun h => SignType.sign (C95.tests (bxv bv) (bav bv) wvv h θ)) x) θ) s
      rw [hsel, hΛ (dualF Lhat β) s]
      exact div_eq_inv_mul _ _⟩
    exact ⟨u, Finset.mem_biUnion.mpr ⟨bv, mem_univ _, hu⟩, A94.sum_sq_triangle wv u vt h97' hvu⟩
  ·
    set Y : ℝ := (T + k) * k / (α * η) with hY
    have hαη : 0 < α * η := by positivity
    have hαη1 : α * η ≤ 1 / 2 := by nlinarith
    have hY4 : 4 ≤ Y := by
      rw [hY, le_div_iff₀ hαη]; nlinarith only [hαη1, hT, hk1]
    have hPl : 1 ≤ plog Y := by
      have : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith)
    set cp : ℝ := (Fintype.card (C95.Par k) : ℝ) with hcp
    set cH : ℝ := (Fintype.card (C95.Tst k {x // x ∈ S}) : ℝ) with hcH
    set cM : ℝ := (Fintype.card {x // x ∈ S} : ℝ) with hcM
    set cJ : ℝ := (Fintype.card (A.Pairs T) : ℝ) with hcJ
    set cK : ℝ := (Fintype.card (Fin k × Fin 6) : ℝ) with hcK
    set BN : ℝ := 9 * (cp + 1) * Real.log ((cH + cM + cJ + 2) * (cK + 1) * (1 + R / (α / 2)))
      with hBNdef
    have hBN : ∀ bv, Real.log (𝒩b bv).card ≤ BN := fun bv => (h𝒩b bv).2
    have ecp : cp = 2 * k := by
      simp only [hcp, Fintype.card_sum, Fintype.card_fin]; push_cast; ring
    have ecH : cH = S.card * ((k * 6) * (k * 6)) := by
      simp only [hcH, C95.Tst, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
      push_cast; ring
    have ecM : cM = S.card := by simp only [hcM, Fintype.card_coe]
    have ecK : cK = k * 6 := by
      simp only [hcK, Fintype.card_prod, Fintype.card_fin]; push_cast; ring

    have hW : (cH + cM + cJ + 2) * (cK + 1) * (1 + R / (α / 2)) ≤ cW * Y ^ 3 := by
      rw [ecH, ecM, ecK]
      have h1 : (S.card : ℝ) * ((k * 6) * (k * 6)) + S.card + cJ + 2 ≤ 151 * k ^ 2 * (T + k) := by
        have hk2 : (1:ℝ) ≤ k ^ 2 := one_le_pow₀ hk1
        have : (S.card : ℝ) * ((k * 6) * (k * 6)) ≤ 4 * (T + k) * (36 * k ^ 2) := by
          have e : ((k:ℝ) * 6) * (k * 6) = 36 * k ^ 2 := by ring
          rw [e]; exact mul_le_mul_of_nonneg_right hScard (by positivity)
        have h2 : 7 * (T + k) ≤ 7 * (T + k) * k ^ 2 := le_mul_of_one_le_right (by positivity) hk2
        nlinarith only [this, hScard, hPcard, h2, hT, hk1]
      have h2 : (k:ℝ) * 6 + 1 ≤ 7 * k := by linarith
      have h3 : 1 + R / (α / 2) ≤ (1 + 2 * R) / α := by
        rw [div_div_eq_mul_div, le_div_iff₀ hα0]
        have : R * 2 / α * α = 2 * R := by field_simp
        nlinarith only [this, hα1, hR0]
      have h4 : (k:ℝ) ^ 3 * (T + k) / α ≤ Y ^ 3 := by
        rw [hY, div_pow, le_div_iff₀ (by positivity)]
        have hTk : 1 ≤ T + k := by linarith
        have e1 : (k:ℝ) ^ 3 * (T + k) / α * (α * η) ^ 3 = k ^ 3 * (T + k) * α ^ 2 * η ^ 3 := by
          field_simp
        rw [e1]
        have ha2 : α ^ 2 ≤ 1 := by nlinarith
        have hη3 : η ^ 3 ≤ 1 := pow_le_one₀ hη0.le (by linarith)
        have hTk3 : T + k ≤ (T + k) ^ 3 := le_self_pow₀ hTk (by norm_num)
        have : (k:ℝ) ^ 3 * (T + k) * α ^ 2 * η ^ 3 ≤ k ^ 3 * (T + k) * 1 * 1 := by
          have h0 : 0 ≤ (k:ℝ) ^ 3 * (T + k) := by positivity
          have := mul_le_mul ha2 hη3 (by positivity) (by norm_num)
          nlinarith only [this, h0, ha2, hη3]
        have e2 : ((T + k) * k) ^ 3 = (T + k) ^ 3 * k ^ 3 := by ring
        rw [e2]; nlinarith only [this, hTk3, pow_nonneg (by linarith : (0:ℝ) ≤ k) 3]
      have hpos1 : 0 ≤ (S.card : ℝ) * ((k * 6) * (k * 6)) + S.card + cJ + 2 := by positivity
      calc ((S.card : ℝ) * ((k * 6) * (k * 6)) + S.card + cJ + 2) * (k * 6 + 1) *
            (1 + R / (α / 2))
          ≤ (151 * k ^ 2 * (T + k)) * (7 * k) * ((1 + 2 * R) / α) := by
            apply mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
              (by positivity) (by positivity)
        _ = cW * (k ^ 3 * (T + k) / α) := by rw [hcW]; field_simp; ring
        _ ≤ cW * Y ^ 3 := mul_le_mul_of_nonneg_left h4 (by linarith)
    have hWpos : 0 < (cH + cM + cJ + 2) * (cK + 1) * (1 + R / (α / 2)) := by
      rw [ecK]; positivity
    have hlogW := log_le_poly (c := cW) 3 hY4 hcW1 hWpos hW
    have hBNle : BN ≤ 27 * (cW + 3) * k * plog Y := by
      rw [hBNdef, ecp]
      have h0 : 0 ≤ 9 * (2 * (k:ℝ) + 1) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hlogW h0
      push_cast at h1
      have h2 : 9 * (2 * (k:ℝ) + 1) ≤ 27 * k := by linarith
      have h3 : 0 ≤ (cW + 3) * plog Y := by positivity
      nlinarith only [h1, h2, h3]

    have hBarg : 2 * ((Sc.card : ℝ) + 1) / ρd ≤ cB * Y ^ 2 := by
      have e : 2 * ((Sc.card : ℝ) + 1) / ρd = 128 * z * 4 ^ z * (Sc.card + 1) / (α ^ 2 * η) := by
        rw [hρd, hρ]
        have : (4:ℝ) ^ z = 2 ^ z * 2 ^ z := by rw [← mul_pow]; norm_num
        rw [this]; field_simp; ring
      rw [e, div_le_iff₀ (by positivity)]
      have h1 : (Sc.card : ℝ) + 1 ≤ 6 * (T + k) := by linarith
      have h2 : (T + k) ≤ Y ^ 2 * (α ^ 2 * η) := by
        rw [hY, div_pow]
        have e2 : ((T + k) * k) ^ 2 / (α * η) ^ 2 * (α ^ 2 * η) = (T + k) ^ 2 * k ^ 2 / η := by
          field_simp
        rw [e2, le_div_iff₀ hη0]
        have hTk : 1 ≤ T + k := by linarith
        have : (T + k) * η ≤ (T + k) * 1 := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have : (T + k) ≤ (T + k) ^ 2 * k ^ 2 := by
          have := one_le_pow₀ (n := 2) hk1
          nlinarith only [this, hTk]
        linarith
      have h0 : 0 ≤ 128 * (z:ℝ) * 4 ^ z := by positivity
      calc 128 * (z:ℝ) * 4 ^ z * ((Sc.card : ℝ) + 1) ≤ 128 * z * 4 ^ z * (6 * (T + k)) :=
            mul_le_mul_of_nonneg_left h1 h0
        _ ≤ 128 * z * 4 ^ z * (6 * (Y ^ 2 * (α ^ 2 * η))) :=
            mul_le_mul_of_nonneg_left (by linarith) h0
        _ = cB * Y ^ 2 * (α ^ 2 * η) := by rw [hcB]; ring
    have hBpos : 0 < 2 * ((Sc.card : ℝ) + 1) / ρd := by positivity
    have hlogB := log_le_poly (c := cB) 2 hY4 hcB1 hBpos hBarg
    have hlB : Real.log 𝓑.card ≤ Qd * ((cB + 2) * plog Y) :=
      h𝓑log.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hlogB) (by linarith))
    have hcardb : ∀ bv, ((𝒩b bv).card : ℝ) ≤ Real.exp BN := fun bv => by
      rcases Nat.eq_zero_or_pos (𝒩b bv).card with h0 | hpos
      · rw [h0, Nat.cast_zero]; exact (Real.exp_pos _).le
      · exact (Real.log_le_iff_le_exp (by exact_mod_cast hpos)).mp (hBN bv)
    have hRHS0 : 0 ≤ ((cB + 2) + 27 * (cW + 3)) * Qd * k * plog Y := by positivity
    rcases Nat.eq_zero_or_pos (univ.biUnion 𝒩b).card with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; exact hRHS0
    have hB1' : 1 ≤ 𝓑.card := by
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      obtain ⟨bv0, -, -⟩ := Finset.mem_biUnion.mp hu
      exact Finset.card_pos.mpr ⟨_, (bv0 ⟨0, by omega⟩).2⟩
    have h1 : ((univ.biUnion 𝒩b).card : ℝ) ≤ (𝓑.card : ℝ) ^ k * Real.exp BN := by
      calc ((univ.biUnion 𝒩b).card : ℝ) ≤ ∑ bv, ((𝒩b bv).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _bv : Fin k → 𝓑, Real.exp BN := Finset.sum_le_sum fun bv _ => hcardb bv
        _ = (𝓑.card : ℝ) ^ k * Real.exp BN := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
              Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    have hBpos' : (0 : ℝ) < 𝓑.card := by exact_mod_cast hB1'
    calc Real.log (univ.biUnion 𝒩b).card ≤ Real.log ((𝓑.card : ℝ) ^ k * Real.exp BN) :=
          Real.log_le_log (by exact_mod_cast hpos) h1
      _ = k * Real.log 𝓑.card + BN := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
      _ ≤ k * (Qd * ((cB + 2) * plog Y)) + 27 * (cW + 3) * k * plog Y :=
          add_le_add (mul_le_mul_of_nonneg_left hlB (by positivity)) hBNle
      _ ≤ ((cB + 2) + 27 * (cW + 3)) * Qd * k * plog Y := by
          have h0 : 0 ≤ 27 * (cW + 3) * k * plog Y := by positivity
          have : 27 * (cW + 3) * k * plog Y ≤ 27 * (cW + 3) * k * plog Y * Qd :=
            le_mul_of_one_le_right h0 hQd
          nlinarith only [this]

end CapCoreset
end

open CapCoreset
theorem solution (z : ℕ) (hz : 2 ≤ z) :
    ∃ Cc : ℝ, 0 < Cc ∧ ∀ (X : Type) [PseudoMetricSpace X] (k : ℕ) [NeZero k] (P : WSet X)
      (αref : ℝ) (A : RefClustering k z P αref) (Qd : ℝ), 1 ≤ Qd →
      (∀ (S : Finset X) (ρ : ℝ), 0 < ρ → ρ < 1 / 2 → ∃ 𝓑 : Finset (X → ℝ),
        (∀ b ∈ 𝓑, ∀ x, 0 ≤ b x) ∧ Real.log 𝓑.card ≤ Qd * Real.log (2 * (S.card + 1) / ρ) ∧
        ∀ c : X, ∃ b ∈ 𝓑, ∃ u : ℝ, 0 ≤ u ∧ ∀ x ∈ S,
          dist x c ≤ max u (b x) ∧ max u (b x) ≤ (1 + ρ) * dist x c) →
      ∀ (T η : ℝ) (ω ω' : A.Ω T) (α : ℝ), 1 ≤ T → 0 < α → α ≤ 1 → 0 < η → η < 1 / 2 →
      ∃ 𝒩, IsNet (A.gVecs T η (A.clipMat η) ω ω') α 𝒩 ∧
        Real.log 𝒩.card ≤ Cc * Qd * k * plog ((T + k) * k / (α * η)) := by
  exact CapCoreset.clip_cover z hz
