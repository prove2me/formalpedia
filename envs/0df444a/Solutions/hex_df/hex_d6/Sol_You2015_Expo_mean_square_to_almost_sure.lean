-- Prove2me | solution 1 for You2015.Expo.mean_square_to_almost_sure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:17:04.609137+00:00
-- url     : https://prove2.me/submissions/83967a34-3625-45ef-855d-b3afbed0331d

import Mathlib
import Definitions.hex_28.hex_49.Def_You2015_Asymp_Lib_AS
import Definitions.hex_8c.hex_a8.Def_You2015_Shared_Basis
import Definitions.hex_05.hex_ad.Def_You2015_Shared_Ito
import Definitions.hex_3a.hex_4f.Def_You2015_Shared_Solution
import Definitions.hex_f8.hex_a6.Def_You2015_Expo_Assumptions

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace You2015.Expo.MSAS
open You2015.Shared You2015.Asymp.Lib

theorem msas_bc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ≥0∞} (hY : ∀ j, Measurable (Y j)) {D γ ε : ℝ} (hε : 0 < ε) (j₀ : ℕ)
    (hE : ∀ j, j₀ ≤ j → ∫⁻ ω, Y j ω ∂P ≤ ENNReal.ofReal (D * Real.exp (-(γ * j)))) :
    ∀ᵐ ω ∂P, ∀ᶠ j in atTop, Y j ω ≤ ENNReal.ofReal (Real.exp (-((γ - ε) * j))) := by
  set s : ℕ → Set Ω := fun j => {ω | j₀ ≤ j ∧ ENNReal.ofReal (Real.exp (-((γ - ε) * j))) < Y j ω}
  have hs : ∀ j, P (s j) ≤ ENNReal.ofReal (D * Real.exp (-ε) ^ j) := by
    intro j
    by_cases hj : j₀ ≤ j
    · have hpos : 0 < Real.exp (-((γ - ε) * j)) := Real.exp_pos _
      calc P (s j) ≤ P {ω | ENNReal.ofReal (Real.exp (-((γ - ε) * j))) ≤ Y j ω} :=
            measure_mono fun ω hω => hω.2.le
        _ ≤ (∫⁻ ω, Y j ω ∂P) / ENNReal.ofReal (Real.exp (-((γ - ε) * j))) :=
            meas_ge_le_lintegral_div (hY j).aemeasurable (ENNReal.ofReal_pos.2 hpos).ne'
              ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (D * Real.exp (-(γ * j))) / ENNReal.ofReal (Real.exp (-((γ - ε) * j))) := by
            gcongr; exact hE j hj
        _ = ENNReal.ofReal (D * Real.exp (-ε) ^ j) := by
            rw [← ENNReal.ofReal_div_of_pos hpos]
            congr 1
            rw [← Real.exp_nat_mul, mul_div_assoc, ← Real.exp_sub]
            congr 2; ring
    · have : s j = ∅ := by
        ext ω; simp only [s, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro h; exact absurd h hj
      rw [this, measure_empty]; exact bot_le
  have hr0 : 0 ≤ Real.exp (-ε) := (Real.exp_pos _).le
  have hr1 : Real.exp (-ε) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have hsum : ∑' j, P (s j) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hs)
    rcases le_or_gt 0 D with hD | hD
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
        ((summable_geometric_of_lt_one hr0 hr1).mul_left D)]
      exact ENNReal.ofReal_ne_top
    · have : ∀ j : ℕ, ENNReal.ofReal (D * Real.exp (-ε) ^ j) = 0 := fun j =>
        ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hD.le (by positivity))
      simp [this]
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω, eventually_ge_atTop j₀] with j h1 h2
  simp only [s, Set.mem_ofPred_eq, not_and, not_lt] at h1
  exact h1 h2


theorem msas_swap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω → ℝ → ℝ≥0∞} (hF : Measurable (fun q : Ω × ℝ => F q.1 q.2)) {s : Set ℝ}
    (hs : MeasurableSet s) {c : ℝ≥0∞} (hb : ∀ v ∈ s, ∫⁻ ω, F ω v ∂P ≤ c) :
    ∫⁻ ω, (∫⁻ v in s, F ω v) ∂P ≤ c * volume s := by
  rw [lintegral_lintegral_swap hF.aemeasurable]
  refine (setLIntegral_mono' hs hb).trans ?_
  rw [setLIntegral_const]

section M
variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {n m N : ℕ} {Γ : Matrix (Fin N) (Fin N) ℝ} {r₀ : Fin N}
  {P : Measure Ω} [IsProbabilityMeasure P] {S : HybridSetup P m N Γ r₀}
  {f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n)}
  {g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n)}
  {K₁ K₂ K₃ : ℝ} {τ : ℝ≥0} {x₀ : EuclideanSpace ℝ (Fin n)}
  {x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)} {J : Fin m → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}

noncomputable def msasY (S : HybridSetup P m N Γ r₀)
    (f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (τ : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin n)) (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (j : ℕ) (ω : Ω) : ℝ≥0∞ :=
  (∫⁻ v in Set.Icc (j : ℝ) (j + 2), ‖x v.toNNReal ω‖ₑ ^ 2)
    + (∫⁻ v in Set.Icc (j : ℝ) (j + 2), ‖x (delta τ v.toNNReal) ω‖ₑ ^ 2)
    + ⨆ q : ℚ, ⨆ (_ : (j : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ j + 2),
      ‖martC S f u τ x₀ x (q : ℝ).toNNReal ω - martC S f u τ x₀ x (j : ℝ≥0) ω‖ₑ ^ 2

theorem msas_path (h21 : Assumption21 f g K₁ K₂) (h22 : Assumption22 u K₃) {ω : Ω}
    (hω : ω ∈ goodSet S f u τ x) (t : ℝ≥0) (j : ℕ) (hj1 : (j : ℝ) ≤ t) (hj2 : (t : ℝ) < j + 1) :
    ‖x t ω‖ₑ ≤ (1 + ENNReal.ofReal K₁ * ENNReal.ofReal 2 ^ (1 / 2 : ℝ)
      + ENNReal.ofReal K₃ * ENNReal.ofReal 2 ^ (1 / 2 : ℝ) + 2)
      * (msasY S f u τ x₀ x j ω) ^ (1 / 2 : ℝ) := by
  have h := as_path (x₀ := x₀) h21 h22 hω t j hj1 hj2
  generalize hA : (∫⁻ v in Set.Icc (j : ℝ) (j + 2), ‖x v.toNNReal ω‖ₑ ^ 2) = A at h
  generalize hB : (∫⁻ v in Set.Icc (j : ℝ) (j + 2), ‖x (delta τ v.toNNReal) ω‖ₑ ^ 2) = B at h
  generalize hW : (⨆ q : ℚ, ⨆ (_ : (j : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ j + 2),
      ‖martC S f u τ x₀ x (q : ℝ).toNNReal ω - martC S f u τ x₀ x (j : ℝ≥0) ω‖ₑ ^ 2) = W at h
  have hY : msasY S f u τ x₀ x j ω = A + B + W := by rw [msasY, hA, hB, hW]
  rw [hY]
  have p : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hA' : A ^ (1 / 2 : ℝ) ≤ (A + B + W) ^ (1 / 2 : ℝ) :=
    ENNReal.rpow_le_rpow (le_self_add.trans le_self_add) p
  have hB' : B ^ (1 / 2 : ℝ) ≤ (A + B + W) ^ (1 / 2 : ℝ) :=
    ENNReal.rpow_le_rpow ((le_add_self).trans le_self_add) p
  have hW' : W ^ (1 / 2 : ℝ) ≤ (A + B + W) ^ (1 / 2 : ℝ) :=
    ENNReal.rpow_le_rpow le_add_self p
  refine h.trans ?_
  set Z := (A + B + W) ^ (1 / 2 : ℝ)
  set s2 := ENNReal.ofReal 2 ^ (1 / 2 : ℝ)
  calc A ^ (1 / 2 : ℝ) + ((ENNReal.ofReal K₁ * (A ^ (1 / 2 : ℝ) * s2)
        + ENNReal.ofReal K₃ * (B ^ (1 / 2 : ℝ) * s2)) + 2 * W ^ (1 / 2 : ℝ))
      ≤ Z + ((ENNReal.ofReal K₁ * (Z * s2) + ENNReal.ofReal K₃ * (Z * s2)) + 2 * Z) := by gcongr
    _ = (1 + ENNReal.ofReal K₁ * s2 + ENNReal.ofReal K₃ * s2 + 2) * Z := by ring

theorem msas_Y_meas (hx : IsSol S f u g τ x₀ x J) (j : ℕ) :
    Measurable (msasY S f u τ x₀ x j) := by
  have hxm := as_prog_meas hx.prog
  have hF : Measurable (fun q : Ω × ℝ => ‖x q.2.toNNReal q.1‖ₑ ^ 2) :=
    ((hxm.comp (measurable_snd.real_toNNReal.prodMk measurable_fst)).enorm).pow_const 2
  have hGx : Measurable (fun q : Ω × ℝ => x (delta τ q.2.toNNReal) q.1) :=
    hxm.comp (((as_delta_meas τ).comp measurable_snd.real_toNNReal).prodMk measurable_fst)
  have hG : Measurable (fun q : Ω × ℝ => ‖x (delta τ q.2.toNNReal) q.1‖ₑ ^ 2) :=
    hGx.enorm.pow_const 2
  unfold msasY
  exact ((hF.lintegral_prod_right' (ν := volume.restrict _)).add
    (hG.lintegral_prod_right' (ν := volume.restrict _))).add (as_W_meas hx j)

theorem msas_EY (hx : IsSol S f u g τ x₀ x J) (h21 : Assumption21 f g K₁ K₂) (hτ : 0 < τ)
    {γ C : ℝ} (hγ : 0 ≤ γ) (hC : 0 ≤ C)
    (ha : ∀ t : ℝ≥0, 2 * τ ≤ t → ∫⁻ ω, ‖x t ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (C * Real.exp (-(γ * t))))
    (j : ℕ) (hj : 3 * (τ : ℝ) ≤ j) :
    ∫⁻ ω, msasY S f u τ x₀ x j ω ∂P ≤
      ENNReal.ofReal ((2 * C + 2 * C * Real.exp (γ * τ) + 8 * K₂ ^ 2 * C) * Real.exp (-(γ * j))) := by
  have hxm := as_prog_meas hx.prog
  have hF : Measurable (fun q : Ω × ℝ => ‖x q.2.toNNReal q.1‖ₑ ^ 2) :=
    ((hxm.comp (measurable_snd.real_toNNReal.prodMk measurable_fst)).enorm).pow_const 2
  have hGx : Measurable (fun q : Ω × ℝ => x (delta τ q.2.toNNReal) q.1) :=
    hxm.comp (((as_delta_meas τ).comp measurable_snd.real_toNNReal).prodMk measurable_fst)
  have hG : Measurable (fun q : Ω × ℝ => ‖x (delta τ q.2.toNNReal) q.1‖ₑ ^ 2) :=
    hGx.enorm.pow_const 2
  have hτr : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hvol : volume (Set.Icc (j : ℝ) (j + 2)) = ENNReal.ofReal 2 := by
    rw [Real.volume_Icc]; congr 1; ring
  set E := Real.exp (-(γ * j)) with hE
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  have I1 : ∫⁻ ω, (∫⁻ v in Set.Icc (j : ℝ) (j + 2), ‖x v.toNNReal ω‖ₑ ^ 2) ∂P
      ≤ ENNReal.ofReal (C * E) * ENNReal.ofReal 2 := by
    rw [← hvol]
    refine msas_swap (F := fun ω v => ‖x v.toNNReal ω‖ₑ ^ 2) hF measurableSet_Icc ?_
    intro v hv
    have hv0 : 0 ≤ v := (Nat.cast_nonneg j).trans hv.1
    have h2 : 2 * τ ≤ v.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hv0]; push_cast; linarith [hv.1]
    refine (ha _ h2).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.coe_toNNReal _ hv0]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [hv.1])) hC
  have I2 : ∫⁻ ω, (∫⁻ v in Set.Icc (j : ℝ) (j + 2), ‖x (delta τ v.toNNReal) ω‖ₑ ^ 2) ∂P
      ≤ ENNReal.ofReal (C * Real.exp (γ * τ) * E) * ENNReal.ofReal 2 := by
    rw [← hvol]
    refine msas_swap (F := fun ω v => ‖x (delta τ v.toNNReal) ω‖ₑ ^ 2) hG measurableSet_Icc ?_
    intro v hv
    have hv0 : 0 ≤ v := (Nat.cast_nonneg j).trans hv.1
    have hd := samp_delta_gt hτ v.toNNReal
    rw [Real.coe_toNNReal _ hv0] at hd
    have h2 : 2 * τ ≤ delta τ v.toNNReal := by
      rw [← NNReal.coe_le_coe]; push_cast; linarith [hv.1]
    refine (ha _ h2).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_assoc, hE, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [hv.1])) hC
  have I3 := as_W_int (S := S) (f := f) (u := u) (τ := τ) (x₀ := x₀) hx h21 j
  have hY : ∫⁻ ω, msasY S f u τ x₀ x j ω ∂P =
      ∫⁻ ω, (∫⁻ v in Set.Icc (j : ℝ) (j + 2), ‖x v.toNNReal ω‖ₑ ^ 2) ∂P
      + ∫⁻ ω, (∫⁻ v in Set.Icc (j : ℝ) (j + 2), ‖x (delta τ v.toNNReal) ω‖ₑ ^ 2) ∂P
      + ∫⁻ ω, (⨆ q : ℚ, ⨆ (_ : (j : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ j + 2),
        ‖martC S f u τ x₀ x (q : ℝ).toNNReal ω - martC S f u τ x₀ x (j : ℝ≥0) ω‖ₑ ^ 2) ∂P := by
    have m1 : Measurable (fun ω => ∫⁻ v in Set.Icc (j : ℝ) (j + 2), ‖x v.toNNReal ω‖ₑ ^ 2) :=
      hF.lintegral_prod_right' (ν := volume.restrict _)
    have m2 : Measurable (fun ω => ∫⁻ v in Set.Icc (j : ℝ) (j + 2),
        ‖x (delta τ v.toNNReal) ω‖ₑ ^ 2) :=
      hG.lintegral_prod_right' (ν := volume.restrict _)
    have m12 : Measurable (fun ω => (∫⁻ v in Set.Icc (j : ℝ) (j + 2), ‖x v.toNNReal ω‖ₑ ^ 2)
        + ∫⁻ v in Set.Icc (j : ℝ) (j + 2), ‖x (delta τ v.toNNReal) ω‖ₑ ^ 2) := m1.add m2
    unfold msasY
    rw [lintegral_add_left m12, lintegral_add_left m1]
  rw [hY]
  calc _ ≤ ENNReal.ofReal (C * E) * ENNReal.ofReal 2
        + ENNReal.ofReal (C * Real.exp (γ * τ) * E) * ENNReal.ofReal 2
        + ENNReal.ofReal 4 * (ENNReal.ofReal (K₂ ^ 2) * (ENNReal.ofReal (C * E) * ENNReal.ofReal 2)) := by
        refine add_le_add (add_le_add I1 I2) (I3.trans ?_)
        rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp]
        gcongr
    _ = _ := by
        have h1 : 0 ≤ C * E := mul_nonneg hC hE0
        have h2 : 0 ≤ C * Real.exp (γ * τ) * E := by positivity
        rw [← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul h2, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end M

end You2015.Expo.MSAS

open You2015.Expo You2015.Asymp.Lib

theorem solution
    {n m N : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (hΓ : You2015.Shared.IsGenerator Γ)
    (f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n))
    (K₁ K₂ K₃ : ℝ) (h21 : Assumption21 f g K₁ K₂) (h22 : Assumption22 u K₃)
    (τ : ℝ≥0) (hτ : 0 < τ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (r₀ : Fin N)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : You2015.Shared.HybridSetup P m N Γ r₀) (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hx : You2015.Shared.SolvesSampledHybridSDE S f u g τ x₀ x) :
    ∀ γ : ℝ, 0 < γ →
      (∃ C : ℝ, ∀ t : ℝ≥0, 2 * τ ≤ t →
        ENNReal.ofReal (Real.exp (γ * t)) * ∫⁻ ω, ‖x t ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal C) →
      ∀ᵐ ω ∂P, ∀ γ' : ℝ, γ' < γ →
        ∀ᶠ t : ℝ≥0 in atTop, ‖x t ω‖ ≤ Real.exp (-(γ' * t / 2)) := by
  intro γ hγ hCex
  obtain ⟨C, hC⟩ := hCex
  obtain ⟨J, hJ⟩ := You2015.Asymp.Lib.isSol_of_solves hx
  set Cp := max C 0 with hCp
  have ha : ∀ t : ℝ≥0, 2 * τ ≤ t →
      ∫⁻ ω, ‖x t ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (Cp * Real.exp (-(γ * t))) := by
    intro t ht
    have h := hC t ht
    have hpos := Real.exp_pos (γ * t)
    rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hpos).ne')
      (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_div_of_pos hpos] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Real.exp_neg, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  obtain ⟨j₀, hj₀⟩ := exists_nat_ge (3 * (τ : ℝ))
  have hEY : ∀ j, j₀ ≤ j → ∫⁻ ω, MSAS.msasY S f u τ x₀ x j ω ∂P ≤
      ENNReal.ofReal ((2 * Cp + 2 * Cp * Real.exp (γ * τ) + 8 * K₂ ^ 2 * Cp)
        * Real.exp (-(γ * j))) := fun j hj =>
    MSAS.msas_EY hJ h21 hτ hγ.le (le_max_right C 0) ha j (hj₀.trans (Nat.cast_le.2 hj))
  have hBC : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ᶠ j in atTop, MSAS.msasY S f u τ x₀ x j ω ≤
      ENNReal.ofReal (Real.exp (-((γ - γ / (k + 2)) * j))) := fun k =>
    MSAS.msas_bc (MSAS.msas_Y_meas hJ) (by positivity) j₀ hEY
  set c' : ℝ≥0∞ := 1 + ENNReal.ofReal K₁ * ENNReal.ofReal 2 ^ (1 / 2 : ℝ)
      + ENNReal.ofReal K₃ * ENNReal.ofReal 2 ^ (1 / 2 : ℝ) + 2 with hc'def
  have hs2 : ENNReal.ofReal 2 ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hc' : c' ≠ ⊤ := by
    simp only [hc'def, ne_eq, ENNReal.add_eq_top, ENNReal.mul_eq_top, ENNReal.ofReal_ne_top,
      hs2, ENNReal.one_ne_top, ENNReal.ofNat_ne_top, false_and, and_false, or_self,
      not_false_eq_true]
  filter_upwards [goodSet_ae hJ, ae_all_iff.2 hBC] with ω hω hY
  intro γ' hγ'
  have hd : 0 < γ - γ' := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (γ / (γ - γ'))
  have hk2 : (0 : ℝ) < k + 2 := by positivity
  have hεlt : γ / (k + 2) < γ - γ' := by
    rw [div_lt_iff₀ hk2]
    rw [div_lt_iff₀ hd] at hk
    nlinarith
  have hεle : γ / (k + 2) ≤ γ / 2 := by
    apply div_le_div_of_nonneg_left hγ.le (by norm_num)
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  set β := γ - γ / (k + 2) with hβdef
  have hβ : 0 < β := by linarith
  have hβ' : γ' < β := by linarith
  set c := c'.toReal with hcdef
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hfl : Tendsto (fun t : ℝ≥0 => ⌊(t : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
  have htend : Tendsto (fun t : ℝ≥0 => Real.exp ((β - γ') * t / 2)) atTop atTop := by
    apply Real.tendsto_exp_atTop.comp
    have h1 : Tendsto (fun t : ℝ≥0 => ((β - γ') / 2) * (t : ℝ)) atTop atTop :=
      (NNReal.tendsto_coe_atTop.2 tendsto_id).const_mul_atTop (by linarith)
    refine h1.congr fun t => ?_
    ring
  filter_upwards [hfl.eventually (hY k), htend.eventually_ge_atTop (c * Real.exp (β / 2))]
    with t h1 h2
  set j := ⌊(t : ℝ)⌋₊ with hjdef
  have hj1 : (j : ℝ) ≤ t := Nat.floor_le t.2
  have hj2 : (t : ℝ) < j + 1 := Nat.lt_floor_add_one _
  have hp := MSAS.msas_path (x₀ := x₀) h21 h22 hω t j hj1 hj2
  rw [← hc'def] at hp
  have hYr : MSAS.msasY S f u τ x₀ x j ω ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.exp (-(β * j) * (1 / 2))) := by
    refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num), ← Real.exp_mul]
  have hreal : c * Real.exp (-(β * j) * (1 / 2)) ≤ Real.exp (-(γ' * t / 2)) := by
    have e1 : Real.exp (-(β * j) * (1 / 2)) ≤ Real.exp (β / 2) * Real.exp (-(β * t / 2)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.2; nlinarith
    calc c * Real.exp (-(β * j) * (1 / 2))
        ≤ c * (Real.exp (β / 2) * Real.exp (-(β * t / 2))) := mul_le_mul_of_nonneg_left e1 hc0
      _ = (c * Real.exp (β / 2)) * Real.exp (-(β * t / 2)) := by ring
      _ ≤ Real.exp ((β - γ') * t / 2) * Real.exp (-(β * t / 2)) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (-(γ' * t / 2)) := by rw [← Real.exp_add]; congr 1; ring
  have hE : ‖x t ω‖ₑ ≤ ENNReal.ofReal (Real.exp (-(γ' * t / 2))) := by
    calc ‖x t ω‖ₑ ≤ c' * MSAS.msasY S f u τ x₀ x j ω ^ (1 / 2 : ℝ) := hp
      _ ≤ ENNReal.ofReal c * ENNReal.ofReal (Real.exp (-(β * j) * (1 / 2))) := by
          rw [hcdef, ENNReal.ofReal_toReal hc']; gcongr
      _ = ENNReal.ofReal (c * Real.exp (-(β * j) * (1 / 2))) := (ENNReal.ofReal_mul hc0).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hreal
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at hE
  exact hE
