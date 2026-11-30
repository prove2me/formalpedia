-- Prove2me | solution 1 for FeinbergLiang.ACOE.inventory_fixedPoint_structure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:26:18.253746+00:00
-- url     : https://prove2.me/submissions/18463e91-196a-43e6-ae09-be43668a645d

import Mathlib
import Definitions.hex_19.hex_c7.Def_FeinbergLiang_ACOE_MDP
import Definitions.hex_4c.hex_59.Def_FeinbergLiang_ACOE_Inventory
import Theorems.hex_d1.hex_20.Thm_FeinbergLiang_ACOE_inventory_basic
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal

open FeinbergLiang.ACOE

namespace FLA_ST

noncomputable def Lf (D : InventoryData) (y : ℝ) : ℝ := ∫ d, D.h (y - d) ∂D.μ

noncomputable def ev (D : InventoryData) (V : ℝ → ℝ≥0∞) (y : ℝ) : ℝ :=
  ∫ d, (V (y - d)).toReal ∂D.μ

lemma cost_eq (D : InventoryData) (x : ℝ) (a : ℝ≥0) :
    (inventoryMDP D).cost x a =
      ENNReal.ofReal (D.K * (if 0 < a then 1 else 0) + D.cbar * (a : ℝ) + Lf D (x + a)) := rfl

lemma ae_nonneg (D : InventoryData) : ∀ᵐ d ∂D.μ, 0 ≤ d := by
  have h := D.demand_nonneg
  rw [ae_iff]
  have : {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 := by ext a; simp
  rw [this]; exact h

lemma Lf_nonneg (D : InventoryData) (y : ℝ) : 0 ≤ Lf D y := (inventory_basic D).2.2.2.2.1 y

lemma kernel_eq (D : InventoryData) (x : ℝ) (a : ℝ≥0) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ y, f y ∂((inventoryMDP D).q (x, a)) = ∫⁻ d, f (x + a - d) ∂D.μ :=
  (inventory_basic D).2.1 x a f hf

lemma upper (D : InventoryData) (β : ℝ) (V : ℝ → ℝ≥0∞) (hVm : Measurable V)
    (hVf : ∀ x, V x ≠ ⊤) (hVK : KConvex D.K (fun x => (V x).toReal))
    (hle : ∀ x (a : ℝ≥0), V x ≤ (inventoryMDP D).cost x a +
        ENNReal.ofReal β * ∫⁻ y, V y ∂((inventoryMDP D).q (x, a)))
    (heq : ∀ x, ∃ a : ℝ≥0, V x = (inventoryMDP D).cost x a +
        ENNReal.ofReal β * ∫⁻ y, V y ∂((inventoryMDP D).q (x, a))) :
    ∀ Y : ℝ, ∃ C : ℝ, ∀ z ≤ Y, (V z).toReal ≤ C - D.cbar * z := by
  obtain ⟨a0, ha0⟩ := heq 0
  set y0 : ℝ := (a0 : ℝ) with hy0
  set I0 : ℝ≥0∞ := ENNReal.ofReal β * ∫⁻ d, V (y0 - d) ∂D.μ with hI0
  have hI0eq : ENNReal.ofReal β * ∫⁻ y, V y ∂((inventoryMDP D).q (0, a0)) = I0 := by
    rw [kernel_eq D 0 a0 V hVm, hI0]; simp [hy0]
  have hI0fin : I0 ≠ ⊤ := by
    intro h
    apply hVf 0
    rw [ha0, hI0eq, h]; simp
  have hlow : ∀ z ≤ y0, (V z).toReal ≤ (D.K + D.cbar * y0 + Lf D y0 + I0.toReal) - D.cbar * z := by
    intro z hz
    set a : ℝ≥0 := Real.toNNReal (y0 - z) with ha
    have hza : z + (a : ℝ) = y0 := by
      rw [ha, Real.coe_toNNReal _ (by linarith)]; ring
    have h1 := hle z a
    rw [kernel_eq D z a V hVm, cost_eq] at h1
    have hint : ∫⁻ d, V (z + ↑a - d) ∂D.μ = ∫⁻ d, V (y0 - d) ∂D.μ := by
      congr 1; ext d; rw [hza]
    rw [hint, ← hI0, hza] at h1
    have hc : D.K * (if 0 < a then 1 else 0) + D.cbar * (a : ℝ) + Lf D y0 ≤
        D.K + D.cbar * (y0 - z) + Lf D y0 := by
      have : (a : ℝ) = y0 - z := by rw [ha, Real.coe_toNNReal _ (by linarith)]
      rw [this]
      have hK := D.K_nonneg
      split_ifs <;> nlinarith
    have hnn : 0 ≤ D.K + D.cbar * (y0 - z) + Lf D y0 := by
      have := Lf_nonneg D y0; have := D.K_nonneg; have := D.cbar_pos; nlinarith
    have h2 : V z ≤ ENNReal.ofReal (D.K + D.cbar * (y0 - z) + Lf D y0) + I0 :=
      h1.trans (by gcongr)
    have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hI0fin⟩) h2
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hI0fin, ENNReal.toReal_ofReal hnn] at h3
    linarith
  intro Y
  set A1 := D.K + D.cbar * y0 + Lf D y0 + I0.toReal
  refine ⟨max A1 (max (V y0).toReal (V Y).toReal + D.K + D.cbar * Y), ?_⟩
  intro z hz
  by_cases hzy : z ≤ y0
  · have := hlow z hzy
    have : A1 ≤ max A1 (max (V y0).toReal (V Y).toReal + D.K + D.cbar * Y) := le_max_left _ _
    linarith
  · push Not at hzy
    have hK := D.K_nonneg
    have hc := D.cbar_pos
    have hb : (V z).toReal ≤ max (V y0).toReal (V Y).toReal + D.K := by
      rcases eq_or_lt_of_le hz with h | h
      · rw [h]; have := le_max_right (V y0).toReal (V Y).toReal; linarith
      · set l := (z - y0) / (Y - y0) with hl
        have hYy : 0 < Y - y0 := by linarith
        have hl0 : 0 < l := div_pos (by linarith) hYy
        have hl1 : l < 1 := (div_lt_one hYy).2 (by linarith)
        have hzl : (1 - l) * y0 + l * Y = z := by
          rw [hl]; field_simp; ring
        have := hVK y0 Y (by linarith) l hl0 hl1
        rw [hzl] at this
        have m1 := le_max_left (V y0).toReal (V Y).toReal
        have m2 := le_max_right (V y0).toReal (V Y).toReal
        nlinarith
    have : max (V y0).toReal (V Y).toReal + D.K + D.cbar * Y ≤
        max A1 (max (V y0).toReal (V Y).toReal + D.K + D.cbar * Y) := le_max_right _ _
    nlinarith

structure Hyp (D : InventoryData) (β : ℝ) (V : ℝ → ℝ≥0∞) : Prop where
  hβ0 : 0 ≤ β
  hβ1 : β < 1
  hVm : Measurable V
  hVl : LowerSemicontinuous V
  hVf : ∀ x, V x ≠ ⊤
  hVK : KConvex D.K (fun x => (V x).toReal)
  hle : ∀ x (a : ℝ≥0), V x ≤ (inventoryMDP D).cost x a +
        ENNReal.ofReal β * ∫⁻ y, V y ∂((inventoryMDP D).q (x, a))
  heq : ∀ x, ∃ a : ℝ≥0, V x = (inventoryMDP D).cost x a +
        ENNReal.ofReal β * ∫⁻ y, V y ∂((inventoryMDP D).q (x, a))

variable {D : InventoryData} {β : ℝ} {V : ℝ → ℝ≥0∞}

lemma Hyp.upper' (H : Hyp D β V) : ∀ Y : ℝ, ∃ C : ℝ, ∀ z ≤ Y, (V z).toReal ≤ C - D.cbar * z :=
  upper D β V H.hVm H.hVf H.hVK H.hle H.heq

lemma integrable_id' (D : InventoryData) : Integrable (fun d : ℝ => d) D.μ := (inventory_basic D).2.2.2.2.2.2.1

lemma Hyp.integ (H : Hyp D β V) (y : ℝ) : Integrable (fun d => (V (y - d)).toReal) D.μ := by
  obtain ⟨C, hC⟩ := H.upper' y
  have hg : Integrable (fun d : ℝ => |C| + D.cbar * |y| + D.cbar * |d|) D.μ :=
    ((integrable_const _).add (integrable_const _)).add ((integrable_id' D).abs.const_mul _)
  refine hg.mono' ((H.hVm.ennreal_toReal.comp (measurable_const.sub measurable_id)).aestronglyMeasurable) ?_
  filter_upwards [ae_nonneg D] with d hd
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  have h1 := hC (y - d) (by linarith)
  have hc := D.cbar_pos
  have : C - D.cbar * (y - d) ≤ |C| + D.cbar * |y| + D.cbar * |d| := by
    have := le_abs_self C; have := neg_abs_le y; have := le_abs_self d
    nlinarith
  linarith

lemma Hyp.lint_eq (H : Hyp D β V) (y : ℝ) :
    ∫⁻ d, V (y - d) ∂D.μ = ENNReal.ofReal (ev D V y) := by
  rw [ev, ofReal_integral_eq_lintegral_ofReal (H.integ y) (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  congr 1; ext d; rw [ENNReal.ofReal_toReal (H.hVf _)]

lemma ev_nonneg (y : ℝ) : 0 ≤ ev D V y := integral_nonneg fun _ => ENNReal.toReal_nonneg

lemma Hyp.rhs_eq (H : Hyp D β V) (x : ℝ) (a : ℝ≥0) :
    (inventoryMDP D).cost x a + ENNReal.ofReal β * ∫⁻ y, V y ∂((inventoryMDP D).q (x, a)) =
      ENNReal.ofReal (D.K * (if 0 < a then 1 else 0) + D.cbar * (a : ℝ) + Lf D (x + a)
        + β * ev D V (x + a)) := by
  rw [kernel_eq D x a V H.hVm, H.lint_eq, cost_eq, ← ENNReal.ofReal_mul H.hβ0,
    ← ENNReal.ofReal_add]
  · have := Lf_nonneg D (x + a); have := D.K_nonneg; have := D.cbar_pos
    have : (0:ℝ) ≤ (a:ℝ) := a.2
    split_ifs <;> positivity
  · exact mul_nonneg H.hβ0 (ev_nonneg _)

noncomputable def Gf (D : InventoryData) (β : ℝ) (V : ℝ → ℝ≥0∞) (y : ℝ) : ℝ :=
  D.cbar * y + Lf D y + β * ev D V y

lemma rhs_real (x : ℝ) (a : ℝ≥0) :
    D.K * (if 0 < a then 1 else 0) + D.cbar * (a : ℝ) + Lf D (x + a) + β * ev D V (x + a) =
      D.K * (if 0 < a then 1 else 0) + Gf D β V (x + a) - D.cbar * x := by
  unfold Gf; ring

lemma rhs_nonneg (H : Hyp D β V) (x : ℝ) (a : ℝ≥0) :
    0 ≤ D.K * (if 0 < a then 1 else 0) + D.cbar * (a : ℝ) + Lf D (x + a) + β * ev D V (x + a) := by
  have := Lf_nonneg D (x + a); have := D.K_nonneg; have := D.cbar_pos
  have : (0:ℝ) ≤ (a:ℝ) := a.2
  have := mul_nonneg H.hβ0 (ev_nonneg (D := D) (V := V) (x + a))
  split_ifs <;> positivity

lemma Hyp.R1 (H : Hyp D β V) (x : ℝ) (a : ℝ≥0) :
    (V x).toReal ≤ D.K * (if 0 < a then 1 else 0) + Gf D β V (x + a) - D.cbar * x := by
  have h := H.hle x a
  rw [H.rhs_eq] at h
  rw [← rhs_real]
  exact ENNReal.toReal_le_of_le_ofReal (rhs_nonneg H x a) h

lemma Hyp.R2 (H : Hyp D β V) (x : ℝ) : ∃ a : ℝ≥0,
    (V x).toReal = D.K * (if 0 < a then 1 else 0) + Gf D β V (x + a) - D.cbar * x := by
  obtain ⟨a, h⟩ := H.heq x
  refine ⟨a, ?_⟩
  rw [H.rhs_eq] at h
  rw [← rhs_real, h, ENNReal.toReal_ofReal (rhs_nonneg H x a)]

lemma Hyp.equation_of_real (H : Hyp D β V) (x : ℝ) (a : ℝ≥0)
    (h : (V x).toReal = D.K * (if 0 < a then 1 else 0) + Gf D β V (x + a) - D.cbar * x) :
    V x = (inventoryMDP D).cost x a +
      ENNReal.ofReal β * ∫⁻ y, V y ∂((inventoryMDP D).q (x, a)) := by
  rw [H.rhs_eq, rhs_real, ← h, ENNReal.ofReal_toReal (H.hVf x)]


lemma Hyp.lsc_E (H : Hyp D β V) : LowerSemicontinuous (fun y => ∫⁻ d, V (y - d) ∂D.μ) := by
  rw [lowerSemicontinuous_iff_le_liminf]
  intro y
  calc ∫⁻ d, V (y - d) ∂D.μ ≤ ∫⁻ d, liminf (fun y' => V (y' - d)) (𝓝 y) ∂D.μ := by
        apply lintegral_mono
        intro d
        have h1 := H.hVl.le_liminf (y - d)
        have h2 : Tendsto (fun y' : ℝ => y' - d) (𝓝 y) (𝓝 (y - d)) :=
          (continuous_id.sub continuous_const).tendsto y
        exact h1.trans h2.liminf_le_liminf_comp
    _ ≤ liminf (fun y' => ∫⁻ d, V (y' - d) ∂D.μ) (𝓝 y) :=
        lintegral_liminf_le (fun y' => H.hVm.comp (measurable_const.sub measurable_id))

lemma Hyp.lsc_ev (H : Hyp D β V) : LowerSemicontinuous (ev D V) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  by_cases hc : c < 0
  · have : ev D V ⁻¹' Set.Iic c = ∅ := by
      ext y; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hc (ev_nonneg y)
    rw [this]; exact isClosed_empty
  · push Not at hc
    have : ev D V ⁻¹' Set.Iic c = (fun y => ∫⁻ d, V (y - d) ∂D.μ) ⁻¹' Set.Iic (ENNReal.ofReal c) := by
      ext y; simp only [Set.mem_preimage, Set.mem_Iic]
      rw [H.lint_eq, ENNReal.ofReal_le_ofReal_iff hc]
    rw [this]
    exact (lowerSemicontinuous_iff_isClosed_preimage.1 H.lsc_E) _

lemma Lf_cont (D : InventoryData) : Continuous (Lf D) := (inventory_basic D).2.2.1

lemma Hyp.lsc_G (H : Hyp D β V) : LowerSemicontinuous (Gf D β V) := by
  have h1 : LowerSemicontinuous (fun y => D.cbar * y + Lf D y) :=
    ((continuous_const.mul continuous_id).add (Lf_cont D)).lowerSemicontinuous
  have h2 : LowerSemicontinuous (fun y => β * ev D V y) := by
    rcases eq_or_lt_of_le H.hβ0 with hb | hb
    · rw [← hb]; simp only [zero_mul]; exact lowerSemicontinuous_const
    · rw [lowerSemicontinuous_iff_isClosed_preimage]
      intro c
      have : (fun y => β * ev D V y) ⁻¹' Set.Iic c = ev D V ⁻¹' Set.Iic (c / β) := by
        ext y; simp only [Set.mem_preimage, Set.mem_Iic]
        rw [le_div_iff₀ hb, mul_comm]
      rw [this]; exact (lowerSemicontinuous_iff_isClosed_preimage.1 H.lsc_ev) _
  have := h1.add h2
  exact this


lemma Hyp.KConvex_ev (H : Hyp D β V) : KConvex D.K (ev D V) := by
  intro x y hxy l hl0 hl1
  unfold ev
  have hpt : ∀ d, (V ((1 - l) * x + l * y - d)).toReal ≤
      (1 - l) * (V (x - d)).toReal + l * (V (y - d)).toReal + l * D.K := by
    intro d
    have := H.hVK (x - d) (y - d) (by linarith) l hl0 hl1
    have e : (1 - l) * (x - d) + l * (y - d) = (1 - l) * x + l * y - d := by ring
    rw [e] at this; exact this
  calc ∫ d, (V ((1 - l) * x + l * y - d)).toReal ∂D.μ
      ≤ ∫ d, ((1 - l) * (V (x - d)).toReal + l * (V (y - d)).toReal + l * D.K) ∂D.μ :=
        integral_mono (H.integ _) ((((H.integ x).const_mul _).add ((H.integ y).const_mul _)).add
          (integrable_const _)) hpt
    _ = (1 - l) * ∫ d, (V (x - d)).toReal ∂D.μ + l * ∫ d, (V (y - d)).toReal ∂D.μ + l * D.K := by
        have e1 : ∫ d, ((1 - l) * (V (x - d)).toReal + l * (V (y - d)).toReal + l * D.K) ∂D.μ =
            ∫ d, ((1 - l) * (V (x - d)).toReal + l * (V (y - d)).toReal) ∂D.μ + ∫ _d, l * D.K ∂D.μ :=
          integral_add (((H.integ x).const_mul _).add ((H.integ y).const_mul _)) (integrable_const _)
        have e2 : ∫ d, ((1 - l) * (V (x - d)).toReal + l * (V (y - d)).toReal) ∂D.μ =
            ∫ d, (1 - l) * (V (x - d)).toReal ∂D.μ + ∫ d, l * (V (y - d)).toReal ∂D.μ :=
          integral_add ((H.integ x).const_mul _) ((H.integ y).const_mul _)
        rw [e1, e2, integral_const_mul, integral_const_mul, integral_const]
        simp

lemma Lf_convex (D : InventoryData) : ConvexOn ℝ Set.univ (Lf D) := (inventory_basic D).2.2.2.1

lemma Hyp.KConvex_G (H : Hyp D β V) : KConvex D.K (Gf D β V) := by
  intro x y hxy l hl0 hl1
  have h1 := (Lf_convex D).2 (Set.mem_univ x) (Set.mem_univ y) (by linarith : (0:ℝ) ≤ 1 - l)
    hl0.le (by ring)
  simp only [smul_eq_mul] at h1
  have h2 := H.KConvex_ev x y hxy l hl0 hl1
  have hK := D.K_nonneg
  have hb0 := H.hβ0; have hb1 := H.hβ1
  unfold Gf
  have h3 : β * ev D V ((1 - l) * x + l * y) ≤
      β * ((1 - l) * ev D V x + l * ev D V y + l * D.K) := mul_le_mul_of_nonneg_left h2 hb0
  have h4 : β * (l * D.K) ≤ l * D.K := by
    have : 0 ≤ l * D.K := mul_nonneg hl0.le hK
    nlinarith
  nlinarith


noncomputable def m1 (D : InventoryData) : ℝ := ∫ d, d ∂D.μ
noncomputable def m2 (D : InventoryData) : ℝ := ∫ d, |d| ∂D.μ

lemma Hyp.G_ge_lin (H : Hyp D β V) (y : ℝ) : D.cbar * y ≤ Gf D β V y := by
  unfold Gf
  have := Lf_nonneg D y; have := mul_nonneg H.hβ0 (ev_nonneg (D := D) (V := V) y)
  linarith

lemma Hyp.v_lower (H : Hyp D β V) (c k : ℝ) (hk : 0 ≤ k)
    (hG : ∀ y, c - k * max (-y) 0 ≤ Gf D β V y) (z : ℝ) :
    c - k * max (-z) 0 - D.cbar * z ≤ (V z).toReal := by
  obtain ⟨a, ha⟩ := H.R2 z
  rw [ha]
  have h1 := hG (z + a)
  have h2 : max (-(z + a)) 0 ≤ max (-z) 0 := by
    have : (0:ℝ) ≤ a := a.2
    exact max_le_max (by linarith) le_rfl
  have h3 : 0 ≤ D.K * (if 0 < a then 1 else 0) := by
    have := D.K_nonneg; split_ifs <;> simp [this]
  nlinarith

lemma Hyp.e_lower (H : Hyp D β V) (c k : ℝ) (hk : 0 ≤ k)
    (hG : ∀ y, c - k * max (-y) 0 ≤ Gf D β V y) (y : ℝ) :
    c - k * (max (-y) 0 + m2 D) - D.cbar * y + D.cbar * m1 D ≤ ev D V y := by
  have hpt : ∀ d, (c - k * max (-y) 0 - D.cbar * y) - k * |d| + D.cbar * d ≤ (V (y - d)).toReal := by
    intro d
    have h1 := H.v_lower c k hk hG (y - d)
    have h2 : max (-(y - d)) 0 ≤ max (-y) 0 + |d| := by
      have := le_abs_self d; have := abs_nonneg d
      rcases le_total (-(y-d)) 0 with h | h
      · rw [max_eq_right h]; exact add_nonneg (le_max_right _ _) (abs_nonneg _)
      · rw [max_eq_left h]; have := le_max_left (-y) 0; linarith
    nlinarith
  have hi1 : Integrable (fun d : ℝ => (c - k * max (-y) 0 - D.cbar * y) - k * |d|) D.μ :=
    (integrable_const _).sub ((integrable_id' D).abs.const_mul _)
  have hi2 : Integrable (fun d : ℝ => D.cbar * d) D.μ := (integrable_id' D).const_mul _
  have hmono : ∫ d, ((c - k * max (-y) 0 - D.cbar * y) - k * |d| + D.cbar * d) ∂D.μ ≤
      ∫ d, (V (y - d)).toReal ∂D.μ := integral_mono (hi1.add hi2) (H.integ y) hpt
  have e1 : ∫ d, ((c - k * max (-y) 0 - D.cbar * y) - k * |d| + D.cbar * d) ∂D.μ =
      ∫ d, ((c - k * max (-y) 0 - D.cbar * y) - k * |d|) ∂D.μ + ∫ d, D.cbar * d ∂D.μ :=
    integral_add hi1 hi2
  have e2 : ∫ d, ((c - k * max (-y) 0 - D.cbar * y) - k * |d|) ∂D.μ =
      ∫ _d, (c - k * max (-y) 0 - D.cbar * y) ∂D.μ - ∫ d, k * |d| ∂D.μ :=
    integral_sub (integrable_const _) ((integrable_id' D).abs.const_mul _)
  rw [e1, e2, integral_const, integral_const_mul, integral_const_mul] at hmono
  have hu : D.μ.real Set.univ = 1 := by simp
  rw [hu, one_smul] at hmono
  unfold ev; unfold m1 m2
  linarith

noncomputable def Ff (D : InventoryData) (β : ℝ) (y : ℝ) : ℝ :=
  (1 - β) * D.cbar * y + Lf D y + β * D.cbar * m1 D

lemma Hyp.G_ge_F (H : Hyp D β V) (c k : ℝ) (hk : 0 ≤ k)
    (hG : ∀ y, c - k * max (-y) 0 ≤ Gf D β V y) (y : ℝ) :
    Ff D β y + β * c - β * k * (max (-y) 0 + m2 D) ≤ Gf D β V y := by
  have h := H.e_lower c k hk hG y
  have h2 := mul_le_mul_of_nonneg_left h H.hβ0
  unfold Gf Ff
  nlinarith

lemma Ff_tendsto (H : Hyp D β V) (hβs : alphaStar D < (β : EReal)) :
    Tendsto (Ff D β) (cocompact ℝ) atTop := by
  rw [cocompact_eq_atBot_atTop]
  apply Tendsto.sup
  · have := ((inventory_basic D).2.2.2.2.2.2.2 β hβs).atTop_add
      (tendsto_const_nhds (x := β * D.cbar * m1 D))
    refine this.congr ?_
    intro y; unfold Ff Lf; ring
  · have h1 : Tendsto (fun y => (1 - β) * D.cbar * y + β * D.cbar * m1 D) atTop atTop := by
      apply tendsto_atTop_add_const_right
      apply Tendsto.const_mul_atTop (mul_pos (by linarith [H.hβ1]) D.cbar_pos) tendsto_id
    apply tendsto_atTop_mono _ h1
    intro y; unfold Ff; have := Lf_nonneg D y; linarith

lemma Ff_cont (D : InventoryData) (β : ℝ) : Continuous (Ff D β) := by
  unfold Ff; exact ((continuous_const.mul continuous_id).add (Lf_cont D)).add continuous_const

lemma Hyp.G_bdd_below (H : Hyp D β V) (hβs : alphaStar D < (β : EReal)) :
    ∃ m0 : ℝ, ∀ y, m0 ≤ Gf D β V y := by
  obtain ⟨y1, hy1⟩ := (Ff_cont D β).exists_forall_le (Ff_tendsto H hβs)
  set F0 := Ff D β y1
  set m0 := min 0 F0 / (1 - β) with hm0
  have hb1 : 0 < 1 - β := by linarith [H.hβ1]
  have hm0le : m0 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (min_le_left _ _) hb1.le
  have hm0F : F0 + β * m0 ≥ m0 := by
    have : (1 - β) * m0 = min 0 F0 := by rw [hm0]; field_simp
    have := min_le_right 0 F0
    nlinarith
  have hc := D.cbar_pos
  have hm2 : 0 ≤ m2 D := integral_nonneg fun _ => abs_nonneg _
  have claim : ∀ n : ℕ, ∀ y, m0 - β ^ n * D.cbar * (max (-y) 0 + n * m2 D) ≤ Gf D β V y := by
    intro n
    induction n with
    | zero =>
      intro y
      have := H.G_ge_lin y
      have : -(D.cbar * max (-y) 0) ≤ D.cbar * y := by
        have := le_max_left (-y) 0; nlinarith
      simp; nlinarith
    | succ n ih =>
      intro y
      have hk : 0 ≤ β ^ n * D.cbar := mul_nonneg (pow_nonneg H.hβ0 _) hc.le
      have hG' : ∀ y, (m0 - β ^ n * D.cbar * (n * m2 D)) - (β ^ n * D.cbar) * max (-y) 0
          ≤ Gf D β V y := by
        intro y; have := ih y; linarith
      have h := H.G_ge_F _ _ hk hG' y
      have hF := hy1 y
      have e : β * (β ^ n * D.cbar) = β ^ (n+1) * D.cbar := by ring
      push_cast
      have key : m0 - β ^ (n + 1) * D.cbar * (max (-y) 0 + (↑n + 1) * m2 D) =
          (m0 - (F0 + β * m0)) + F0 + β * (m0 - β ^ n * D.cbar * (↑n * m2 D)) -
            β * (β ^ n * D.cbar) * (max (-y) 0 + m2 D) := by ring
      rw [key]
      linarith
  refine ⟨m0, fun y => ?_⟩
  have ht : Tendsto (fun n : ℕ => m0 - β ^ n * D.cbar * (max (-y) 0 + n * m2 D)) atTop (𝓝 m0) := by
    have h1 : Tendsto (fun n : ℕ => β ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one H.hβ0 H.hβ1
    have h2 : Tendsto (fun n : ℕ => (n : ℝ) * β ^ n) atTop (𝓝 0) :=
      tendsto_self_mul_const_pow_of_lt_one H.hβ0 H.hβ1
    have := (tendsto_const_nhds (x := m0)).sub
      (((h1.mul_const (D.cbar * max (-y) 0))).add (h2.mul_const (D.cbar * m2 D)))
    simp only [zero_mul, add_zero, sub_zero] at this
    refine this.congr ?_
    intro n; ring
  exact le_of_tendsto ht (Eventually.of_forall fun n => claim n y)

lemma Hyp.G_tendsto (H : Hyp D β V) (hβs : alphaStar D < (β : EReal)) :
    Tendsto (Gf D β V) (cocompact ℝ) atTop := by
  obtain ⟨m0, hm0⟩ := H.G_bdd_below hβs
  have hG : ∀ y, m0 - 0 * max (-y) 0 ≤ Gf D β V y := by intro y; simp [hm0 y]
  have hlow : ∀ y, Ff D β y + β * m0 ≤ Gf D β V y := by
    intro y; have := H.G_ge_F m0 0 le_rfl hG y; simpa using this
  apply tendsto_atTop_mono hlow
  exact (Ff_tendsto H hβs).atTop_add tendsto_const_nhds


lemma Hyp.exists_min (H : Hyp D β V) (hβs : alphaStar D < (β : EReal)) :
    ∃ S, ∀ x, Gf D β V S ≤ Gf D β V x := by
  have hev : ∀ᶠ y in cocompact ℝ, Gf D β V 0 < Gf D β V y :=
    (H.G_tendsto hβs).eventually (eventually_gt_atTop _)
  obtain ⟨t, ht, hts⟩ := mem_cocompact.1 hev
  have hK : IsCompact (insert 0 t) := ht.insert 0
  obtain ⟨a, _, ha⟩ := (H.lsc_G.lowerSemicontinuousOn _).exists_isMinOn
    (Set.insert_nonempty 0 t) hK
  refine ⟨a, fun x => ?_⟩
  by_cases hx : x ∈ insert 0 t
  · exact ha hx
  · have hx' : x ∈ tᶜ := fun h => hx (Set.mem_insert_of_mem _ h)
    have h1 : Gf D β V 0 < Gf D β V x := hts hx'
    have h2 : Gf D β V a ≤ Gf D β V 0 := ha (Set.mem_insert 0 t)
    linarith

lemma Hyp.sS_struct (H : Hyp D β V) (hβs : alphaStar D < (β : EReal)) (S : ℝ)
    (hS : ∀ x, Gf D β V S ≤ Gf D β V x) :
    sInf {x : ℝ | x ≤ S ∧ Gf D β V x ≤ D.K + Gf D β V S} ≤ S ∧
    Gf D β V (sInf {x : ℝ | x ≤ S ∧ Gf D β V x ≤ D.K + Gf D β V S}) ≤ D.K + Gf D β V S ∧
    (∀ x, x < sInf {x : ℝ | x ≤ S ∧ Gf D β V x ≤ D.K + Gf D β V S} → D.K + Gf D β V S < Gf D β V x) ∧
    (∀ x, sInf {x : ℝ | x ≤ S ∧ Gf D β V x ≤ D.K + Gf D β V S} ≤ x → ∀ y, x ≤ y →
      Gf D β V x ≤ D.K + Gf D β V y) := by
  set T := {x : ℝ | x ≤ S ∧ Gf D β V x ≤ D.K + Gf D β V S} with hT
  have hK := D.K_nonneg
  have hST : S ∈ T := ⟨le_rfl, by linarith⟩
  have hev : ∀ᶠ y in atBot, D.K + Gf D β V S < Gf D β V y :=
    ((H.G_tendsto hβs).mono_left atBot_le_cocompact).eventually (eventually_gt_atTop _)
  obtain ⟨R, hR⟩ := eventually_atBot.1 hev
  have hbdd : BddBelow T := by
    refine ⟨R, fun x hx => ?_⟩
    by_contra h; push Not at h
    have := hR x h.le; linarith [hx.2]
  have hclosed : IsClosed T :=
    isClosed_Iic.inter ((lowerSemicontinuous_iff_isClosed_preimage.1 H.lsc_G) _)
  have hmem : sInf T ∈ T := hclosed.csInf_mem ⟨S, hST⟩ hbdd
  set s := sInf T
  have hsS : s ≤ S := hmem.1
  have hGs : Gf D β V s ≤ D.K + Gf D β V S := hmem.2
  have hlt : ∀ x, x < s → D.K + Gf D β V S < Gf D β V x := by
    intro x hx
    have hxT : x ∉ T := notMem_of_lt_csInf hx hbdd
    by_contra h; push Not at h
    exact hxT ⟨by linarith, h⟩
  refine ⟨hsS, hGs, hlt, ?_⟩
  intro x hx y hxy
  have hGK := H.KConvex_G
  rcases le_or_gt x S with hxS | hxS
  · rcases eq_or_lt_of_le hx with h | h
    · rw [← h]; linarith [hS y]
    rcases eq_or_lt_of_le hxS with h' | h'
    · rw [h']; linarith [hS y]
    set l := (x - s) / (S - s)
    have hd : 0 < S - s := by linarith
    have hl0 : 0 < l := div_pos (by linarith) hd
    have hl1 : l < 1 := (div_lt_one hd).2 (by linarith)
    have hxl : (1 - l) * s + l * S = x := by simp only [l]; field_simp; ring
    have := hGK s S hsS l hl0 hl1
    rw [hxl] at this
    have := hS y
    nlinarith
  · rcases eq_or_lt_of_le hxy with h | h
    · rw [← h]; linarith
    set l := (x - S) / (y - S)
    have hd : 0 < y - S := by linarith
    have hl0 : 0 < l := div_pos (by linarith) hd
    have hl1 : l < 1 := (div_lt_one hd).2 (by linarith)
    have hxl : (1 - l) * S + l * y = x := by simp only [l]; field_simp; ring
    have := hGK S y (by linarith) l hl0 hl1
    rw [hxl] at this
    have := hS y
    nlinarith

lemma Hyp.policy_real (H : Hyp D β V) (s S : ℝ) (hsS : s ≤ S)
    (hS : ∀ x, Gf D β V S ≤ Gf D β V x)
    (hlt : ∀ x, x < s → D.K + Gf D β V S < Gf D β V x)
    (hge : ∀ x, s ≤ x → ∀ y, x ≤ y → Gf D β V x ≤ D.K + Gf D β V y) (x : ℝ) :
    (V x).toReal = D.K * (if 0 < sSPolicy s S x then 1 else 0) +
      Gf D β V (x + sSPolicy s S x) - D.cbar * x := by
  have hK := D.K_nonneg
  apply le_antisymm (H.R1 x _)
  obtain ⟨a, ha⟩ := H.R2 x
  rw [ha]
  by_cases hx : x < s
  · have hφ : (sSPolicy s S x : ℝ) = S - x := by
      simp only [sSPolicy, if_pos hx]; exact Real.coe_toNNReal _ (by linarith)
    have hpos : 0 < sSPolicy s S x := by
      have : (0:ℝ) < sSPolicy s S x := by rw [hφ]; linarith
      exact_mod_cast this
    rw [if_pos hpos, hφ, show x + (S - x) = S by ring]
    by_cases ha0 : 0 < a
    · rw [if_pos ha0]; linarith [hS (x + a)]
    · rw [if_neg ha0]
      have : (a : ℝ) = 0 := by
        have : a = 0 := le_antisymm (not_lt.1 ha0) bot_le
        rw [this]; rfl
      rw [this, add_zero]; linarith [hlt x hx]
  · push Not at hx
    have hφ : sSPolicy s S x = 0 := by simp only [sSPolicy, if_neg (not_lt.2 hx)]
    rw [hφ]
    simp only [lt_self_iff_false, if_false, mul_zero, zero_add, NNReal.coe_zero, add_zero]
    by_cases ha0 : 0 < a
    · rw [if_pos ha0]
      have := hge x hx (x + a) (by have : (0:ℝ) ≤ a := a.2; linarith)
      linarith
    · rw [if_neg ha0]
      have : (a : ℝ) = 0 := by
        have : a = 0 := le_antisymm (not_lt.1 ha0) bot_le
        rw [this]; rfl
      rw [this, add_zero]; linarith


lemma Hyp.modulus (H : Hyp D β V) (s A : ℝ) (hΛ : ∀ x, x ≤ s → (V x).toReal = A - D.cbar * x)
    (hR : ∀ x, s ≤ x → (V x).toReal = Lf D x + β * ev D V x) (Z : ℝ) (hZ : s ≤ Z)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ η > 0, ∀ z ∈ Set.Icc (s - 1) Z, ∀ t ∈ Set.Icc 0 η,
      |(V (z + t)).toReal - (V z).toReal| ≤ ε := by
  have hc := D.cbar_pos
  have hb0 := H.hβ0
  have hb1 : 0 < 1 - β := by linarith [H.hβ1]
  obtain ⟨C, hC⟩ := H.upper' (Z + 1)
  set B := C - D.cbar * (s - 1)
  have hvB : ∀ w, s - 1 ≤ w → w ≤ Z + 1 → (V w).toReal ≤ B := by
    intro w h1 h2; have := hC w h2; nlinarith
  have huc := (isCompact_Icc (a := s - 1) (b := Z + 1)).uniformContinuousOn_of_continuous
    (Lf_cont D).continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hL⟩ := huc (ε * (1 - β) / 2) (by positivity)
  set η := min (δ / 2) (min 1 (ε * (1 - β) / (4 * D.cbar))) with hη
  have hη0 : 0 < η := by positivity
  have hηδ : η ≤ δ / 2 := min_le_left _ _
  have hη1 : η ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hηε : η ≤ ε * (1 - β) / (4 * D.cbar) := (min_le_right _ _).trans (min_le_right _ _)
  set Sset := {r : ℝ | ∃ z ∈ Set.Icc (s - 1) Z, ∃ t ∈ Set.Icc 0 η,
    r = |(V (z + t)).toReal - (V z).toReal|}
  have hbdd : BddAbove Sset := by
    refine ⟨B, ?_⟩
    rintro r ⟨z, hz, t, ht, rfl⟩
    have h1 := hvB (z + t) (by linarith [hz.1, ht.1]) (by linarith [hz.2, ht.2])
    have h2 := hvB z hz.1 (by linarith [hz.2])
    have h3 : (0:ℝ) ≤ (V (z + t)).toReal := ENNReal.toReal_nonneg
    have h4 : (0:ℝ) ≤ (V z).toReal := ENNReal.toReal_nonneg
    rw [abs_le]; constructor <;> linarith
  have hsmem : s ∈ Set.Icc (s - 1) Z := ⟨by linarith, hZ⟩
  have h0mem : (0:ℝ) ∈ Set.Icc 0 η := ⟨le_rfl, hη0.le⟩
  have hne : Sset.Nonempty := ⟨_, s, hsmem, 0, h0mem, rfl⟩
  set M := sSup Sset
  have hmem : ∀ z ∈ Set.Icc (s - 1) Z, ∀ t ∈ Set.Icc 0 η,
      |(V (z + t)).toReal - (V z).toReal| ≤ M := fun z hz t ht => le_csSup hbdd ⟨z, hz, t, ht, rfl⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hmem s hsmem 0 h0mem)
  have key1 : ∀ z, s ≤ z → z ≤ Z → ∀ t ∈ Set.Icc 0 η,
      |(V (z + t)).toReal - (V z).toReal| ≤ ε * (1 - β) / 2 + β * (M + D.cbar * η) := by
    intro z hsz hzZ t ht
    rw [hR (z + t) (by linarith [ht.1]), hR z hsz]
    have hLd : |Lf D (z + t) - Lf D z| < ε * (1 - β) / 2 := by
      have := hL (z + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩ z ⟨by linarith, by linarith⟩
        (by rw [Real.dist_eq]; rw [show z + t - z = t by ring, abs_of_nonneg ht.1]; linarith [ht.2])
      rwa [Real.dist_eq] at this
    have hpt : ∀ᵐ d ∂D.μ, |(V (z + t - d)).toReal - (V (z - d)).toReal| ≤ M + D.cbar * η := by
      filter_upwards [ae_nonneg D] with d hd
      by_cases hzd : s - 1 ≤ z - d
      · have := hmem (z - d) ⟨hzd, by linarith⟩ t ht
        rw [show z - d + t = z + t - d by ring] at this
        linarith [mul_pos hc hη0]
      · push Not at hzd
        rw [hΛ (z + t - d) (by linarith [ht.2]), hΛ (z - d) (by linarith)]
        rw [show A - D.cbar * (z + t - d) - (A - D.cbar * (z - d)) = -(D.cbar * t) by ring,
          abs_neg, abs_of_nonneg (mul_nonneg hc.le ht.1)]
        have := mul_le_mul_of_nonneg_left ht.2 hc.le
        linarith
    have hev : |ev D V (z + t) - ev D V z| ≤ M + D.cbar * η := by
      unfold ev
      rw [← integral_sub (H.integ _) (H.integ _)]
      refine (abs_integral_le_integral_abs).trans ?_
      have := integral_mono_ae (((H.integ _).sub (H.integ _)).abs) (integrable_const (M + D.cbar * η)) hpt
      simpa using this
    have e : Lf D (z + t) + β * ev D V (z + t) - (Lf D z + β * ev D V z) =
        (Lf D (z + t) - Lf D z) + β * (ev D V (z + t) - ev D V z) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hb0]
    have := mul_le_mul_of_nonneg_left hev hb0
    linarith
  have key2 : ∀ z ∈ Set.Icc (s - 1) Z, ∀ t ∈ Set.Icc 0 η,
      |(V (z + t)).toReal - (V z).toReal| ≤ ε * (1 - β) / 2 + β * (M + D.cbar * η) + D.cbar * η := by
    intro z hz t ht
    have hpos : 0 ≤ β * (M + D.cbar * η) := mul_nonneg hb0 (by positivity)
    have hcη : 0 ≤ D.cbar * η := by positivity
    have hεp : 0 < ε * (1 - β) / 2 := by positivity
    by_cases hsz : s ≤ z
    · have := key1 z hsz hz.2 t ht; linarith
    push Not at hsz
    by_cases hzt : z + t ≤ s
    · rw [hΛ (z + t) hzt, hΛ z hsz.le,
        show A - D.cbar * (z + t) - (A - D.cbar * z) = -(D.cbar * t) by ring, abs_neg,
        abs_of_nonneg (mul_nonneg hc.le ht.1)]
      have := mul_le_mul_of_nonneg_left ht.2 hc.le
      linarith
    · push Not at hzt
      set t' := z + t - s
      have ht' : t' ∈ Set.Icc 0 η := ⟨by simp only [t']; linarith, by simp only [t']; linarith [ht.2]⟩
      have h1 := key1 s le_rfl hZ t' ht'
      rw [show s + t' = z + t by simp only [t']; ring] at h1
      have h2 : |(V s).toReal - (V z).toReal| ≤ D.cbar * η := by
        rw [hΛ s le_rfl, hΛ z hsz.le, show A - D.cbar * s - (A - D.cbar * z) = -(D.cbar * (s - z)) by ring,
          abs_neg, abs_of_nonneg (mul_nonneg hc.le (by linarith))]
        have : s - z ≤ η := by linarith [ht.2]
        exact mul_le_mul_of_nonneg_left this hc.le
      have := abs_sub_le ((V (z + t)).toReal) ((V s).toReal) ((V z).toReal)
      linarith
  have hMle : M ≤ ε * (1 - β) / 2 + β * (M + D.cbar * η) + D.cbar * η := by
    apply csSup_le hne
    rintro r ⟨z, hz, t, ht, rfl⟩
    exact key2 z hz t ht
  have hMε : M ≤ ε := by
    have h4 : D.cbar * η ≤ ε * (1 - β) / 4 := by
      have := mul_le_mul_of_nonneg_left hηε hc.le
      rw [show D.cbar * (ε * (1 - β) / (4 * D.cbar)) = ε * (1 - β) / 4 by field_simp] at this
      exact this
    have h5 : β * (D.cbar * η) ≤ D.cbar * η :=
      mul_le_of_le_one_left (by positivity) H.hβ1.le
    have e1 : β * (M + D.cbar * η) = β * M + β * (D.cbar * η) := by ring
    have e2 : (1 - β) * M = M - β * M := by ring
    have e3 : (1 - β) * ε = ε * (1 - β) := by ring
    have : (1 - β) * M ≤ (1 - β) * ε := by linarith
    exact le_of_mul_le_mul_left this hb1
  exact ⟨η, hη0, fun z hz t ht => (hmem z hz t ht).trans hMε⟩

lemma Hyp.continuous_of (H : Hyp D β V) (s A : ℝ)
    (hΛ : ∀ x, x ≤ s → (V x).toReal = A - D.cbar * x)
    (hR : ∀ x, s ≤ x → (V x).toReal = Lf D x + β * ev D V x) :
    Continuous (fun x => (V x).toReal) := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have hc := D.cbar_pos
  by_cases hx : x < s
  · refine ⟨min (s - x) (ε / (2 * D.cbar)), by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have hy1 : |y - x| < s - x := lt_of_lt_of_le hy (min_le_left _ _)
    have hy2 : |y - x| < ε / (2 * D.cbar) := lt_of_lt_of_le hy (min_le_right _ _)
    have hys : y ≤ s := by have := le_abs_self (y - x); linarith
    rw [hΛ y hys, hΛ x hx.le, show A - D.cbar * y - (A - D.cbar * x) = -(D.cbar * (y - x)) by ring,
      abs_neg, abs_mul, abs_of_pos hc]
    have := mul_lt_mul_of_pos_left hy2 hc
    rw [show D.cbar * (ε / (2 * D.cbar)) = ε / 2 by field_simp] at this
    linarith
  · push Not at hx
    obtain ⟨η, hη, hmod⟩ := H.modulus s A hΛ hR (x + 1) (by linarith) (ε / 2) (by positivity)
    refine ⟨min η (1 / 2), by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have hy1 : |y - x| < η := lt_of_lt_of_le hy (min_le_left _ _)
    have hy2 : |y - x| < 1 / 2 := lt_of_lt_of_le hy (min_le_right _ _)
    rcases le_total x y with hxy | hxy
    · have := hmod x ⟨by linarith, by linarith⟩ (y - x) ⟨by linarith,
        by rw [abs_of_nonneg (by linarith)] at hy1; linarith⟩
      rw [show x + (y - x) = y by ring] at this; linarith
    · have hyx : x - y < 1 / 2 := by rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hy2; exact hy2
      have hyx' : x - y < η := by rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hy1; exact hy1
      have := hmod y ⟨by linarith, by linarith⟩ (x - y) ⟨by linarith, hyx'.le⟩
      rw [show y + (x - y) = x by ring, abs_sub_comm] at this; linarith

lemma sS_lt_val {s S x : ℝ} (hx : x < s) (hsS : s ≤ S) :
    (sSPolicy s S x : ℝ) = S - x ∧ 0 < sSPolicy s S x := by
  have h : (sSPolicy s S x : ℝ) = S - x := by
    simp only [sSPolicy, if_pos hx]; exact Real.coe_toNNReal _ (by linarith)
  refine ⟨h, ?_⟩
  have : (0:ℝ) < sSPolicy s S x := by rw [h]; linarith
  exact_mod_cast this

lemma sS_ge_val {s S x : ℝ} (hx : s ≤ x) : sSPolicy s S x = 0 := by
  simp only [sSPolicy, if_neg (not_lt.2 hx)]

lemma Hyp.final (H : Hyp D β V) (hβs : alphaStar D < (β : EReal)) :
    Continuous (fun x => (V x).toReal) ∧
    ∃ s S : ℝ, s ≤ S ∧ ∀ x, V x = (inventoryMDP D).cost x (sSPolicy s S x) +
      ENNReal.ofReal β * ∫⁻ y, V y ∂((inventoryMDP D).q (x, sSPolicy s S x)) := by
  obtain ⟨S, hS⟩ := H.exists_min hβs
  obtain ⟨hsS, hGs, hlt, hge⟩ := H.sS_struct hβs S hS
  set s := sInf {x : ℝ | x ≤ S ∧ Gf D β V x ≤ D.K + Gf D β V S}
  have hpol := H.policy_real s S hsS hS hlt hge
  refine ⟨?_, s, S, hsS, fun x => H.equation_of_real x _ (hpol x)⟩
  have hc := D.cbar_pos
  have hK := D.K_nonneg
  set GS := Gf D β V S
  have hleft : ∀ x, x < s → (V x).toReal = D.K + GS - D.cbar * x := by
    intro x hx
    obtain ⟨h1, h2⟩ := sS_lt_val (S := S) hx hsS
    rw [hpol x, if_pos h2, h1, show x + (S - x) = S by ring, mul_one]
  have hright : ∀ x, s ≤ x → (V x).toReal = Lf D x + β * ev D V x := by
    intro x hx
    rw [hpol x, sS_ge_val hx]
    simp only [lt_self_iff_false, if_false, mul_zero, zero_add, NNReal.coe_zero, add_zero]
    unfold Gf; ring
  have hevlt : ∀ y, y < s → ev D V y = D.K + GS - D.cbar * y + D.cbar * m1 D := by
    intro y hy
    unfold ev
    have : ∫ d, (V (y - d)).toReal ∂D.μ = ∫ d, ((D.K + GS - D.cbar * y) + D.cbar * d) ∂D.μ := by
      apply integral_congr_ae
      filter_upwards [ae_nonneg D] with d hd
      rw [hleft (y - d) (by linarith)]; ring
    rw [this, integral_add (integrable_const _) ((integrable_id' D).const_mul _), integral_const,
      integral_const_mul]
    simp [m1]
  set Φ : ℝ → ℝ := fun y => D.cbar * y + Lf D y + β * (D.K + GS - D.cbar * y + D.cbar * m1 D)
  have hΦc : Continuous Φ := by
    simp only [Φ]
    exact ((continuous_const.mul continuous_id).add (Lf_cont D)).add
      (continuous_const.mul (((continuous_const.sub (continuous_const.mul continuous_id))).add
        continuous_const))
  have hΦ : D.K + GS ≤ Φ s := by
    apply ge_of_tendsto (hΦc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio s)))
    filter_upwards [self_mem_nhdsWithin] with y hy
    have := hlt y hy
    have e : Gf D β V y = Φ y := by simp only [Φ, Gf]; rw [hevlt y hy]
    linarith
  set J := D.K + GS - Gf D β V s
  set p0 := D.μ.real {0}
  have hevs : ev D V s = D.K + GS - D.cbar * s + D.cbar * m1 D - p0 * J := by
    unfold ev
    have : ∫ d, (V (s - d)).toReal ∂D.μ =
        ∫ d, (((D.K + GS - D.cbar * s) + D.cbar * d) - Set.indicator {0} (fun _ => J) d) ∂D.μ := by
      apply integral_congr_ae
      filter_upwards [ae_nonneg D] with d hd
      rcases eq_or_lt_of_le hd with h | h
      · rw [← h]; simp only [sub_zero, Set.indicator_of_mem (Set.mem_singleton (0:ℝ)), mul_zero, add_zero]
        rw [hright s le_rfl]; simp only [J]; unfold Gf; ring
      · rw [Set.indicator_of_notMem (by simp; exact h.ne'), hleft (s - d) (by linarith)]; ring
    have i1 : Integrable (fun d : ℝ => (D.K + GS - D.cbar * s) + D.cbar * d) D.μ :=
      (integrable_const _).add ((integrable_id' D).const_mul _)
    have e1 := integral_sub i1 ((integrable_const J).indicator (measurableSet_singleton (0:ℝ)))
    have e2 := integral_add (integrable_const (D.K + GS - D.cbar * s))
      ((integrable_id' D).const_mul D.cbar)
    beta_reduce at e1 e2
    rw [this, e1, e2, integral_const, integral_const_mul,
      integral_indicator_const J (measurableSet_singleton 0)]
    simp [m1, p0]
  have hGs_eq : Gf D β V s = Φ s - β * p0 * J := by
    simp only [Φ, Gf]; rw [hevs]; ring
  have hJ0 : 0 ≤ J := by simp only [J]; linarith
  have hp0 : 0 ≤ p0 := measureReal_nonneg
  have hp1 : p0 ≤ 1 := by
    simp only [p0]
    exact measureReal_le_one
  have hJ : J = 0 := by
    have h1 : J ≤ β * p0 * J := by simp only [J] at hGs_eq ⊢; linarith
    have h2 : β * p0 < 1 := by
      have := mul_le_mul_of_nonneg_left hp1 H.hβ0
      linarith [H.hβ1]
    nlinarith
  have hΛ : ∀ x, x ≤ s → (V x).toReal = (D.K + GS) - D.cbar * x := by
    intro x hx
    rcases eq_or_lt_of_le hx with h | h
    · rw [h, hright s le_rfl]
      have : Gf D β V s = D.K + GS := by simp only [J] at hJ; linarith
      have e : Lf D s + β * ev D V s = Gf D β V s - D.cbar * s := by unfold Gf; ring
      rw [e, this]
    · exact hleft x h
  exact H.continuous_of s (D.K + GS) hΛ hright

end FLA_ST

theorem solution (D : InventoryData) (β : ℝ) (hβ : β ∈ Set.Ico (0 : ℝ) 1)
    (hβs : alphaStar D < (β : EReal)) (V : ℝ → ℝ≥0∞) (hVm : Measurable V)
    (hVl : LowerSemicontinuous V) (hVf : ∀ x, V x ≠ ⊤) (hVK : KConvex D.K (fun x => (V x).toReal))
    (hle : ∀ x (a : ℝ≥0), V x ≤ (inventoryMDP D).cost x a +
        ENNReal.ofReal β * ∫⁻ y, V y ∂((inventoryMDP D).q (x, a)))
    (heq : ∀ x, ∃ a : ℝ≥0, V x = (inventoryMDP D).cost x a +
        ENNReal.ofReal β * ∫⁻ y, V y ∂((inventoryMDP D).q (x, a))) :
    Continuous (fun x => (V x).toReal) ∧
    ∃ s S : ℝ, s ≤ S ∧ ∀ x, V x = (inventoryMDP D).cost x (sSPolicy s S x) +
      ENNReal.ofReal β * ∫⁻ y, V y ∂((inventoryMDP D).q (x, sSPolicy s S x)) :=
  FLA_ST.Hyp.final ⟨hβ.1, hβ.2, hVm, hVl, hVf, hVK, hle, heq⟩ hβs
