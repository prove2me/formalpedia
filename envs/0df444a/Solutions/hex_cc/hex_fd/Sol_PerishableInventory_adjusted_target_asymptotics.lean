-- Prove2me | solution 1 for PerishableInventory.adjusted_target_asymptotics
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-14T04:07:53.918696+00:00
-- url     : https://prove2.me/submissions/b6b4e920-94b7-41df-b1bf-84a686938e65

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand
import Theorems.hex_02.hex_dc.Thm_PerishableInventory_adjusted_target_bound
import Theorems.hex_34.hex_82.Thm_PerishableInventory_shelf_life_asymptotics
import Theorems.hex_1c.hex_b0.Thm_PerishableInventory_newsvendor_lower_bound
import Theorems.hex_86.hex_b8.Thm_PerishableInventory_demandEnv_nonempty

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
open PerishableInventory

/-! `adjusted_target_asymptotics` (eq. (11), middle relation). Write `v(m) = (w / mh) ρ^m`,
`u₁(m) = sup_D (C₁/C* - 1)` and `u_adj(m) = sup_D (C(s_adj)/C* - 1)`. For `m ≥ 1`:
`u_adj ≤ v` by eq. (10) (`adjusted_target_bound`, with `B ≤ C*` and the last factor at most one),
and `u₁ ≤ u_adj` since `C₁ ≤ C(s_adj)` on any environment (`demandEnv_nonempty`). So
`|u_adj - v| ≤ |u₁ - v|`, and `u₁ ∼ v` (`shelf_life_asymptotics`) gives `u_adj ∼ v`. In the real
suprema, the terms of non-admissible `μ` are junk zeros; they are harmless since the suprema are
bounded above by `v(m)` and are nonnegative (the junk term of `μ = 0` is `0`). -/

/-- The adjusted target `s_adj` (eq. (9)) on the environment `S`. -/
noncomputable def ra_sadj {μ : Measure ℝ} (S : DemandEnv μ) (m : ℕ) (h p w : ℝ) : ℝ :=
  sInf {s : ℝ | 0 ≤ s ∧ p ≤ (p + h) * (μ (Set.Iic s)).toReal +
    (1 - p / (p + h)) / (1 - (p / (p + h)) ^ m) * w *
      (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ s}).toReal}

/-- `sup_D (C(s_adj)/C* - 1)`. -/
noncomputable def ra_ua (h p w : ℝ) (m : ℕ) : ℝ :=
  ⨆ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : μ (Set.Iio 0) = 0)
    (_ : Integrable id μ) (_ : optCost μ m h p w ≠ 0) (S : DemandEnv μ),
      (avgCost S m h p w (fun _ _ => ra_sadj S m h p w) / optCost μ m h p w).toReal - 1

/-- `sup_D (C₁/C* - 1)`. -/
noncomputable def ra_u1 (h p w : ℝ) (m : ℕ) : ℝ :=
  ⨆ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : μ (Set.Iio 0) = 0)
    (_ : Integrable id μ) (_ : optCost μ m h p w ≠ 0),
      (menuCost μ m h p w 1 / optCost μ m h p w).toReal - 1

lemma ra_nvCost_nonneg (μ : Measure ℝ) (h p : ℝ) (hh : 0 ≤ h) (hp : 0 ≤ p) :
    0 ≤ nvCost μ h p := by
  unfold nvCost mismatch
  exact integral_nonneg fun x => add_nonneg (mul_nonneg hh (le_max_left _ _))
    (mul_nonneg hp (le_max_left _ _))

lemma ra_menu_le_avg (μ : Measure ℝ) (m : ℕ) (h p w : ℝ) (S : DemandEnv μ) (s : ℝ) :
    menuCost μ m h p w 1 ≤ avgCost S m h p w (fun _ _ => s) := by
  unfold menuCost
  exact iInf_le_of_le S (iInf_le_of_le {s} (iInf_le_of_le (Finset.card_singleton s).le
    (iInf_le_of_le ⟨fun _ _ => s, fun _ => measurable_const⟩
      (iInf_le_of_le (fun _ _ => Finset.mem_singleton_self s) le_rfl))))

/-- `C(s_adj) ≤ (1 + v(m)) C*`, from eq. (10) and `B ≤ C*`. -/
lemma ra_avg_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 < w) (S : DemandEnv μ) :
    avgCost S m h p w (fun _ _ => ra_sadj S m h p w)
      ≤ (1 + ENNReal.ofReal (w / (m * h) * (p / (p + h)) ^ m)) * optCost μ m h p w := by
  have H := (adjusted_target_bound μ hμ hint m hm h p w hh hp hw.le S _ rfl).2
  have hB := newsvendor_lower_bound μ hμ hint m hm h p w hh hp hw.le
  have hB0 : 0 ≤ nvCost μ h p := ra_nvCost_nonneg μ h p hh.le hp.le
  have hρ0 : 0 < p / (p + h) := div_pos hp (add_pos hp hh)
  have hρ1 : p / (p + h) < 1 := (div_lt_one (add_pos hp hh)).2 (by linarith)
  have hpow : (p / (p + h)) ^ m ≤ (p / (p + h)) ^ (m - 1) :=
    pow_le_pow_of_le_one hρ0.le hρ1.le (Nat.sub_le m 1)
  have hpm1 : (p / (p + h)) ^ m < 1 := pow_lt_one₀ hρ0.le hρ1 (by omega)
  have hr1 : (1 - (p / (p + h)) ^ (m - 1)) / (1 - (p / (p + h)) ^ m) ≤ 1 :=
    (div_le_one (by linarith)).2 (by linarith)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hv0 : 0 ≤ w / (m * h) * (p / (p + h)) ^ m := by positivity
  have hY : w * nvCost μ h p / (m * h) * (p / (p + h)) ^ m *
      ((1 - (p / (p + h)) ^ (m - 1)) / (1 - (p / (p + h)) ^ m))
        ≤ w / (m * h) * (p / (p + h)) ^ m * nvCost μ h p := by
    have e : w * nvCost μ h p / (m * h) * (p / (p + h)) ^ m *
        ((1 - (p / (p + h)) ^ (m - 1)) / (1 - (p / (p + h)) ^ m))
          = w / (m * h) * (p / (p + h)) ^ m * nvCost μ h p *
            ((1 - (p / (p + h)) ^ (m - 1)) / (1 - (p / (p + h)) ^ m)) := by ring
    rw [e]
    exact mul_le_of_le_one_right (mul_nonneg hv0 hB0) hr1
  rw [tsub_le_iff_right] at H
  calc avgCost S m h p w (fun _ _ => ra_sadj S m h p w) ≤ _ := H
    _ ≤ ENNReal.ofReal (w / (m * h) * (p / (p + h)) ^ m * nvCost μ h p)
          + optCost μ m h p w := by
        gcongr ?_ + _
        exact ENNReal.ofReal_le_ofReal hY
    _ = ENNReal.ofReal (w / (m * h) * (p / (p + h)) ^ m) * ENNReal.ofReal (nvCost μ h p)
          + optCost μ m h p w := by
        rw [ENNReal.ofReal_mul hv0]
    _ ≤ ENNReal.ofReal (w / (m * h) * (p / (p + h)) ^ m) * optCost μ m h p w
          + optCost μ m h p w := by
        gcongr
    _ = (1 + ENNReal.ofReal (w / (m * h) * (p / (p + h)) ^ m)) * optCost μ m h p w := by
        ring

/-- The ratio `C(s_adj)/C*` is at most `1 + v(m)`. -/
lemma ra_ratio_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 < w) (S : DemandEnv μ) :
    avgCost S m h p w (fun _ _ => ra_sadj S m h p w) / optCost μ m h p w
      ≤ 1 + ENNReal.ofReal (w / (m * h) * (p / (p + h)) ^ m) :=
  ENNReal.div_le_of_le_mul (ra_avg_le μ hμ hint m hm h p w hh hp hw S)

/-- Each admissible term of `u_adj(m)` is at most `v(m)`. -/
lemma ra_term_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p)
    (hw : 0 < w) (S : DemandEnv μ) :
    (avgCost S m h p w (fun _ _ => ra_sadj S m h p w) / optCost μ m h p w).toReal - 1
      ≤ w / (m * h) * (p / (p + h)) ^ m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hv0 : 0 ≤ w / (m * h) * (p / (p + h)) ^ m := by positivity
  have hfin : (1 + ENNReal.ofReal (w / (m * h) * (p / (p + h)) ^ m)) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩
  have h2 := ENNReal.toReal_mono hfin (ra_ratio_le μ hμ hint m hm h p w hh hp hw S)
  rw [ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_ofReal hv0] at h2
  linarith

/-- The inner supremum for one `μ` is at most `v(m)`. -/
lemma ra_inner_le (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p) (hw : 0 < w)
    (μ : Measure ℝ) :
    (⨆ (_ : IsProbabilityMeasure μ) (_ : μ (Set.Iio 0) = 0)
      (_ : Integrable id μ) (_ : optCost μ m h p w ≠ 0) (S : DemandEnv μ),
        (avgCost S m h p w (fun _ _ => ra_sadj S m h p w) / optCost μ m h p w).toReal - 1)
      ≤ w / (m * h) * (p / (p + h)) ^ m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hv0 : 0 ≤ w / (m * h) * (p / (p + h)) ^ m := by positivity
  refine Real.iSup_le (fun hprob => Real.iSup_le (fun hμ => Real.iSup_le (fun hint =>
    Real.iSup_le (fun _ => Real.iSup_le (fun S => ?_) hv0) hv0) hv0) hv0) hv0
  have := hprob
  exact ra_term_le μ hμ hint m hm h p w hh hp hw S

lemma ra_ua_le (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p) (hw : 0 < w) :
    ra_ua h p w m ≤ w / (m * h) * (p / (p + h)) ^ m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hv0 : 0 ≤ w / (m * h) * (p / (p + h)) ^ m := by positivity
  unfold ra_ua
  exact Real.iSup_le (fun μ => ra_inner_le m hm h p w hh hp hw μ) hv0

lemma ra_bdd (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p) (hw : 0 < w) :
    BddAbove (Set.range (fun μ : Measure ℝ =>
      ⨆ (_ : IsProbabilityMeasure μ) (_ : μ (Set.Iio 0) = 0)
        (_ : Integrable id μ) (_ : optCost μ m h p w ≠ 0) (S : DemandEnv μ),
          (avgCost S m h p w (fun _ _ => ra_sadj S m h p w) / optCost μ m h p w).toReal - 1)) := by
  refine ⟨w / (m * h) * (p / (p + h)) ^ m, ?_⟩
  rintro _ ⟨ν, rfl⟩
  exact ra_inner_le m hm h p w hh hp hw ν

/-- An admissible term of `u_adj(m)` is at most `u_adj(m)`. -/
lemma ra_le_ua (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p) (hw : 0 < w)
    (μ : Measure ℝ) (hprob : IsProbabilityMeasure μ) (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (hne : optCost μ m h p w ≠ 0) (S : DemandEnv μ) :
    (avgCost S m h p w (fun _ _ => ra_sadj S m h p w) / optCost μ m h p w).toReal - 1
      ≤ ra_ua h p w m := by
  unfold ra_ua
  refine le_ciSup_of_le (ra_bdd m hm h p w hh hp hw) μ ?_
  rw [ciSup_pos hprob, ciSup_pos hμ, ciSup_pos hint, ciSup_pos hne]
  refine le_ciSup_of_le ⟨w / (m * h) * (p / (p + h)) ^ m, ?_⟩ S le_rfl
  rintro _ ⟨S', rfl⟩
  exact ra_term_le μ hμ hint m hm h p w hh hp hw S'

/-- `u_adj(m) ≥ 0`: the junk term of the zero measure is `0`. -/
lemma ra_ua_nonneg (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p) (hw : 0 < w) :
    0 ≤ ra_ua h p w m := by
  have hnp : ¬ IsProbabilityMeasure (0 : Measure ℝ) := fun hP => by
    have h1 : (0 : Measure ℝ) Set.univ = 1 := hP.measure_univ
    have h2 : (0 : Measure ℝ) Set.univ = 0 := by rw [Measure.coe_zero, Pi.zero_apply]
    rw [h2] at h1
    exact zero_ne_one h1
  have : IsEmpty (IsProbabilityMeasure (0 : Measure ℝ)) := ⟨hnp⟩
  unfold ra_ua
  refine le_ciSup_of_le (ra_bdd m hm h p w hh hp hw) (0 : Measure ℝ) ?_
  rw [Real.iSup_of_isEmpty]

/-- `u₁(m) ≤ u_adj(m)`. -/
lemma ra_u1_le_ua (m : ℕ) (hm : 1 ≤ m) (h p w : ℝ) (hh : 0 < h) (hp : 0 < p) (hw : 0 < w) :
    ra_u1 h p w m ≤ ra_ua h p w m := by
  have h0 := ra_ua_nonneg m hm h p w hh hp hw
  unfold ra_u1
  refine Real.iSup_le (fun μ => Real.iSup_le (fun hprob => Real.iSup_le (fun hμ =>
    Real.iSup_le (fun hint => Real.iSup_le (fun hne => ?_) h0) h0) h0) h0) h0
  have := hprob
  obtain ⟨S⟩ := demandEnv_nonempty μ
  have hfin : avgCost S m h p w (fun _ _ => ra_sadj S m h p w) / optCost μ m h p w ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩)
      (ra_ratio_le μ hμ hint m hm h p w hh hp hw S)
  have hle : (menuCost μ m h p w 1 / optCost μ m h p w).toReal ≤
      (avgCost S m h p w (fun _ _ => ra_sadj S m h p w) / optCost μ m h p w).toReal :=
    ENNReal.toReal_mono hfin (ENNReal.div_le_div_right (ra_menu_le_avg μ m h p w S _) _)
  have := ra_le_ua m hm h p w hh hp hw μ hprob hμ hint hne S
  linarith

theorem solution (h p w : ℝ) (hh : 0 < h) (hp : 0 < p) (hw : 0 < w) :
    Asymptotics.IsEquivalent atTop
      (fun m : ℕ => ⨆ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : μ (Set.Iio 0) = 0)
        (_ : Integrable id μ) (_ : optCost μ m h p w ≠ 0) (S : DemandEnv μ),
          (avgCost S m h p w (fun _ _ => sInf {s : ℝ | 0 ≤ s ∧ p ≤ (p + h) * (μ (Set.Iic s)).toReal +
              (1 - p / (p + h)) / (1 - (p / (p + h)) ^ m) * w *
                (S.P {ω | ∑ j ∈ Finset.range m, S.D j ω ≤ s}).toReal}) /
            optCost μ m h p w).toReal - 1)
      (fun m : ℕ => w / (m * h) * (p / (p + h)) ^ m) := by
  have H1 : Asymptotics.IsEquivalent atTop (ra_u1 h p w)
      (fun m : ℕ => w / (m * h) * (p / (p + h)) ^ m) :=
    shelf_life_asymptotics h p w hh hp hw
  show Asymptotics.IsEquivalent atTop (ra_ua h p w)
    (fun m : ℕ => w / (m * h) * (p / (p + h)) ^ m)
  unfold Asymptotics.IsEquivalent at H1 ⊢
  refine Asymptotics.IsBigO.trans_isLittleO ?_ H1
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hup := ra_ua_le m hm h p w hh hp hw
  have hlow := ra_u1_le_ua m hm h p w hh hp hw
  simp only [Pi.sub_apply, Real.norm_eq_abs, one_mul]
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  linarith
