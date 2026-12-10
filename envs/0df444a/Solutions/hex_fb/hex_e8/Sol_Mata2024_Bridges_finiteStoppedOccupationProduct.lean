-- Prove2me | solution 1 for Mata2024.Bridges.finiteStoppedOccupationProduct
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:11:09.807119+00:00
-- url     : https://prove2.me/submissions/a39a0e1b-8dca-4d0c-8734-af3c1f388093

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (τ : Ω→WithTop ℝ≥0) (hmτ : Measurable (fun ω => (τ ω : ℝ≥0∞)))
    (X : ℝ≥0→Ω→ℝ) (V : Ω×ℝ→ℝ) (hmV : Measurable V)
    (hV : ∀ᵐ ω ∂P, ∀ t : ℝ, V (ω,t)=X t.toNNReal ω)
    (α C y : ℝ) (hα : 0 < α) (hC : 0≤C)
    (f : ℝ→ℝ) (hmf : Measurable f) (hf : ∀ x, ‖f x‖≤C) (u : ℝ≥0) :
    let Q := P.prod (volume.restrict (Ioc (0:ℝ) (u:ℝ)))
    let c (p : Ω×ℝ) := if (p.2.toNNReal : ℝ≥0∞) < (show ℝ≥0∞ from τ p.1) then
      Real.exp (-α*max 0 p.2) else 0
    occupation P α (fun t ω => y+X t ω) (fun ω => min (τ ω) (u:WithTop ℝ≥0)) f =
      ∫ p,c p*f (y+V p) ∂Q := by
  dsimp only
  let μ : Measure ℝ := volume.restrict (Ioc (0:ℝ) (u:ℝ))
  let c (p : Ω×ℝ) := if (p.2.toNNReal : ℝ≥0∞) < (show ℝ≥0∞ from τ p.1) then
    Real.exp (-α*max 0 p.2) else 0
  let F (p : Ω×ℝ) := c p*f (y+V p)
  have hc : Measurable c := Measurable.ite
    (measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_snd.real_toNNReal)
      (hmτ.comp measurable_fst))
    (Real.continuous_exp.measurable.comp ((measurable_const.max measurable_snd).const_mul (-α)))
    measurable_const
  have hc0 (p : Ω×ℝ) : 0≤c p ∧ c p≤1 := by
    unfold c
    split_ifs
    · exact ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (le_max_left _ _))⟩
    · exact ⟨le_rfl,zero_le_one⟩
  letI : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hI : Integrable F (P.prod μ) := (integrable_const C).mono'
    (hc.mul (hmf.comp (measurable_const.add hmV))).aestronglyMeasurable
    (ae_of_all _ (fun p => by
      change ‖c p*f (y+V p)‖ ≤ C
      rw [norm_mul,Real.norm_eq_abs (c p),abs_of_nonneg (hc0 p).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hc0 p).2).trans (hf _)))
  change occupation P α (fun t ω => y+X t ω) (fun ω => min (τ ω) (u:WithTop ℝ≥0)) f =
    ∫ p,F p ∂(P.prod μ)
  rw [integral_prod _ hI]
  unfold occupation
  apply integral_congr_ae
  filter_upwards [hV] with ω ho
  have E : (∫ t in Ici (0:ℝ), if (t.toNNReal:WithTop ℝ≥0) < min (τ ω) (u:WithTop ℝ≥0)
    then Real.exp (-α*t)*f (y+X t.toNNReal ω) else 0) = ∫ t in Ico (0:ℝ) (u:ℝ),F (ω,t) := by
    rw [← integral_indicator measurableSet_Ici,← integral_indicator measurableSet_Ico]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro t
    by_cases hz : 0≤t
    · have hTU : (t.toNNReal:WithTop ℝ≥0)<(u:WithTop ℝ≥0) ↔ t<(u:ℝ) := by
        rw [WithTop.coe_lt_coe,← NNReal.coe_lt_coe,Real.coe_toNNReal _ hz]
      have hTy : ((t.toNNReal:WithTop ℝ≥0) < τ ω) ↔
          ((t.toNNReal:ℝ≥0∞) < (show ℝ≥0∞ from τ ω)) := Iff.rfl
      by_cases hl : t<(u:ℝ) <;> by_cases ht : (t.toNNReal:WithTop ℝ≥0) < τ ω <;>
        simp only [indicator_apply,F,c,mem_Ici,mem_Ico,hz,hl,ht,hTU,lt_min_iff,
          true_and,and_true,and_false,false_and,if_true,if_false,max_eq_right hz,ho] <;>
        first
        | rw [if_pos (hTy.mp ht)]
        | rw [if_neg (hTy.not.mp ht),zero_mul]
        | rfl
    · simp [indicator_apply,hz]
  exact E.trans integral_Ico_eq_integral_Ioc
