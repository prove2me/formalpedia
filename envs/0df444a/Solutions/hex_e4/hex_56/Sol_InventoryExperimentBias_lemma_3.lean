-- Prove2me | solution 1 for InventoryExperimentBias.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:55:27.4375+00:00
-- url     : https://prove2.me/submissions/c2120ae4-55e9-4a10-8d56-466ab92ec9f8

import Definitions.hex_fc.hex_d8.Def_InventoryExperimentBias_AssumptionTwo

open InventoryExperimentBias MeasureTheory Filter Topology

universe u

private lemma total_pos {N T : ℕ} (M : System N T) (n : Fin N) : 0 < M.totalMargin n :=
  add_pos_of_pos_of_nonneg (sub_pos.mpr (M.price_gt_cost n)) (M.holdingCost_nonneg n)

private lemma support_ae {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {m a : ℝ} (h : HasUniformLaw P X m a) : ∀ᵐ ω ∂P, m - a ≤ X ω := by
  apply ae_of_ae_map h.1.aemeasurable (p := fun x => m - a ≤ x)
  rw [h.2, uniformMeasure, ae_iff, Measure.smul_apply]
  have hs : ∀ᵐ x ∂volume.restrict (Set.Icc (m - a) (m + a)), m - a ≤ x :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ hx => hx.1
  rw [ae_iff] at hs
  rw [hs, smul_zero]

theorem solution {N T : ℕ} (hN : 0 < N) (hT : 0 < T) {M : System N T}
    {Omega : Type u} [MeasurableSpace Omega] {R : InventoryRun M Omega}
    (hRun : IsInventoryRun R) (S : ScenarioOneData R)
    (hA1 : AssumptionOne S.uniform) (hA2 : AssumptionTwo S) :
    ∀ W n t, ∀ᵐ omega ∂(R.P), R.orderUpTo W n t omega = affineTarget S.uniform W n t := by
  intro W n t
  have hs : ∀ᵐ ω ∂(R.P), ∀ s, S.uniform.trueMean n s - S.uniform.range n s ≤ R.demand n s ω :=
    ae_all_iff.mpr fun s => support_ae (S.uniform.trueDemandLaw n s)
  filter_upwards [hs] with ω hω
  have hpos (s : Fin T) : 0 ≤ affineTarget S.uniform W n s := by
    have hp := mul_nonneg (S.uniform.range_pos n s).le (div_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr (S.policy.multiplier_margin W s n).le))
      (total_pos M n).le)
    unfold affineTarget
    linarith only [hp, hA1.1 W n s]
  obtain ⟨k,hk⟩ := t
  induction k with
  | zero =>
    rw [S.policy.orderUpTo_eq, hRun.initial_zero, max_eq_right (hpos _)]
  | succ k ih =>
    let s : Fin T := ⟨k, by omega⟩
    rw [S.policy.orderUpTo_eq, max_eq_right]
    change R.inventory W n (s.val + 1) ω ≤ _
    rw [hRun.lost_sales_transition, show R.orderUpTo W n s ω = _ from ih s.isLt]
    exact max_le (by linarith only [hω s, hA1.2 W n s hk]) (hpos _)
