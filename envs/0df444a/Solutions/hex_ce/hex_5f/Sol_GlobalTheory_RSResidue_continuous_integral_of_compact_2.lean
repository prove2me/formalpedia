-- Prove2me | solution 2 for GlobalTheory.RSResidue.continuous_integral_of_compact
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T05:26:10.431113+00:00
-- url     : https://prove2.me/submissions/1240c566-ccbe-4571-bdea-0677bbaffbc6

import Mathlib
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_82.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TsumRsPsiEqTsumNeZero
import Definitions.hex_dc.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothSpanLeMspan
import Definitions.hex_82.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MspanLeBddForms
import Definitions.hex_0a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ApplyScalar
import Definitions.hex_3e.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousIntegralOfCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CuspRep GlobalTheory.UnitaryBC GroundTheory.Global.IdeleGroup Formalism.L2.Host
open GlobalTheory.RSTheta GlobalTheory.ShortVecDecay GlobalTheory.Petersson GlobalTheory.CuspQuot GlobalTheory.ThetaPoisson GroundTheory.Global GlobalTheory.RSThetaLow
open GroundTheory.Automorphic.GJMatrix
open scoped nonZeroDivisors ComplexConjugate
open GlobalTheory GlobalTheory.RSResidue
theorem solution {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasureOnCompacts ν] {K : Set Y} (hK : IsCompact K)
    {F : X → Y → ℂ} (hF : Continuous fun p : X × Y => F p.1 p.2) (h0 : ∀ x, ∀ y ∉ K, F x y = 0) :
    Continuous fun x => ∫ y, F x y ∂ν := by
  have hint : ∀ x, Integrable (F x) ν := fun x =>
    (hF.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK (fun y hy => h0 x y hy))
  have e : ∀ x, ∫ y, F x y ∂ν = ∫ y in K, F x y ∂ν := fun x =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => h0 x y hy)).symm
  rw [continuous_iff_continuousAt]
  intro x0
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  set m := ν.real K with hm
  have hm0 : 0 ≤ m := measureReal_nonneg
  set δ := ε / (m + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have key : ∀ᶠ x in 𝓝 x0, ∀ y ∈ K, dist (F x y) (F x0 y) < δ := by
    apply hK.eventually_forall_of_forall_eventually
    intro y _
    have c1 : ContinuousAt (fun z : X × Y => F z.1 z.2) (x0, y) := hF.continuousAt
    have c2 : ContinuousAt (fun z : X × Y => F x0 z.2) (x0, y) :=
      (hF.comp (continuous_const.prodMk continuous_snd)).continuousAt
    have e1 := (Metric.tendsto_nhds.mp c1) (δ / 2) (by positivity)
    have e2 := (Metric.tendsto_nhds.mp c2) (δ / 2) (by positivity)
    filter_upwards [e1, e2] with z h1 h2
    calc dist (F z.1 z.2) (F x0 z.2) ≤ dist (F z.1 z.2) (F x0 y) + dist (F x0 z.2) (F x0 y) :=
          dist_triangle_right _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add h1 h2
      _ = δ := by ring
  filter_upwards [key] with x hx
  rw [e x, e x0, dist_eq_norm, ← integral_sub (hint x).integrableOn (hint x0).integrableOn]
  calc ‖∫ y in K, F x y - F x0 y ∂ν‖ ≤ δ * m :=
        norm_setIntegral_le_of_norm_le_const hK.measure_lt_top
          (fun y hy => by rw [← dist_eq_norm]; exact (hx y hy).le)
    _ < ε := by
        rw [hδ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
