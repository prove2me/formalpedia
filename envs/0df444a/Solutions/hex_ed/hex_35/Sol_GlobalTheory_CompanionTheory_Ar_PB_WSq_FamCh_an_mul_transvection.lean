-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.WSq.FamCh.an_mul_transvection
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T09:49:00.760353+00:00
-- url     : https://prove2.me/submissions/058e547d-855d-4caf-b5b0-8850a3d33d51

import Mathlib
import Definitions.hex_cb.hex_60.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BasePartFlagPt
import Definitions.hex_37.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseVectorProperties
import Definitions.hex_68.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LiftToLogResolutionAnalytic
import Definitions.hex_5d.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticSpaceNonempty
import Definitions.hex_e5.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAnalyticProjectionBijective
import Definitions.hex_af.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFunctorialHolomorphic
import Definitions.hex_05.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentPluckerOrbit
import Definitions.hex_f6.hex_29.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPointInMultiprojectivePoints
import Definitions.hex_28.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentTwistedResolutionThirdStatement
import Definitions.hex_9b.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BaseChartHolomorphicCompositionStatement
import Definitions.hex_c6.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentArithVarietyFirstStatement
import Definitions.hex_55.hex_48.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentTwistedResolutionFifth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.FamCh
variable {N : ℕ} {e : ℕ} {V : Set (Fin e → ℂ)}
theorem solution {h : (Fin e → ℂ) → Matrix (Fin N) (Fin N) ℂ}
    (hh : ∀ r s, AnalyticOnNhd ℂ (fun u => h u r s) V) (ca cb : Fin N) {t : (Fin e → ℂ) → ℂ}
    (ht : AnalyticOnNhd ℂ t V) (r s : Fin N) :
    AnalyticOnNhd ℂ (fun u => (h u * (1 + Matrix.single cb ca (t u))) r s) V := by
  have hsum : ∀ {α : Type} {s : Finset α} {f : α → (Fin e → ℂ) → ℂ},
      (∀ i ∈ s, AnalyticOnNhd ℂ (f i) V) → AnalyticOnNhd ℂ (fun u => ∑ i ∈ s, f i u) V := by
    intro α s f h
    have := Finset.analyticOnNhd_sum s h
    have e : (fun u => ∑ i ∈ s, f i u) = ∑ i ∈ s, f i := by
      funext u; simp [Finset.sum_apply]
    rw [e]; exact this
  simp only [Matrix.mul_apply]
  refine hsum fun k _ => ?_
  have h2 : AnalyticOnNhd ℂ (fun u => (1 + Matrix.single cb ca (t u) : Matrix (Fin N) (Fin N) ℂ) k s) V := by
    have : ∀ u, (1 + Matrix.single cb ca (t u) : Matrix (Fin N) (Fin N) ℂ) k s
        = (if k = s then 1 else 0) + (if k = cb ∧ s = ca then t u else 0) := by
      intro u
      simp [Matrix.one_apply, Matrix.single_apply, Matrix.add_apply]
      split_ifs <;> first | rfl | (exfalso; simp_all [eq_comm])
    simp_rw [this]
    refine AnalyticOnNhd.add (fun _ _ => analyticAt_const) ?_
    by_cases hc : k = cb ∧ s = ca
    · simpa [hc] using ht
    · simp only [hc, if_false]
      exact fun _ _ => analyticAt_const
  exact (hh r k).mul h2
