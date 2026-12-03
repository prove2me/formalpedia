-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.OrArch.Ext.continuousAt_log_metric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T23:20:42.010399+00:00
-- url     : https://prove2.me/submissions/256ada74-be10-479f-9227-0a37c2012213

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_a2.hex_02.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplierLine
import Definitions.hex_1f.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsProjectStatement
import Definitions.hex_91.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsDenseNonvanishingStatement
import Definitions.hex_0c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinCoordsUnitValues
import Theorems.hex_69.hex_1d.Thm_GlobalTheory_CompanionTheory_Ar_OrArch_Ext_continuousAt_metric

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.OrArch GlobalTheory.CompanionTheory.Ar.OrArch.Ext
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.OrArch.Ext
theorem _root_.solution {σ : Type} (A : HermLine ι) (hA : IsSmoothHerm A) (c : (Σ k, ι k) → σ)
    {z : σ → ℂ} (hz : ∀ k, ∃ i, z (c ⟨k, i⟩) ≠ 0) :
    ContinuousAt (fun w : σ → ℂ => Real.log (A.h fun p => w (c p))) z := by
  have h1 : ContinuousAt (fun w : σ → ℂ => A.h fun p => w (c p)) z :=
    ContinuousAt.comp (g := A.h) (f := fun (w : σ → ℂ) p => w (c p)) (continuousAt_metric A hA hz)
      (continuous_pi fun p => continuous_apply _).continuousAt
  exact h1.log (A.pos _ hz).ne'
end GlobalTheory.CompanionTheory.Ar.OrArch.Ext
