-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Ar_Giv_Rate_mInt_congr___392a4a9ee1d7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:55:40.634845+00:00
-- url     : https://prove2.me/submissions/dba173d4-2ec1-48ca-8909-0797f00636dd

import Mathlib
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_33.hex_3d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasure
import Definitions.hex_85.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MaMeasureEqOfConst
import Definitions.hex_a7.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TailBoundStatementHolds
import Definitions.hex_30.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConvergenceRateStatementHolds
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.Rate
namespace GlobalTheory.CompanionTheory.Ar.Giv.Rate
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    (Φ Ψ : Fin e → LocPot X) (h : ∀ i, (Φ i).φ = (Ψ i).φ) (g : X → ℝ) :
    mInt A Φ g = mInt A Ψ g := by
  have hD : locDens A Φ = locDens A Ψ := by
    funext j y
    simp only [locDens, h]
  unfold mInt integralWith
  rw [hD]
end GlobalTheory.CompanionTheory.Ar.Giv.Rate
