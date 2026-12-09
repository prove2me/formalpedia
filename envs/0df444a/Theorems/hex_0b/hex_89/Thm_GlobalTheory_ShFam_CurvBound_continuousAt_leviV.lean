-- Prove2me | Theorems.hex_0b.hex_89.Thm_GlobalTheory_ShFam_CurvBound_continuousAt_leviV
-- name    : GlobalTheory.ShFam.CurvBound.continuousAt_leviV
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T17:42:17.809127+00:00
-- url     : https://prove2.me/theorems/0b89c3a9-d40e-5b4e-90ee-4b86b56ffc84
-- title:
--   Curv Bound: continuous At levi V
-- statement:
--   The Curv Bound construction uses the continuous At levi V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DdcLogNormBoundedByKaehler.lean#L53-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DdcLogNormBoundedByKaehler.lean#L53-L66

import Mathlib
import Definitions.hex_18.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalBoundaryMetricData
import Definitions.hex_ce.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DdcLogNormBoundedByKaehler
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open TopologicalSpace Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.CurvBound
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.L2DbarEstimates

theorem GlobalTheory.ShFam.CurvBound.continuousAt_leviV {d : ℕ} {g : V d → ℂ} {x : V d} (hg : ContDiffAt ℝ 2 g x) (ξ : Fin d → ℂ) :
    ContinuousAt (fun q : V d × (Fin d → ℂ) => leviV d g q.1 q.2) (x, ξ) := by sorry
