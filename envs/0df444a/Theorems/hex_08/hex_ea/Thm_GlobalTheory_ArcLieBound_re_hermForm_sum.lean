-- Prove2me | Theorems.hex_08.hex_ea.Thm_GlobalTheory_ArcLieBound_re_hermForm_sum
-- name    : GlobalTheory.ArcLieBound.re_hermForm_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:09:06.676881+00:00
-- url     : https://prove2.me/theorems/08ea4211-a62d-549d-aa4e-2e09933c1f71
-- title:
--   Arc Lie Bound: re herm Form sum
-- statement:
--   The Arc Lie Bound construction uses the re herm Form sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormDiagTangentUnitFrameHolomorphicArcLe.lean#L32-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormDiagTangentUnitFrameHolomorphicArcLe.lean#L32-L45

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_c0.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CabsDiagEqOne
import Definitions.hex_9a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolArcNilpotent
import Definitions.hex_d4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HermFormSumSmul
import Definitions.hex_36.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormDiagTangentUnitFrameHolomorphicArcLe
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries Matrix
open GlobalTheory GlobalTheory.ArcLieBound

theorem GlobalTheory.ArcLieBound.re_hermForm_sum {g : ℕ} (Hm : Matrix (Fin g) (Fin g) ℂ) (p : Fin g → Fin g → ℂ)
    (h1 : ∀ k l, (hermForm Hm (p k) (p l)).im = 0) (u : Fin g → ℂ) :
    (hermForm Hm (∑ j, u j • p j) (∑ j, u j • p j)).re =
      (fun j => (u j).re) ⬝ᵥ (Matrix.of fun k l => (hermForm Hm (p k) (p l)).re) *ᵥ (fun j => (u j).re) +
      (fun j => (u j).im) ⬝ᵥ (Matrix.of fun k l => (hermForm Hm (p k) (p l)).re) *ᵥ (fun j => (u j).im) := by sorry
