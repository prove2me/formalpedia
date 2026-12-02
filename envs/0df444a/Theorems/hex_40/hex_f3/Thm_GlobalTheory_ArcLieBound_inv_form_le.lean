-- Prove2me | Theorems.hex_40.hex_f3.Thm_GlobalTheory_ArcLieBound_inv_form_le
-- name    : GlobalTheory.ArcLieBound.inv_form_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:09:19.720395+00:00
-- url     : https://prove2.me/theorems/40f38cf8-599e-5d71-b80c-98d9c8776989
-- title:
--   Arc Lie Bound: inv form le
-- statement:
--   The Arc Lie Bound construction uses the inv form le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormDiagTangentUnitFrameHolomorphicArcLe.lean#L16-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormDiagTangentUnitFrameHolomorphicArcLe.lean#L16-L30

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_c0.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CabsDiagEqOne
import Definitions.hex_9a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolArcNilpotent
import Definitions.hex_d4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HermFormSumSmul
import Definitions.hex_36.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormDiagTangentUnitFrameHolomorphicArcLe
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

theorem GlobalTheory.ArcLieBound.inv_form_le {g : ℕ} {Y₀ Y G₀ G : Matrix (Fin g) (Fin g) ℝ} (h₀ : Y₀.PosDef) (hG₀ : G₀ * Y₀ = 1)
    (hG : G * Y = 1) (hle : ∀ x, x ⬝ᵥ Y₀ *ᵥ x ≤ x ⬝ᵥ Y *ᵥ x) (a : Fin g → ℝ) : a ⬝ᵥ G *ᵥ a ≤ a ⬝ᵥ G₀ *ᵥ a := by sorry
