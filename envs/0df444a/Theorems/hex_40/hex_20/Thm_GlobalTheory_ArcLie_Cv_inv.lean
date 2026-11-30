-- Prove2me | Theorems.hex_40.hex_20.Thm_GlobalTheory_ArcLie_Cv_inv
-- name    : GlobalTheory.ArcLie.Cv.inv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:23:23.000767+00:00
-- url     : https://prove2.me/theorems/4020918c-c8be-5ff5-954c-b0ab09b16efc
-- title:
--   Cv: inv
-- statement:
--   The Cv construction uses the inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/FrameMatrixHasSum.lean#L67-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/FrameMatrixHasSum.lean#L67-L75

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_99.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HolomorphicHomDetermined
import Definitions.hex_9a.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DerivativeAlongTangentCombinationModuli
import Definitions.hex_33.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0OfIsPullback
import Definitions.hex_90.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameMatrixHasSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcLie
open Filter GlobalTheory.Conv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped LaurentSeries
variable {Ω : Type} (p : Ω → ℂ)
variable {p}

theorem GlobalTheory.ArcLie.Cv.inv {s : ℂ⸨X⸩} {x : Ω → ℂ} (h : Cv p s x) (h0 : s ≠ 0) :
    (∀ᶠ ω in high p, x ω ≠ 0) ∧ Cv p s⁻¹ (fun ω => (x ω)⁻¹) := by sorry
