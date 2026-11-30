-- Prove2me | Theorems.hex_01.hex_36.Thm_Gp91_GlobalTheory_TensForm_norm_hh_le
-- name    : Gp91.GlobalTheory.TensForm.norm_hh_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:42:06.115687+00:00
-- url     : https://prove2.me/theorems/013629e0-defd-5c28-81f8-1b64a55481cf
-- title:
--   Tens Form: norm hh le
-- statement:
--   The Tens Form construction uses the norm hh le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/TensorDecompositionParameters.lean#L83-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/TensorDecompositionParameters.lean#L83-L93

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_f0.hex_3d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorDecompositionParameters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open Gp91.GlobalTheory Gp91.GlobalTheory.TensForm
variable {k r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι]

theorem Gp91.GlobalTheory.TensForm.norm_hh_le (Γ : Matrix ι ι ℂ) (R : Rep k r) (x y : ι → R.H) (A B : ℝ)
    (hx : ∀ c, ‖x c‖ ≤ A) (hy : ∀ c, ‖y c‖ ≤ B) :
    ‖hh Γ R x y‖ ≤ (∑ i, ∑ j, ‖Γ i j‖) * (A * B) := by sorry
