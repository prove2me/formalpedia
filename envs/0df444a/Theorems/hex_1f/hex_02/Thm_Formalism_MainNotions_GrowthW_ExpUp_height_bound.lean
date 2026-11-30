-- Prove2me | Theorems.hex_1f.hex_02.Thm_Formalism_MainNotions_GrowthW_ExpUp_height_bound
-- name    : Formalism.MainNotions.GrowthW.ExpUp.height_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:02:57.150818+00:00
-- url     : https://prove2.me/theorems/1f02c006-a23f-5445-8f84-b520bd1f12dd
-- title:
--   Exp Up: height bound
-- statement:
--   The Exp Up construction uses the height bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/HaarCompactGrowth/ExpUpper.lean#L178-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/HaarCompactGrowth/ExpUpper.lean#L178-L211

import Definitions.hex_4c.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_Growth
import Definitions.hex_ff.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_HaarCompactGrowth_ExpUpper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GrowthW Formalism.MainNotions.GrowthW.ExpUp
open Formalism.MainNotions.GrowthW
variable {m : ℕ}

theorem Formalism.MainNotions.GrowthW.ExpUp.height_bound (hm : 0 < m) : ∀ h : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ X : Matrix (Fin m) (Fin m) ℂ, SUpper X →
    ∀ i j : Fin m, (j : ℕ) < i + h → ‖X i j‖ ≤ A * hsN (NormedSpace.exp X) ^ ((m + 1) ^ h) := by sorry
