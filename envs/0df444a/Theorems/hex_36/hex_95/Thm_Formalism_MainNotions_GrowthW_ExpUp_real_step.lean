-- Prove2me | Theorems.hex_36.hex_95.Thm_Formalism_MainNotions_GrowthW_ExpUp_real_step
-- name    : Formalism.MainNotions.GrowthW.ExpUp.real_step
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:16:29.115001+00:00
-- url     : https://prove2.me/theorems/36953e3d-eb28-511c-b682-05e6867948cb
-- title:
--   Exp Up: real step
-- statement:
--   The Exp Up construction uses the real step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/HaarCompactGrowth/ExpUpper.lean#L152-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/HaarCompactGrowth/ExpUpper.lean#L152-L176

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

theorem Formalism.MainNotions.GrowthW.ExpUp.real_step {N A : ℝ} {e m : ℕ} (hN : 1 ≤ N) (hA : 0 ≤ A) (he : 1 ≤ e) :
    N + 1 + (m : ℝ) * ((m : ℝ) ^ m * (1 + A * N ^ e) ^ (m + 1)) ≤
      (2 + (m : ℝ) ^ (m + 1) * (1 + A) ^ (m + 1)) * N ^ (e * (m + 1)) := by sorry
