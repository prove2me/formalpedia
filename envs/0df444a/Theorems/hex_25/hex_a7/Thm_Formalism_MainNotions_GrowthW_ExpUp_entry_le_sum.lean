-- Prove2me | Theorems.hex_25.hex_a7.Thm_Formalism_MainNotions_GrowthW_ExpUp_entry_le_sum
-- name    : Formalism.MainNotions.GrowthW.ExpUp.entry_le_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:02:56.442376+00:00
-- url     : https://prove2.me/theorems/25a736fb-63af-539d-95b9-57e25d3f46b4
-- title:
--   Exp Up: entry le sum
-- statement:
--   The Exp Up construction uses the entry le sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/HaarCompactGrowth/ExpUpper.lean#L121-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/HaarCompactGrowth/ExpUpper.lean#L121-L150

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

theorem Formalism.MainNotions.GrowthW.ExpUp.entry_le_sum {X : Matrix (Fin m) (Fin m) ℂ} (hX : SUpper X) (i j : Fin m) :
    ‖X i j‖ ≤ ‖(NormedSpace.exp X) i j‖ + 1 + ∑ q ∈ range m, ‖(X ^ (q + 1 + 1)) i j‖ := by sorry
