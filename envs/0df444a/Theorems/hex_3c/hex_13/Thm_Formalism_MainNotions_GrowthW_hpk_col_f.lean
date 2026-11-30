-- Prove2me | Theorems.hex_3c.hex_13.Thm_Formalism_MainNotions_GrowthW_hpk_col_f
-- name    : Formalism.MainNotions.GrowthW.hpk_col_f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:03:18.25088+00:00
-- url     : https://prove2.me/theorems/3c138e4f-b048-57fd-b6bc-b2d8c9f37788
-- title:
--   Growth W: hpk col f
-- statement:
--   The Growth W construction uses the hpk col f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/BesselIntegrability/LieNUpper.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/BesselIntegrability/LieNUpper.lean#L11-L14

import Definitions.hex_4c.hex_b0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_Growth
import Definitions.hex_4d.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselIntegrability_LieNUpper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GrowthW
open Formalism.QuantumDeterminants

theorem Formalism.MainNotions.GrowthW.hpk_col_f {k r : ℕ} (l j : Fin (2 * r + k + 1)) (hj : r + k < j.val) :
    Hpk k r l j = if l.val + j.val = 2 * r + k then 1 else 0 := by sorry
