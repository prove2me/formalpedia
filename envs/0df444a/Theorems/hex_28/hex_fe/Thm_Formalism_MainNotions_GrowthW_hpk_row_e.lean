-- Prove2me | Theorems.hex_28.hex_fe.Thm_Formalism_MainNotions_GrowthW_hpk_row_e
-- name    : Formalism.MainNotions.GrowthW.hpk_row_e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:13:39.342375+00:00
-- url     : https://prove2.me/theorems/28fed200-43dd-425f-bf71-6fab799c7b71
-- title:
--   Growth W: hpk row e
-- statement:
--   The Growth W construction uses the hpk row e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/BesselIntegrability/LieNUpper.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BesselDecayBounds/BesselIntegrability/LieNUpper.lean#L16-L19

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

theorem Formalism.MainNotions.GrowthW.hpk_row_e {k r : ℕ} (p l : Fin (2 * r + k + 1)) (hp : p.val < r) :
    Hpk k r p l = if p.val + l.val = 2 * r + k then 1 else 0 := by sorry
