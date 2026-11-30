-- Prove2me | Theorems.hex_34.hex_b4.Thm_Formalism_FourierDecayAlt_P_Mx2_vc_vcb
-- name    : Formalism.FourierDecayAlt.P.Mx2.vc_vcb
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T06:06:10.667722+00:00
-- url     : https://prove2.me/theorems/34b4abd1-194f-4a68-98bc-2270a31c5945
-- title:
--   Mx2: vc vcb
-- statement:
--   The Mx2 construction uses the vc vcb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelNablaStarRelations.lean#L246-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelNablaStarRelations.lean#L246-L247

import Definitions.hex_1d.hex_9c.Def_Formalism_HermitianCurvature_StatementM
import Definitions.hex_1c.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelNablaStarRelations
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt.M Formalism.FourierDecayAlt Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Mx2
variable {r : ℕ}

theorem Formalism.FourierDecayAlt.P.Mx2.vc_vcb (l m : Fin r) : (vc l : Var r) ≠ vcb m := by sorry
