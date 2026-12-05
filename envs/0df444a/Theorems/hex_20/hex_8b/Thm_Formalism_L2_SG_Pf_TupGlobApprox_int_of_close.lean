-- Prove2me | Theorems.hex_20.hex_8b.Thm_Formalism_L2_SG_Pf_TupGlobApprox_int_of_close
-- name    : Formalism.L2.SG.Pf.TupGlobApprox.int_of_close
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T22:59:16.634068+00:00
-- url     : https://prove2.me/theorems/208b1bbf-ec0c-5fc0-98a0-8d035997e3c9
-- title:
--   Tup Glob Approx: int of close
-- statement:
--   The Tup Glob Approx construction uses the int of close property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IsLoOfIntLow.lean#L44-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/IsLoOfIntLow.lean#L44-L52

import Definitions.hex_76.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SignTransposeTwisted
import Definitions.hex_87.hex_a6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsLoOfIntLow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupGlobApprox
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.Pf.ProdEApprox Formalism.L2.SG.Pf.PCount ValuativeRel

theorem Formalism.L2.SG.Pf.TupGlobApprox.int_of_close {K : Type*} [CommRing K] {I : Subring K} {n : ℕ} {a : Matrix (Fin n) (Fin n) K}
    (h : EntIn (lat I 1) (a - 1)) (i j : Fin n) : a i j ∈ I := by sorry
