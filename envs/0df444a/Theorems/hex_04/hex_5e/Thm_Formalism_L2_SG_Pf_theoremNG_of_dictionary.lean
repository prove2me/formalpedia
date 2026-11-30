-- Prove2me | Theorems.hex_04.hex_5e.Thm_Formalism_L2_SG_Pf_theoremNG_of_dictionary
-- name    : Formalism.L2.SG.Pf.theoremNG_of_dictionary
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:47:48.788249+00:00
-- url     : https://prove2.me/theorems/045ed696-0afd-5c3c-a51c-01bd2f7d9957
-- title:
--   Pf: theorem NG of dictionary
-- statement:
--   The Pf construction uses the theorem NG of dictionary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NGDictPf.lean#L941-L943
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/NGDictPf.lean#L941-L943

import Mathlib
import Definitions.hex_53.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGDict
import Definitions.hex_64.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGDictPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.MainNotions.BridgeLemma Formalism.MainNotions.KappaEndpoints Formalism.L2.SG.NGDict

theorem Formalism.L2.SG.Pf.theoremNG_of_dictionary (k r : ℕ) (hk : 4 * r + 7 ≤ k) (hD : DictAll k r) :
    Formalism.MainNotions.NonGenericAndKTwoTheorems.NonGenericLocalBound k r 39 := by sorry
