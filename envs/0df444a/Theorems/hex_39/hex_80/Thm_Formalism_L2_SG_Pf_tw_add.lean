-- Prove2me | Theorems.hex_39.hex_80.Thm_Formalism_L2_SG_Pf_tw_add
-- name    : Formalism.L2.SG.Pf.tw_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:46:38.807175+00:00
-- url     : https://prove2.me/theorems/39802e49-9942-41c4-9a5d-670ba899ce3b
-- title:
--   Pf: tw add
-- statement:
--   The Pf construction uses the tw add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SupportLoc.lean#L350-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SupportLoc.lean#L350-L355

import Definitions.hex_e2.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_SupportG
import Definitions.hex_17.hex_af.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SupportLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Matrix NumberField IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups ValuativeRel
open scoped BigOperators
variable {D : Formalism.BasicNotions.D7}

theorem Formalism.L2.SG.Pf.tw_add (p : PlF D) (m n : ℕ) : tw p (m + n) = tw p m * tw p n := by sorry
