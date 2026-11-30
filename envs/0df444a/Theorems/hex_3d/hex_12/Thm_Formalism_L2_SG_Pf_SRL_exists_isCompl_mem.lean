-- Prove2me | Theorems.hex_3d.hex_12.Thm_Formalism_L2_SG_Pf_SRL_exists_isCompl_mem
-- name    : Formalism.L2.SG.Pf.SRL.exists_isCompl_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:45:17.011907+00:00
-- url     : https://prove2.me/theorems/3d12f3e6-3e8f-4de0-8d72-bd884805500d
-- title:
--   SRL: exists is Compl mem
-- statement:
--   The SRL construction uses the exists is Compl mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SRLiftGen.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SRLiftGen.lean#L13-L19

import Mathlib
import Definitions.hex_f2.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SRLiftGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SRL
open Matrix Module
variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

theorem Formalism.L2.SG.Pf.SRL.exists_isCompl_mem {U : Submodule k V} {e : V} (h : Disjoint U (k ∙ e)) :
    ∃ C : Submodule k V, IsCompl U C ∧ e ∈ C := by sorry
