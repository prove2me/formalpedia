-- Prove2me | solution 1 for Formalism.L2.SG.Pf.glue_constant_thirty_nine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:21:13.428984+00:00
-- url     : https://prove2.me/submissions/f844cd39-2b8e-4afe-a93d-a9ae70669d8e

import Mathlib
import Definitions.hex_53.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGDict
import Definitions.hex_64.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGDictPf
import Theorems.hex_ef.hex_78.Thm_Formalism_L2_SG_Pf_glue_thirty_nine_first
import Theorems.hex_e9.hex_b8.Thm_Formalism_L2_SG_Pf_sumSq_le_Hp_pow_39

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
namespace Formalism.L2.SG.Pf
theorem _root_.solution (k r : ℕ) : AssemblyConstantThirtyNine k r := by
  intro F _ _ _ E _ _ _ _ M hOK V _ _ H hrk hk P hR hex hHp R d0 hS
  exact ⟨glue_thirty_nine_first hOK hk hR.2.2.1 hex hHp hS, sumSq_le_Hp_pow_39 hOK hk hR.2.2.1 hex hHp hS _,
    sumSq_le_Hp_pow_39 hOK hk hR.2.2.1 hex hHp hS _⟩
end Formalism.L2.SG.Pf
