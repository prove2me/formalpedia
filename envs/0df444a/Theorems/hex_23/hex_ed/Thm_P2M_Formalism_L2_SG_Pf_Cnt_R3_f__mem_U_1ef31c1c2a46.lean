-- Prove2me | Theorems.hex_23.hex_ed.Thm_P2M_Formalism_L2_SG_Pf_Cnt_R3_f__mem_U_1ef31c1c2a46
-- name    : P2M_Formalism_L2_SG_Pf_Cnt_R3_f__mem_U_1ef31c1c2a46
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:29:57.823267+00:00
-- url     : https://prove2.me/theorems/23ed84ba-0706-58d9-abaf-622d7f084103
-- title:
--   P2 M Formalism L2 SG Pf Cnt R3 f  mem U 1ef31c1c2a46: P2 M Formalism L2 SG Pf Cnt R3 f  mem U 1ef31c1c2a46
-- statement:
--   The P2 M Formalism L2 SG Pf Cnt R3 f  mem U 1ef31c1c2a46 construction uses the P2 M Formalism L2 SG Pf Cnt R3 f  mem U 1ef31c1c2a46 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/SecondFlagXsLeBigBlock.lean#L64-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/SecondFlagXsLeBigBlock.lean#L64-L65

import Definitions.hex_72.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_MemInvCoeIdeal
import Definitions.hex_21.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_SecondFlagXsLeBigBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module IsDedekindDomain Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.CntLocal
open Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.Cnt.R3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : Formalism.BasicNotions.D7) {T T' : D.host.E} (F0 : FlagG (VS D) D.R.rS T) (F' : LFlag (VS D) D.R.rS T')

theorem P2M_Formalism_L2_SG_Pf_Cnt_R3_f__mem_U_1ef31c1c2a46 (i : Fin (D.R.rS + 1)) : F'.fl.fvec i ∈ UPair D F0 F' := by sorry

alias «Formalism».«L2».«SG».«Pf».«Cnt».«R3».«f'_mem_U» := P2M_Formalism_L2_SG_Pf_Cnt_R3_f__mem_U_1ef31c1c2a46
