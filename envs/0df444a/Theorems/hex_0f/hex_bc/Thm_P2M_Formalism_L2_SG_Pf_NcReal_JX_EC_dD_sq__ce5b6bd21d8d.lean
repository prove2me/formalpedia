-- Prove2me | Theorems.hex_0f.hex_bc.Thm_P2M_Formalism_L2_SG_Pf_NcReal_JX_EC_dD_sq__ce5b6bd21d8d
-- name    : P2M_Formalism_L2_SG_Pf_NcReal_JX_EC_dD_sq__ce5b6bd21d8d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T14:20:19.101554+00:00
-- url     : https://prove2.me/theorems/0fbcff09-1c43-5741-a693-307647f45382
-- title:
--   P2 M Formalism L2 SG Pf Nc Real JX EC d D sq  ce5b6bd21d8d: P2 M Formalism L2 SG Pf Nc Real JX EC d D sq  ce5b6bd21d8d
-- statement:
--   The P2 M Formalism L2 SG Pf Nc Real JX EC d D sq  ce5b6bd21d8d construction uses the P2 M Formalism L2 SG Pf Nc Real JX EC d D sq  ce5b6bd21d8d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealXECPfA.lean#L55-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealXECPfA.lean#L55-L56

import Definitions.hex_57.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXEC
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_c5.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXECPfA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.EC
open Formalism.QuantumDeterminants WlocSk.NB
open Formalism.MainNotions.BridgeCSB (Fil lieN adjH adjH_apply dg)
variable {k r : ℕ}

theorem P2M_Formalism_L2_SG_Pf_NcReal_JX_EC_dD_sq__ce5b6bd21d8d (j : Fin (k + 1)) : dD k j j * dD k j j = 1 := by sorry

alias «Formalism».«L2».«SG».«Pf».«NcReal».«JX».«EC».«dD_sq'» := P2M_Formalism_L2_SG_Pf_NcReal_JX_EC_dD_sq__ce5b6bd21d8d
