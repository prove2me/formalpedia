-- Prove2me | Theorems.hex_26.hex_10.Thm_Formalism_L2_SG_Pf_NcReal_JX_EC_det_dL
-- name    : Formalism.L2.SG.Pf.NcReal.JX.EC.det_dL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T14:28:17.11535+00:00
-- url     : https://prove2.me/theorems/2610526d-ae0b-50d7-bfde-9616081d7e2c
-- title:
--   EC: det d L
-- statement:
--   The EC construction uses the det d L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealXECPfC.lean#L275-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealXECPfC.lean#L275-L278

import Definitions.hex_54.hex_12.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXECPfB
import Definitions.hex_5a.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXECPfC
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

theorem Formalism.L2.SG.Pf.NcReal.JX.EC.det_dL : LinearMap.det (dL (k := k) (r := r)) = ((Real.sqrt 2)⁻¹) ^ (2 * Fintype.card (CI k r)) := by sorry
