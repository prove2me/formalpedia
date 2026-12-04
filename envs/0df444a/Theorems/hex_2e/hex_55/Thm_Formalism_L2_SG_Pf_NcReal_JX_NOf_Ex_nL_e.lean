-- Prove2me | Theorems.hex_2e.hex_55.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_Ex_nL_e
-- name    : Formalism.L2.SG.Pf.NcReal.JX.NOf.Ex.nL_e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:33:53.39512+00:00
-- url     : https://prove2.me/theorems/2e55cd90-6d7d-5e53-b928-85b4e3064d8b
-- title:
--   Ex: n L e
-- statement:
--   The Ex construction uses the n L e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/PWOfInW.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/PWOfInW.lean#L55-L57

import Mathlib
import Definitions.hex_6e.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_InWLeft
import Definitions.hex_ba.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_PWOfInW
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Matrix
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.NOf Formalism.L2.SG.Pf.NcReal.JX.NOf.Ex
open Formalism.L2.SG.HidaSetting Formalism.MainNotions.S Formalism.L2.SG.Pf.NcReal.JX.NOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (X0 : Matrix (Fin D.R.rS) (Fin D.R.rS) D.host.E) (xs : Fin D.R.rS → (VS D).V)
  (M : Matrix (Fin D.R.rS) (Fin D.R.rS) D.host.E)

theorem Formalism.L2.SG.Pf.NcReal.JX.NOf.Ex.nL_e (a : Fin D.R.rS) : nL X X0 xs M (X.eX a) = nE X X0 a := by sorry
