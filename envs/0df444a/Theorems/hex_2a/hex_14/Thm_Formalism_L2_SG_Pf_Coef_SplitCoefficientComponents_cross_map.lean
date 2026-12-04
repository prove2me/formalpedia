-- Prove2me | Theorems.hex_2a.hex_14.Thm_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents_cross_map
-- name    : Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.cross_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:13:29.674228+00:00
-- url     : https://prove2.me/theorems/2a1483ac-122e-58d0-ab89-68f01f4ba449
-- title:
--   Split Coefficient Components: cross map
-- statement:
--   The Split Coefficient Components construction uses the cross map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CrossTranspose.lean#L79-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CrossTranspose.lean#L79-L84

import Mathlib
import Definitions.hex_46.hex_8d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CornerShOfKind
import Definitions.hex_08.hex_06.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CrossTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents
variable {K K' : Type*} [CommRing K] [CommRing K'] {r : ℕ}

theorem Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.cross_map (f : K →+* K') {A A' : Matrix (Fin (r + 1)) (Fin (r + 1)) K} (h : Cross A A') :
    Cross (A.map f) (A'.map f) := by sorry
