-- Prove2me | Theorems.hex_0a.hex_95.Thm_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents_corner_sandwich
-- name    : Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.corner_sandwich
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:11:05.138543+00:00
-- url     : https://prove2.me/theorems/0a95097d-e574-5c89-a10c-f692e568b2b7
-- title:
--   Split Coefficient Components: corner sandwich
-- statement:
--   The Split Coefficient Components construction uses the corner sandwich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/UnipotentMatrixMapSecondComponent.lean#L15-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/UnipotentMatrixMapSecondComponent.lean#L15-L33

import Mathlib
import Definitions.hex_f0.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CornerRight
import Definitions.hex_08.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_CompOfMemR
import Definitions.hex_ad.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_UnipotentMatrixMapSecondComponent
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
variable {K : Type*} [CommRing K] {r : ℕ}

theorem Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.corner_sandwich (A B : Matrix (Fin (r + 1)) (Fin (r + 1)) K)
    (hA : ∀ i, A i (Fin.last r) = if i = Fin.last r then 1 else 0)
    (hB : ∀ j, B (Fin.last r) j = if j = Fin.last r then 1 else 0) (c : K) :
    A * cornerM (r := r) c * B = cornerM c := by sorry
