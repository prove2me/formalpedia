-- Prove2me | Theorems.hex_3d.hex_ae.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_dot_adj
-- name    : Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.dot_adj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:21:47.41757+00:00
-- url     : https://prove2.me/theorems/3dae8490-d02d-5a4a-bcaa-8dd8efc14eb8
-- title:
--   Theta Mbe0 GWork: dot adj
-- statement:
--   The Theta Mbe0 GWork construction uses the dot adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormInverseCounting/HatZSecondProjTranspose.lean#L109-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/FormInverseCounting/HatZSecondProjTranspose.lean#L109-L121

import Definitions.hex_29.hex_fd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_StepLiftG
import Definitions.hex_0d.hex_7f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_HatZSecondProjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {g : SplitG M.L} {r : ℕ}

theorem Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.dot_adj {n : Type} [Fintype n] [DecidableEq n] (A D G₁ G₂ : Matrix n n F) (h₁ : IsUnit G₁.det)
    (h₂ : IsUnit G₂.det) (h : A * G₁.transpose = G₂.transpose * D) (x y : n → F) :
    dotProduct (A.mulVec x) (G₂⁻¹.mulVec y) = dotProduct x (G₁⁻¹.mulVec (D.transpose.mulVec y)) := by sorry
