-- Prove2me | Theorems.hex_32.hex_ad.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUL_mk_sub_extL
-- name    : Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUL.mk_sub_extL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:39:30.399408+00:00
-- url     : https://prove2.me/theorems/32ad6541-8593-5de9-89b9-3802e33f3968
-- title:
--   Loc Cnt UL: mk sub ext L
-- statement:
--   The Loc Cnt UL construction uses the mk sub ext L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/CornerDeterminantCounts/MulVecMemHeadColsU.lean#L346-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/CornerDeterminantCounts/MulVecMemHeadColsU.lean#L346-L349

import Definitions.hex_81.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_CornerDeterminantCounts_ThetaMbeU
import Definitions.hex_13.hex_8f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_Common
import Definitions.hex_eb.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_CornerDeterminantCounts_MulVecMemHeadColsU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.style.haveILetI false
open scoped Matrix
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUL
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {r : ℕ}
variable {Z₁ Z₂ : M.Mat (r + 1)} {Y₁ Y₂ : M.Mat r} {al₁ al₂ : Fin r → M.R}
  (hY₁ : ∀ a b : Fin r, Y₁.Z a b = Z₁.Z a.castSucc b.castSucc)
  (hal₁ : ∀ a : Fin r, al₁ a = Z₁.Z (Fin.last r) a.castSucc)
  (hY₂ : ∀ a b : Fin r, Y₂.Z a b = Z₂.Z a.castSucc b.castSucc)
  (hal₂ : ∀ a : Fin r, al₂ a = Z₂.Z (Fin.last r) a.castSucc)
include hY₁ hal₁

theorem Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUL.mk_sub_extL (v : Fin (r + 1) → M.R) :
    (Submodule.Quotient.mk v : MbMod Z₁.Z) =
      Submodule.Quotient.mk (extL r (fun i => v i.castSucc)) + v (Fin.last r) • eCl Z₁.Z := by sorry
