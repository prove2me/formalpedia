-- Prove2me | Theorems.hex_38.hex_2b.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUL_det_schur
-- name    : Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUL.det_schur
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:30:14.846525+00:00
-- url     : https://prove2.me/theorems/382b2941-1855-4fdb-a3ec-c93fe58061ce
-- title:
--   Loc Cnt UL: det schur
-- statement:
--   The Loc Cnt UL construction uses the det schur property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/CornerDeterminantCounts/MulVecMemHeadColsU.lean#L41-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/CornerDeterminantCounts/MulVecMemHeadColsU.lean#L41-L58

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
variable {E : Type} [CommRing E] {r : ℕ}

theorem Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUL.det_schur (A : Matrix (Fin (r + 1)) (Fin (r + 1)) E)
    (hA : IsUnit (A.submatrix Fin.castSucc Fin.castSucc).det) :
    A.det = (A.submatrix Fin.castSucc Fin.castSucc).det *
      (A (Fin.last r) (Fin.last r) - ∑ i : Fin r, A (Fin.last r) i.castSucc *
        ((A.submatrix Fin.castSucc Fin.castSucc)⁻¹ *ᵥ fun j => A j.castSucc (Fin.last r)) i) := by sorry
