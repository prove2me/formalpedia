-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.unit_zzm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:30:48.1626+00:00
-- url     : https://prove2.me/submissions/167de767-60a0-44e6-a9c6-01e470ed6813

import Definitions.hex_d0.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_GSteps
import Definitions.hex_6b.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_ZzMinusSecondProjTranspose
import Theorems.hex_8e.hex_7e.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_isUnit_iff_ph
import Theorems.hex_37.hex_f5.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_zzMinus_firstProj_smul
import Theorems.hex_98.hex_a1.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_zzMinus_secondProj_transpose
import Theorems.hex_67.hex_b4.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_det_ph
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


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
namespace Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
theorem _root_.solution (hs : M.split = some g) (Zh : Matrix (Fin (r + 1)) (Fin (r + 1)) E) (T T' : F)
    (hu : IsUnit Zh.det) : IsUnit (ZZm g Zh T T').det := by
  have hq : (g.q : F) ≠ 0 := by exact_mod_cast g.q_irr.ne_zero
  rw [isUnit_iff_ph (g := g)] at hu ⊢
  obtain ⟨h1, h2⟩ := hu
  constructor
  · rw [det_ph, zzMinus_firstProj_smul hs, Matrix.det_smul, ← det_ph]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hq)) h1
  · rw [det_ph, zzMinus_secondProj_transpose hs, Matrix.det_smul, Matrix.det_transpose, ← det_ph]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (inv_ne_zero hq))) h2
end Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
