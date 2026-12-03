-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.hahn_joint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:02:48.162235+00:00
-- url     : https://prove2.me/submissions/92feda5f-0b49-4eee-9209-706b16adbf2a

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_45.hex_66.Thm_Formalism_FourierDecayAlt_P_MAx1_hahn_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA MAx1
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.MA.HahnJoint := by
  intro P
  have hi : ∀ f : (hahn P.r).R, (hahn P.r).inv f = @Inv.inv (M.Fn P.r) _ f := fun f => hahn_inv f
  have e_ci : ∀ l, ciA P (hahn P.r) l = M.ciA P l := fun l => by
    simp only [ciA, M.ciA, sc, M.sc, DAlg.ciP, M.ciP, hi]; rfl
  have e_cbi : ∀ l, cbiA P (hahn P.r) l = M.cbiA P l := fun l => by
    simp only [cbiA, M.cbiA, sc, M.sc, DAlg.cbiP, M.cbiP, hi]; rfl
  have e_zi : ziA P (hahn P.r) = M.ziA P := by simp only [ziA, M.ziA, sc, M.sc, DAlg.ziP, M.ziP, hi]; rfl
  have e_zbi : zbiA P (hahn P.r) = M.zbiA P := by simp only [zbiA, M.zbiA, sc, M.sc, DAlg.zbiP, M.zbiP, hi]; rfl
  have e_ggi : ggiA P (hahn P.r) = M.ggiA P := by simp only [ggiA, M.ggiA, sc, M.sc, DAlg.ggiP, M.ggiP, hi]; rfl
  have e_dz : (hahn P.r).dzP = M.dzP := by simp only [DAlg.dzP, M.dzP, hi]; rfl
  have e_dzb : (hahn P.r).dzbP = M.dzbP := by simp only [DAlg.dzbP, M.dzbP, hi]; rfl
  have e_ggiP : (hahn P.r).ggiP P.TT = M.ggiP P.TT := by simp only [DAlg.ggiP, M.ggiP, hi]; rfl
  have e_nab : nabA P (hahn P.r) = M.nabA P := by simp only [nabA, M.nabA, e_dz, e_ggiP]; rfl
  have e_nabs : nabsA P (hahn P.r) = M.nabsA P := by simp only [nabsA, M.nabsA, e_dzb, e_ggiP]; rfl
  have e_l0 : ∀ Y, l0A P (hahn P.r) Y = M.l0A P Y := fun Y => by simp only [l0A, M.l0A, e_nab, e_ggi]; rfl
  have e_m0 : ∀ Y, m0A P (hahn P.r) Y = M.m0A P Y := fun Y => by simp only [m0A, M.m0A, e_nabs, e_ggi]; rfl
  have e_QQ : ∀ Y, QQr P (hahn P.r) Y = M.QQr P Y := fun Y => by
    simp only [QQr, M.QQr, t11, M.t11, t12, M.t12, t21, M.t21, t22, M.t22, e_l0, e_m0, e_ggi]; rfl
  have e_ee : eeA P (hahn P.r) = M.eeA P := by funext Y; simp only [eeA, M.eeA, e_zbi]; rfl
  refine ⟨fun l => rfl, fun l => rfl, fun l => rfl, e_ci, fun l => rfl, e_cbi, rfl, e_zi, rfl, e_zbi, rfl, e_ggi, e_nab,
    e_nabs, fun l => rfl, fun l => ?_⟩
  simp only [startM, M.startM, e_QQ, e_ee]
  rfl
end Formalism.FourierDecayAlt.P
