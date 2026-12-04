-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.pairJ_formLev_congrGV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:14:23.382664+00:00
-- url     : https://prove2.me/submissions/767efc94-5348-4f87-9b98-a7b863780d3a

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_bd.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGCongr
import Theorems.hex_4b.hex_ae.Thm_Formalism_FourierDecayAlt_P_PBG_formLev_congrGV
import Theorems.hex_b6.hex_26.Thm_Formalism_FourierDecayAlt_P_PBG_pairJ_congrGV

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution (T : D.LevTower k r Wp Wq) (s : ℂ) (j : Fin (r + 1)) (w : List C.Letter)
    (ys : List ℝ) (x y : Wd.Ix (Fin (KB.plusW ys w).length) → B.Mat k (r - j) → (Wq →L[ℂ] Wp))
    (x' y' : Wd.Ix (Fin (KB.minusW ys w).length) → B.Mat k (r - j) → (Wq →L[ℂ] Wp))
    (hx : ∀ a, ∀ g ∈ B.GV k (r - j), x a g = y a g) (hx' : ∀ a, ∀ g ∈ B.GV k (r - j), x' a g = y' a g) :
    KB.pairJ (D.formLev T s j w) ys x x' = KB.pairJ (D.formLev T s j w) ys y y' := by
  exact pairJ_congrGV (D.formLev T s j w) (fun x x' y y' hx hx' => formLev_congrGV T s j w x x' y y' hx hx')
    ys x y x' y' hx hx'
end Formalism.FourierDecayAlt.P.PBG
