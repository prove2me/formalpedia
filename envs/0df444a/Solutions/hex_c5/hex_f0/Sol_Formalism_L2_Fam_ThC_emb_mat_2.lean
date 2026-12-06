-- Prove2me | solution 2 for Formalism.L2.Fam.ThC.emb_mat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T20:44:17.648483+00:00
-- url     : https://prove2.me/submissions/dda01044-255a-4cbf-84db-e65268f44fba

import Definitions.hex_50.hex_25.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCN
import Definitions.hex_5d.hex_59.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCD
import Theorems.hex_64.hex_a5.Thm_Formalism_L2_Fam_ThC_emb_gen
import Theorems.hex_d2.hex_ce.Thm_Formalism_L2_Fam_ThC_perp_rel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.ThC
open Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {A B : HSp D} {ι : B.V →ₗ[D.host.E] A.V} (hι : HSpace.IsIsomEmb B A ι) {s : GA D B → GA D A}
  (hs : ∀ h, EmbRel A B ι (s h) h)
include hι hs
namespace Formalism.L2.Fam.ThC
theorem _root_.solution (h : GA D B) : mt A (s h) =
    HMul.hMul (HMul.hMul ((frameMat A B ι).map (incA D)) (mt B h)) ((prM A B ι).map (incA D)) + (coM A B ι).map (incA D) :=
  emb_gen (incA D) _ _ _ (add_sub_cancel _ _) (mt A (s h)) (mt B h) (hs h).1 fun j =>
    (hs h).2 (fun k => coM A B ι k j) (funext fun i => congrFun (congrFun (perp_rel hι) i) j)
end Formalism.L2.Fam.ThC
