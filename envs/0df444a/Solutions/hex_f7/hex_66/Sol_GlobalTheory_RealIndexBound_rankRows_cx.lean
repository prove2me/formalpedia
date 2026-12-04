-- Prove2me | solution 1 for GlobalTheory.RealIndexBound.rankRows_cx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:27:20.357989+00:00
-- url     : https://prove2.me/submissions/4fa1a2ee-382c-4a94-bcb6-7e667908d8f1

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_25.hex_16.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_ExistsCharNotOnto
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_3b.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotOntoOfCharAlone
import Theorems.hex_08.hex_f1.Thm_Formalism_L2_Indef_dim_of_bij
import Theorems.hex_4d.hex_84.Thm_Formalism_L2_Indef_finrank_comap_bij
import Theorems.hex_f5.hex_6b.Thm_Formalism_L2_Indef_sum_finrank
import Theorems.hex_58.hex_e9.Thm_P2M_Formalism_L2_Indef_Examples__one_wf_bae69f86be42
import Theorems.hex_d3.hex_68.Thm_P2M_Formalism_L2_Indef_Examples__two_wf_0e62dc323dfc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module
open GlobalTheory GlobalTheory.RealIndexBound
open Formalism.BasicNotions Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open GlobalTheory.OntoChain GlobalTheory.RealIndexBoundProbe
namespace GlobalTheory.RealIndexBound
theorem _root_.solution {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {A : DefAmb Bs} (X : CxData A)
    {fc : DefSub A → DefFace Bs} (cr : Crd A fc) (b : Bool) (wf : (lv (fc X.zs) b).WF) (hp : (lv (fc X.zs) b).Pos)
    (ht : (lv (fc X.zs) b).Types) (h3 : X.H3 cr b) (h3W : X.H3W cr b) (h5 : X.H5 cr b) (hr : X.RATth cr b)
    (hk : X.KForm b) (he : X.EWnorm b) (hn : 0 < X.nP b) (hd : (X.data cr b).DimensionsOfPartsAgree) : RankRows (X.data cr b) := by
  refine ⟨hp, fun j => ?_⟩
  have hb := X.liftMat_bij cr b hk he hn h5 hr j Bs.μ0
  have h1 := sum_finrank ((lv (fc X.zs) b).Qp Bs.μ0) wf.Qp_indep wf.Qp_top
  have h2 := sum_finrank ((lv (fc X.zs) b).Zp j Bs.μ0) (wf.Zp_indep _) (ht _)
  rw [Module.finrank_fin_fun] at h1 h2
  have h0 : (lv (fc X.zs) b).dZ j Bs.μ0 = X.dW b j := dim_of_bij _ hb
  show X.dW b j = (lv (fc X.zs) b).dQ Bs.μ0
  rw [← h0, ← h1, ← h2]
  refine Finset.sum_congr rfl fun p _ => ?_
  have e1 : (lv (fc X.zs) b).Qp Bs.μ0 p = X.Ep cr b p := Submodule.ext fun x => h3 p x
  have e2 : (lv (fc X.zs) b).Zp j Bs.μ0 p = (X.WpK b j p).comap (X.liftMat cr b j Bs.μ0).mulVecLin := by
    ext x
    rw [Submodule.mem_comap, Matrix.mulVecLin_apply, CxData.mem_WpK, X.key_lift cr b h5 hr]
    exact h3W j p x
  rw [e1, e2, finrank_comap_bij _ hb]
  exact hd j p
end GlobalTheory.RealIndexBound
