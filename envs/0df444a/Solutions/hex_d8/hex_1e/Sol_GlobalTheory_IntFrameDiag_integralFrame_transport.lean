-- Prove2me | solution 1 for GlobalTheory.IntFrameDiag.integralFrame_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:25:45.438548+00:00
-- url     : https://prove2.me/submissions/1c4171f8-c2ba-4885-bc0f-dd528254eae2

import Mathlib
import Definitions.hex_8b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PhiAt
import Definitions.hex_2d.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiAbelianMapModelOfIntegralFramedPointStatement
import Definitions.hex_ac.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsModelTangentOfPullbackTangentStatement
import Definitions.hex_52.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullbackTangentLiftOfModelTangentStatement
import Definitions.hex_d5.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackGroupPointToModelGroupLinearCombinationStatement
import Definitions.hex_ad.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEigenvectorIntegralOfTangentPullbackMemStatement
import Definitions.hex_25.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameVectorEqIntegralFrameTangentOnModelStatement
import Definitions.hex_21.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartFrameChangeDiagonalUnitsIntegralFrame
import Theorems.hex_c7.hex_aa.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_left
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_9a.hex_00.Thm_GlobalTheory_T_exists_modelTangent_of_pullback_tangent
import Theorems.hex_f5.hex_90.Thm_GlobalTheory_T_exists_pullback_tangent_lift_of_modelTangent
import Theorems.hex_17.hex_e4.Thm_GlobalTheory_T_isEigenvector_integral_of_tangentPullback_mem
import Theorems.hex_cf.hex_e8.Thm_GlobalTheory_T_pullbackGroupPointToModelGroup_linearCombination
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.HermTools GlobalTheory.Adelic GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.BigTop
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.FlagTan (dimFlag)
open GlobalTheory.HSApp
noncomputable section
open MonoidalCategory CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.IntFrameDiag
namespace GlobalTheory.IntFrameDiag
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} (T : CDVR) (io : c.F →+* T.Fr), letI := io.toAlgebra; ∀ (x : Sp T.V ⟶ Y.X) (x' : Sp T.Fr ⟶ Y.X) (e : spMap (algebraMap T.V T.Fr) ≫ x = x'), Function.Injective (GlobalTheory.FlagMod.tanPull (G := Y.t.G) (algebraMap T.V T.Fr) e) → ∀ (G : SAB H (Sp T.V)) (ψ : SABMap G Y.t x) (τ : E →+* ℂ) (ub : Fin (Dw.mult τ) → (epsOver T.V T.V ⟶ G.G)), (∀ i, IsTan (ub i)) → (∀ w : epsOver T.V T.V ⟶ G.G, IsTan w → IsEigV c io G τ w → ∃! a : Fin (Dw.mult τ) → T.V, IsComb ub a w) → ∃ ub' : Fin (Dw.mult τ) → ReciprocityTheory.ChartRestriction.G.PullbackSections.TanM x Y.t.G, (∀ i, (ReciprocityTheory.ChartRestriction.G.PullbackSections.tv (ub' i)).left = (ub i).left ≫ ψ.φ) ∧ ∀ v : ReciprocityTheory.ChartRestriction.G.PullbackSections.TanM x Y.t.G, GlobalTheory.FlagMod.tanPull (algebraMap T.V T.Fr) e v ∈ GlobalTheory.FlagMod.eigLie c x' τ → ∃ a : Fin (Dw.mult τ) → T.V, ∑ i, a i • ub' i = v := by
  intro E _ _ _ H Dw l Xo c O _ β Y T io
  letI := io.toAlgebra
  intro x x' e hinj G ψ τ ub hT hS
  choose ub' hub' using fun i => GlobalTheory.T.exists_modelTangent_of_pullback_tangent x G ψ (ub i) (hT i)
  refine ⟨ub', hub', fun v hv => ?_⟩
  obtain ⟨w, hw, hvw⟩ := GlobalTheory.T.exists_pullback_tangent_lift_of_modelTangent x G ψ v
  obtain ⟨a, ha, -⟩ := hS w hw (GlobalTheory.T.isEigenvector_integral_of_tangentPullback_mem T io x x' e hinj G ψ τ w v hvw hv)
  exact ⟨a, GlobalTheory.T.pullbackGroupPointToModelGroup_linearCombination x G ψ ub ub' a w v hub' hvw ha⟩
end GlobalTheory.IntFrameDiag
