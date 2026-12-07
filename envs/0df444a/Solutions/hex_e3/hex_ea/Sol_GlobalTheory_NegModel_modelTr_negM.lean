-- Prove2me | solution 1 for GlobalTheory.NegModel.modelTr_negM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:45:01.310513+00:00
-- url     : https://prove2.me/submissions/bb31bb37-9b85-4e80-8ce0-1c2900f98d0f

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_fc.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsDiscreteSeriesNegSignatureOfIsDiscreteSeriesStatement
import Definitions.hex_bd.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AutomorphicCuspFormsHermitianSpaceSignTwistStatement
import Definitions.hex_97.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignedUnitaryGroupCompatStatement
import Definitions.hex_fd.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNegatedSpaceDiscreteSeriesModelTransport
import Theorems.hex_ff.hex_f2.Thm_GlobalTheory_NegModel_coe_smEquiv
import Theorems.hex_28.hex_79.Thm_GlobalTheory_NegModel_smTEquiv_tprod
import Theorems.hex_d2.hex_df.Thm_GlobalTheory_NegModel_inclT_smTEquiv
import Theorems.hex_be.hex_2c.Thm_GlobalTheory_NegModel_cart_negM
import Theorems.hex_c6.hex_2a.Thm_GlobalTheory_NegModel_multT_toNeg
import Theorems.hex_17.hex_fb.Thm_GlobalTheory_NegModel_multT_ofNeg
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_FockCompare_Rel_cart
import Theorems.hex_ea.hex_2c.Thm_GlobalTheory_Grow_IsQuotIntL1_smul
import Theorems.hex_af.hex_f2.Thm_GlobalTheory_Grow_RapidDec_smul
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_fa.hex_91.Thm_GlobalTheory_Size_RapidDecSm_smul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.NegModel
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) (θ : InfFam D) (hθ : IsInfFam θ)
namespace GlobalTheory.NegModel
theorem _root_.solution : ModelTr (RingHom.id ℂ) true θ (negM M) M (smTEquiv M θ hθ).toAddEquiv where
  smul c x := by
    show smTEquiv M θ hθ (c • x) = c • smTEquiv M θ hθ x
    exact map_smul _ c x
  cart τ := cart_negM M τ
  act τ g _ x y := by
    show _ ↔ inclT M (smTEquiv M θ hθ y) = actT M τ g (inclT M (smTEquiv M θ hθ x))
    rw [inclT_smTEquiv, inclT_smTEquiv]
    rfl
  der τ Y _ x y := by
    show _ ↔ DerT M τ Y (smTEquiv M θ hθ x) (smTEquiv M θ hθ y)
    unfold DerT
    rw [inclT_smTEquiv, inclT_smTEquiv]
    rfl
  ell w₁ := ⟨w₁, fun x => by
    show _ = ellT M w₁ (inclT M (smTEquiv M θ hθ x))
    rw [inclT_smTEquiv]
    rfl⟩
  vec v₁ := ⟨fun τ => smEquiv M θ hθ τ (v₁ τ), smTEquiv_tprod M θ hθ v₁, fun τ => by rw [coe_smEquiv]; rfl⟩
  mult F hF := ⟨_, multT_toNeg M θ hθ hF, fun x g => rfl⟩
  mult' F₁ hF₁ := ⟨_, multT_ofNeg M θ hθ hF₁, fun x g => by
    show F₁ x g = F₁ ((smTEquiv M θ hθ).symm (smTEquiv M θ hθ x)) ((ofSgn true V).symm (ofSgn true V g))
    rw [LinearEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]⟩
end GlobalTheory.NegModel
