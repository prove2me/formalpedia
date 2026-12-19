-- Prove2me | solution 1 for GlobalTheory.TorRef.exists_regularFn_traitOrd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T16:49:06.146089+00:00
-- url     : https://prove2.me/submissions/9c6a9c75-7520-4ae7-9fb9-9514e274ac89

import Mathlib
import Definitions.hex_a4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrdOfTraitOrdPt
import Definitions.hex_b9.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularFnAgreeOnOverlapStatement
import Definitions.hex_eb.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalRegularFnOrdinaryStatement
import Definitions.hex_48.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularFnUnitNearGenerizationStatement
import Definitions.hex_2f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRegularFunctionTraitOrder
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_99.hex_6f.Thm_GlobalTheory_IsQuasiRegularSeq_of_associated
import Theorems.hex_ec.hex_ce.Thm_GlobalTheory_T_exists_local_regular_fn_ordinary
import Theorems.hex_9c.hex_fc.Thm_GlobalTheory_T_regular_fn_agree_on_overlap
import Theorems.hex_c8.hex_ea.Thm_GlobalTheory_T_regular_fn_unit_near_generization
import Theorems.hex_45.hex_f5.Thm_GlobalTheory_TorRef_TraitOrdPt_of_associated
import Theorems.hex_fe.hex_47.Thm_GlobalTheory_TorRef_traitOrd_of_traitOrdPt
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
open GlobalTheory GlobalTheory.TorRef
namespace GlobalTheory.TorRef
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} (Z : GMod Xo c) (Cn : ∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] (m : ℕ), (Fin m → LinearMap.BilinForm ℤ X) → Prop) (φ : InvFun (𝓞 E)), HasCones Cn Z → HasLinForms Cn φ → ∀ z : Z.X, ∃ (U : Z.X.Opens) (_ : z ∈ U) (f : Γ(Z.X, U)), IsRegularFn f ∧ TraitOrd φ Z U f := by
  intro E _ _ _ H D l Xo c Z Cn φ hC hL z
  obtain ⟨U0, hz0, f0, hreg0, -, hgen0⟩ := GlobalTheory.T.exists_local_regular_fn_ordinary Z Cn φ hC hL z
  obtain ⟨U, hUU0, hzU, hcod⟩ := GlobalTheory.T.regular_fn_unit_near_generization Z Cn φ hC hL z U0 f0 hz0 hreg0 hgen0
  refine ⟨U, hzU, resG Z.X hUU0 f0, hreg0.resG hUU0, traitOrd_of_traitOrdPt fun x hx => ?_⟩
  obtain ⟨V0, hxV0, g0, hregg, hgx, hgen'⟩ := GlobalTheory.T.exists_local_regular_fn_ordinary Z Cn φ hC hL x
  obtain ⟨V, hVV0, hxV, hcodV⟩ := GlobalTheory.T.regular_fn_unit_near_generization Z Cn φ hC hL x V0 g0 hxV0 hregg hgen'
  have ha := GlobalTheory.T.regular_fn_agree_on_overlap Z Cn φ hC U V (resG Z.X hUU0 f0) (resG Z.X hVV0 g0) (hreg0.resG hUU0) (hregg.resG hVV0)
    (fun q hq hq' hd => ⟨hcod q hq hd, hcodV q hq' hd⟩) x hx hxV
  have ha' : Associated ((Z.X.presheaf.germ U x hx).hom (resG Z.X hUU0 f0))
      ((Z.X.presheaf.germ V0 x hxV0).hom g0) := by
    rw [germ_resG (X := Z.X) hVV0 x hxV g0] at ha
    exact ha
  exact TraitOrdPt.of_associated hx hxV0 ha' hgx
end GlobalTheory.TorRef
