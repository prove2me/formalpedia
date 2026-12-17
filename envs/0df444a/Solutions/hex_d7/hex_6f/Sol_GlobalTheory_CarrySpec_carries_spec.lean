-- Prove2me | solution 1 for GlobalTheory.CarrySpec.carries_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:45:40.884871+00:00
-- url     : https://prove2.me/submissions/55f648b3-b79c-4233-96a1-9f9c829a176a

import Mathlib
import Definitions.hex_28.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpecOfAnypoint
import Definitions.hex_cb.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarriedFrameTriangularThroughStalkFramesStatement
import Definitions.hex_a0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CarriedFramesSpecialiseFlagComponentLocalRing
import Theorems.hex_f2.hex_e5.Thm_GlobalTheory_CarrySpec_spec_of_anypoint
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_80.hex_65.Thm_GlobalTheory_T_carried_frame_triangular_through_stalkFrames


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.LieBase
open Classical
open GlobalTheory GlobalTheory.CarrySpec
namespace GlobalTheory.CarrySpec
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Z : Model Xo c β) (F : Type) [Field F] (e : F ≃+* c.F) (C : FlagCpt Z e) (V : Type) [CommRing V] [IsLocalRing V] (L : Type) [Field L] (ν : V →+* L), Function.Injective ν → ∀ (k : Type) [Field k] (r : V →+* k), RingHom.ker r = IsLocalRing.maximalIdeal V → ∀ (q : Sp V ⟶ C.Y.X) (φV : c.F →+* V) (xV : Sp V ⟶ Z.X), xV = q ≫ C.π ≫ genι Z → ∀ (gV : EigFrame Z φV xV) (φL : c.F →+* L) (xL : Sp L ⟶ Z.X) (gL : EigFrame Z φL xL) (tL : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → Lˣ), gV.Tri ν gL tL → C.Carries (spMap ν ≫ q) gL → ∀ (φk : c.F →+* k) (xk : Sp k ⟶ Z.X) (gk : EigFrame Z φk xk) (tk : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → kˣ), gV.Tri r gk tk → C.Carries (spMap r ≫ q) gk :=
  GlobalTheory.CarrySpec.spec_of_anypoint GlobalTheory.T.carried_frame_triangular_through_stalkFrames
end GlobalTheory.CarrySpec
