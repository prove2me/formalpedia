-- Prove2me | solution 1 for GlobalTheory.AbCoh.pullHH1_clAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T15:18:07.615726+00:00
-- url     : https://prove2.me/submissions/664e208f-32dc-415f-9b14-1b936ae0c254

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_b4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullClosedFormClass
import Theorems.hex_78.hex_11.Thm_GlobalTheory_CechDR_IsPull1_eq_pullHH1
import Theorems.hex_a5.hex_43.Thm_GlobalTheory_CechDR_isPullForm_pullForm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbCoh
namespace GlobalTheory.AbCoh
theorem _root_.solution : ∀ (R R' : Type) [CommRing R] [CommRing R'] (X X' : Scheme.{0}) (s : X ⟶ Sp R) (s' : X' ⟶ Sp R') (σ : R →+* R') (φ : X' ⟶ X) (h : φ ≫ s = s' ≫ spMap σ) (hc : Closed1 (OAff s) = ⊤) (hc' : Closed1 (OAff s') = ⊤) (w : GlobForm s), pullHH1 h (clAll (OAff s) hc w) = clAll (OAff s') hc' (GlobalTheory.CechDR.pullForm h w) := by
  intro R R' _ _ X X' s s' σ φ h hc hc' w
  let ω : ClosedForm s := ⟨w, by rw [show ClosedForm s = ⊤ from hc]; exact Submodule.mem_top⟩
  let ω' : ClosedForm s' := ⟨GlobalTheory.CechDR.pullForm h w, by rw [show ClosedForm s' = ⊤ from hc']; exact Submodule.mem_top⟩
  have e : IsPull1 h (clForm s ω) (clForm s' ω') := IsPullForm.cl (isPullForm_pullForm h w)
  have k : clAll (OAff s) hc w = clForm s ω := rfl
  have k' : clAll (OAff s') hc' (GlobalTheory.CechDR.pullForm h w) = clForm s' ω' := rfl
  rw [k, k']
  exact e.eq_pullHH1.symm
end GlobalTheory.AbCoh
