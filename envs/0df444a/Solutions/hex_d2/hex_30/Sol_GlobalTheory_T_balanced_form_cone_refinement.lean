-- Prove2me | solution 1 for GlobalTheory.T.balanced_form_cone_refinement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T07:52:28.991641+00:00
-- url     : https://prove2.me/submissions/777f3692-b8ce-43e2-b0ee-99c358d38fcd

import Mathlib
import Definitions.hex_0e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BalancedFormConeRefinement
import Definitions.hex_2b.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeSelf
import Definitions.hex_f0.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BalancedFormConeRefinementStatement
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_79.hex_54.Thm_GlobalTheory_PolFan_FullCone_exists_cone_span_balanced
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (q g : ℕ) (φs : InvFun ℤ) (𝒩 : Finset ℕ) (φ : InvFun (𝓞 E)) (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [Module.Projective (𝓞 E) X] (k : ℕ) (γ : Fin k → LinearMap.BilinForm ℤ X), Module.finrank ℚ E * q ≤ g → IsPolFan id g φs → Refines H q φs 𝒩 φ → Module.finrank (𝓞 E) X ≤ q → ConeZ E φs X k γ → ∀ be ∈ balForms H.bar X, (∀ y, 0 ≤ be y y) → GlobalTheory.ChartMono.InRealCone γ be → ∃ (k₁ : ℕ) (δ : Fin k₁ → LinearMap.BilinForm ℤ X), IsCone H.bar φ δ ∧ GlobalTheory.ChartMono.InRealCone δ be ∧ ∀ β ∈ balForms H.bar X, GlobalTheory.ChartMono.InRealCone γ β → ∃ (M : ℕ) (a : Fin k₁ → ℤ), 0 < M ∧ (M : ℤ) • β = ∑ i, a i • δ i := by
  first | exact @GlobalTheory.PolFan.FullCone.exists_cone_span_balanced | exact GlobalTheory.PolFan.FullCone.exists_cone_span_balanced | (intros; apply GlobalTheory.PolFan.FullCone.exists_cone_span_balanced <;> assumption)
end _root_.GlobalTheory.T
