-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KunAffP.bilin_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:07:29.817808+00:00
-- url     : https://prove2.me/submissions/6c31aa51-a735-4102-853b-4705e08b25d1

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_c2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinitePartLePreimageOfClosedFibreSubset
import Definitions.hex_dd.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EtaleMapRight
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KunAffP
universe u₁ u₂ u₃ u₄ u₅
variable {K : Type} [Field K]
namespace GlobalTheory.CompanionTheory.KunAffP
theorem _root_.solution {M N A B H : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup H] [Module K H]
    (f : M →ₗ[K] A) (g : N →ₗ[K] B) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (s : Set M) (t : Set N) (hs : Submodule.span K s = ⊤) (ht : Submodule.span K t = ⊤)
    (b₁ b₂ : A →ₗ[K] B →ₗ[K] H) (h : ∀ x ∈ s, ∀ y ∈ t, b₁ (f x) (g y) = b₂ (f x) (g y)) : b₁ = b₂ := by
  have h1 : ∀ x ∈ s, b₁ (f x) = b₂ (f x) := by
    intro x hx
    have : (b₁ (f x)).comp g = (b₂ (f x)).comp g := LinearMap.ext_on ht fun y hy => h x hx y hy
    exact LinearMap.cancel_right hg |>.1 this
  have : b₁.comp f = b₂.comp f := LinearMap.ext_on hs fun x hx => h1 x hx
  exact LinearMap.cancel_right hf |>.1 this
end GlobalTheory.CompanionTheory.KunAffP
