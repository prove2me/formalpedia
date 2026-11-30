-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.sl_scale2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:22:04.273295+00:00
-- url     : https://prove2.me/submissions/68af4a9b-f2ca-41cf-9378-954af0686999

import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatticeCountPrimeMonoLevel
import Definitions.hex_15.hex_ee.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RestHLTransport
import Theorems.hex_3f.hex_d2.Thm_Formalism_MainNotions_flipOneThree_Pf_sl_scale

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
variable {O₁ K₁ V₁ O₂ K₂ V₂ : Type*} [CommRing O₁] [Field K₁] [Algebra O₁ K₁] [AddCommGroup V₁] [Module K₁ V₁]
  [Module O₁ V₁] [IsScalarTower O₁ K₁ V₁] [CommRing O₂] [Field K₂] [Algebra O₂ K₂] [AddCommGroup V₂] [Module K₂ V₂]
  [Module O₂ V₂] [IsScalarTower O₂ K₂ V₂] (φO : O₁ ≃+* O₂) (φK : K₁ ≃+* K₂) (Ψ : V₁ ≃+ V₂)
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (hΨ : ∀ (c : K₁) v, Ψ (c • v) = φK c • Ψ v) (c d : K₁) {M : Submodule O₁ V₁} {M' : Submodule O₂ V₂} (h : ∀ x, x ∈ M ↔ Ψ x ∈ M') {x : V₁}
    (hx : x ∈ scale c (scale d M)) : Ψ x ∈ scale (φK c) (scale (φK d) M') := by
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨Ψ y, sl_scale φK Ψ hΨ d h hy, (hΨ c y).symm⟩
end Formalism.MainNotions.flipOneThree.Pf
