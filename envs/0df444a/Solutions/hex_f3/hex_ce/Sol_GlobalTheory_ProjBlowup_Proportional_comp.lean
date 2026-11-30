-- Prove2me | solution 1 for GlobalTheory.ProjBlowup.Proportional.comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:24:36.927985+00:00
-- url     : https://prove2.me/submissions/5676bb8b-5664-4bc0-be1c-652ad4382107

import Mathlib
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_08.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Proportional

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ProjSpace
open GlobalTheory GlobalTheory.ProjBlowup
variable {R : Type} [CommRing R] {X W T : Scheme.{0}} {L : LB X} {m : ℕ}
namespace GlobalTheory.ProjBlowup
namespace Proportional
theorem _root_.solution {σ : Fin (m + 1) → L.Sec} {g : W ⟶ X} {ψ : W ⟶ PSpace R m} (h : Proportional σ g ψ)
    (d : T ⟶ W) : Proportional σ (d ≫ g) (d ≫ ψ) := by
  intro A k hk i hi j
  have hA : A ≤ d ⁻¹ᵁ (g ⁻¹ᵁ L.U k ⊓ ψ ⁻¹ᵁ chart R m i) := fun x hx => ⟨hk hx, hi hx⟩
  have := congrArg (d.appLE _ A hA).hom (h _ k inf_le_left i inf_le_right j)
  rwa [map_mul, appLE_appLE, appLE_appLE, appLE_pullRatio] at this
end Proportional
end GlobalTheory.ProjBlowup
