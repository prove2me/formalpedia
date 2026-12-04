-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.quotPowMap_splitSection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:16:06.808291+00:00
-- url     : https://prove2.me/submissions/eb2fec99-609c-4544-bb04-a5f935b6402b

import Mathlib
import Definitions.hex_f8.hex_e8.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ZariskiLocal
import Definitions.hex_c1.hex_57.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ZariskiSplit
import Theorems.hex_ac.hex_d2.Thm_GroundTheory_Arith_SchemeCoh_splitSection_spec
import Theorems.hex_41.hex_96.Thm_GroundTheory_Arith_SchemeCoh_quotPowMap_fibreOne
import Theorems.hex_00.hex_35.Thm_GroundTheory_Arith_SchemeCoh_resF_app
import Theorems.hex_7f.hex_4f.Thm_GroundTheory_Arith_SchemeCoh_supportedIn_fibreQuot_closedFibre


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits IsLocalRing MonoidalCategory
universe u
noncomputable section
attribute [local instance] algebraOfOver
variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] {X : Scheme.{u}}
  [X.Over (Spec (.of A))]
variable {W₁ W₂ : X.Opens} (hcov : W₁ ⊔ W₂ = ⊤)
  (hdisj : Disjoint ((W₁ ⊓ W₂ : X.Opens) : Set X) (closedFibre (A := A) X))
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (n : ℕ) :
    (quotPowMap (maximalIdeal A) (𝟙_ X.Modules) n).app ⊤ (splitSection A hcov hdisj (n + 1)) =
      splitSection A hcov hdisj n := by
  obtain ⟨h₁, h₂⟩ := splitSection_spec hcov hdisj (n + 1)
  refine (existsUnique_glue_of_supportedIn (supportedIn_fibreQuot_closedFibre n) hcov hdisj
    (resF (fibreQuot A X n) (le_top : W₁ ≤ ⊤) (fibreOne A X n)) 0).unique ⟨?_, ?_⟩
    (splitSection_spec hcov hdisj n)
  · rw [resF_app, h₁, ← resF_app, quotPowMap_fibreOne]
  · rw [resF_app, h₂, map_zero]
end GroundTheory.Arith.SchemeCoh
