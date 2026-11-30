-- Prove2me | solution 1 for GlobalTheory.Cris.SmallDescent.sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:33:40.436975+00:00
-- url     : https://prove2.me/submissions/0f445ff5-8427-42e9-9ed2-e5e5ce34ba3e

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_53.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDPMorphismOfComp
import Definitions.hex_a2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallDescentH1Surjective
import Theorems.hex_c9.hex_46.Thm_GlobalTheory_Cris_SmallDescent_Gen_sep
import Theorems.hex_af.hex_e9.Thm_GlobalTheory_Cris_SmallDescent_exists_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
  GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
open GlobalTheory GlobalTheory.Cris GlobalTheory.Cris.SmallDescent
variable {R : Type} [CommRing R] {I : Ideal R} {κ : DividedPowers I} {X : Scheme.{0}}
  {s : X ⟶ Sp R}
variable {K : Type} {U : K → X.Opens}
namespace GlobalTheory.Cris.SmallDescent
theorem _root_.solution (hU : ⨆ i, U i = ⊤) {T : Thick κ s} {t t' : T.B}
    (h : ∀ (S : Thick κ s) (a : T ⟶ S), IsSmall κ s U S → a.φ t = a.φ t') : t = t' := by
  obtain ⟨ι, _, b, hb, hs⟩ := exists_gen hU T
  exact hb.sep fun S a ha ↦ h S a (hs S a ha)
end GlobalTheory.Cris.SmallDescent
