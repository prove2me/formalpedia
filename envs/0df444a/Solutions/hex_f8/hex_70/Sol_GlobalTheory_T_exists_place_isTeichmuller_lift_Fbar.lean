-- Prove2me | solution 1 for GlobalTheory.T.exists_place_isTeichmuller_lift_Fbar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:22:48.439887+00:00
-- url     : https://prove2.me/submissions/9eca2356-3577-45c7-a8a6-20228780fe47

import Mathlib
import Definitions.hex_6d.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPlaceIsTeichmullerLiftFbar
import Mathlib
import Definitions.hex_51.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingMemCoefficientField
import Definitions.hex_3e.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPlaceIsTeichmullerLiftFbarStatement
import Theorems.hex_b1.hex_ab.Thm_GlobalTheory_TeichPlace_exists_place_isTeich


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.L2.NT Formalism.L2.TwC Formalism.L2.NC NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (t : Formalism.CyclotomicNorms.Fbar g →* ℂ), (∀ x y : Formalism.CyclotomicNorms.Fbar g, x ≠ 0 → y ≠ 0 → t x = t y → x = y) → ∃ (A : ValuationSubring ℂ) (κ : IsLocalRing.ResidueField A ≃+* Formalism.CyclotomicNorms.Fbar g), IsTeich A κ t := by
  first | exact @GlobalTheory.TeichPlace.exists_place_isTeich | exact GlobalTheory.TeichPlace.exists_place_isTeich | (intros; apply GlobalTheory.TeichPlace.exists_place_isTeich <;> assumption)
end _root_.GlobalTheory.T
