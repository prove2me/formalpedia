-- Prove2me | solution 1 for GlobalTheory.Cris.SmallDescent.exists_pow_mul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:53:08.013229+00:00
-- url     : https://prove2.me/submissions/be97904e-f7ed-4c38-93ec-db3d1eccff43

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_53.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDPMorphismOfComp
import Definitions.hex_a2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallDescentH1Surjective
import Theorems.hex_ad.hex_d6.Thm_GlobalTheory_Cris_SmallDescent_exists_isLoc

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
namespace GlobalTheory.Cris.SmallDescent
theorem _root_.solution {T : Thick κ s} (x n : T.B)
    (h : ∀ (S : Thick κ s) (a : T ⟶ S), IsUnit (a.φ x) → a.φ n = 0) : ∃ M : ℕ, x ^ M * n = 0 := by
  obtain ⟨L, ι, hι⟩ := exists_isLoc T x
  exact hι.2.2.1 n (h L ι hι.1)
end GlobalTheory.Cris.SmallDescent
