-- Prove2me | solution 1 for GlobalTheory.Cris.SmallDescent.Gen.sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:23:15.327415+00:00
-- url     : https://prove2.me/submissions/4130f717-09bb-4a13-9ebe-9f39c6eb2f62

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_53.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDPMorphismOfComp
import Definitions.hex_a2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallDescentH1Surjective
import Theorems.hex_78.hex_06.Thm_P2M_GlobalTheory_Cris_SmallDescent_exists_pow_mul_eq_zero__9da49edfb194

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
namespace Gen
theorem _root_.solution {T : Thick κ s} {ι : Type} [Fintype ι] {b : ι → T.B} (hb : Gen b) {t t' : T.B}
    (h : ∀ (S : Thick κ s) (a : T ⟶ S), (∃ i, IsUnit (a.φ (b i))) → a.φ t = a.φ t') : t = t' := by
  obtain ⟨M, hM⟩ := exists_pow_mul_eq_zero' b (fun _ ↦ t - t') fun i S a ha ↦ by
    rw [map_sub, h S a ⟨i, ha⟩, sub_self]
  obtain ⟨r, hr⟩ := hb M
  rw [← sub_eq_zero, ← one_mul (t - t'), ← hr, Finset.sum_mul]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [mul_assoc, hM, mul_zero]
end Gen
end GlobalTheory.Cris.SmallDescent
