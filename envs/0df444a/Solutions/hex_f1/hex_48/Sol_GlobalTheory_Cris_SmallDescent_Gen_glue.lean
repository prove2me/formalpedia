-- Prove2me | solution 1 for GlobalTheory.Cris.SmallDescent.Gen.glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:23:18.261409+00:00
-- url     : https://prove2.me/submissions/3bd4de8c-54ac-4df0-8edf-bd4f58f9bb7c

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_53.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDPMorphismOfComp
import Definitions.hex_a2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallDescentH1Surjective
import Theorems.hex_78.hex_06.Thm_P2M_GlobalTheory_Cris_SmallDescent_exists_pow_mul_eq_zero__9da49edfb194
import Theorems.hex_34.hex_e3.Thm_GlobalTheory_Cris_SmallDescent_exists_numerator
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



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
theorem _root_.solution {T : Thick κ s} {ι : Type} [Fintype ι] {b : ι → T.B} (hb : Gen b)
    (g : ∀ (S : Thick κ s) (a : T ⟶ S), (∃ i, IsUnit (a.φ (b i))) → S.B)
    (hg : ∀ (S S' : Thick κ s) (a : T ⟶ S) (u : S ⟶ S') h h', u.φ (g S a h) = g S' (a ≫ u) h') :
    ∃ t : T.B, ∀ S a h, a.φ t = g S a h := by
  obtain ⟨N, n, hn⟩ := exists_numerator b (fun i S a h ↦ g S a ⟨i, h⟩)
    fun i S S' a u h h' ↦ hg S S' a u _ _
  obtain ⟨M, hM⟩ := exists_pow_mul_eq_zero' (fun p : ι × ι ↦ b p.1 * b p.2)
    (fun p ↦ b p.1 ^ N * n p.2 - b p.2 ^ N * n p.1) fun p S a ha ↦ by
      rw [map_mul, IsUnit.mul_iff] at ha
      simp only [map_sub, map_mul, map_pow, ← hn _ S a ha.1, ← hn _ S a ha.2]
      ring
  obtain ⟨r, hr⟩ := hb (N + M)
  refine ⟨∑ j, r j * b j ^ M * n j, fun S a ⟨i, hi⟩ ↦ (hi.pow (N + M)).mul_right_cancel ?_⟩
  have e : (∑ j, r j * b j ^ M * n j) * b i ^ (N + M) = n i * b i ^ M := by
    rw [← one_mul (n i * b i ^ M), ← hr, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by linear_combination (exp := 1) r j * hM (i, j)
  rw [← map_pow, ← map_mul, e, map_mul, map_pow, ← hn i S a hi, map_pow]
  ring
end Gen
end GlobalTheory.Cris.SmallDescent
