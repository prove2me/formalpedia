-- Prove2me | solution 1 for GlobalTheory.Cris.SmallDescent.Gen.cech
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:22:49.048892+00:00
-- url     : https://prove2.me/submissions/539ffca7-1e5e-4a6a-ba67-4f56de0db12b

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_53.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDPMorphismOfComp
import Definitions.hex_a2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallDescentH1Surjective
import Theorems.hex_78.hex_06.Thm_P2M_GlobalTheory_Cris_SmallDescent_exists_pow_mul_eq_zero__9da49edfb194
import Theorems.hex_34.hex_e3.Thm_GlobalTheory_Cris_SmallDescent_exists_numerator
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
    (c : ∀ (S : Thick κ s) (a : T ⟶ S) i, IsUnit (a.φ (b i)) → S.B)
    (hc : ∀ (S S' : Thick κ s) (a : T ⟶ S) (u : S ⟶ S') i j hi hj hi' hj',
      u.φ (c S a i hi - c S a j hj) = c S' (a ≫ u) i hi' - c S' (a ≫ u) j hj') :
    ∃ e : ∀ (S : Thick κ s) (a : T ⟶ S), (∃ i, IsUnit (a.φ (b i))) → S.B,
      ∀ (S S' : Thick κ s) (a : T ⟶ S) (u : S ⟶ S') i hi hi',
        u.φ (c S a i hi - e S a ⟨i, hi⟩) = c S' (a ≫ u) i hi' - e S' (a ≫ u) ⟨i, hi'⟩ := by
  have l : ∀ {S : Thick κ s} {a : T ⟶ S} {x y : T.B}, IsUnit (a.φ (x * y)) → IsUnit (a.φ x) :=
    fun h ↦ by rw [map_mul, IsUnit.mul_iff] at h; exact h.1
  have l' : ∀ {S : Thick κ s} {a : T ⟶ S} {x y : T.B}, IsUnit (a.φ (x * y)) → IsUnit (a.φ y) :=
    fun h ↦ by rw [map_mul, IsUnit.mul_iff] at h; exact h.2
  obtain ⟨N, n, hn⟩ := exists_numerator (fun p : ι × ι ↦ b p.1 * b p.2)
    (fun p S a h ↦ c S a p.1 (l h) - c S a p.2 (l' h)) fun p S S' a u h h' ↦ hc S S' a u _ _ _ _ _ _
  have hn' : ∀ (S : Thick κ s) (a : T ⟶ S) i j hi hj, a.φ (n (i, j)) =
      (c S a i hi - c S a j hj) * (a.φ (b i) * a.φ (b j)) ^ N := fun S a i j hi hj ↦ by
    have h : IsUnit (a.φ (b i * b j)) := by rw [map_mul]; exact hi.mul hj
    rw [← map_mul]
    exact (hn (i, j) S a h).symm
  obtain ⟨M, hM⟩ := exists_pow_mul_eq_zero' (fun p : ι × ι × ι ↦ b p.1 * b p.2.1 * b p.2.2)
    (fun p ↦ b p.2.2 ^ N * n (p.1, p.2.1) + b p.1 ^ N * n (p.2.1, p.2.2) -
      b p.2.1 ^ N * n (p.1, p.2.2)) fun p S a ha ↦ by
      simp only [map_sub, map_add, map_mul, map_pow, hn' S a _ _ (l (l ha)) (l' (l ha)),
        hn' S a _ _ (l' (l ha)) (l' ha), hn' S a _ _ (l (l ha)) (l' ha)]
      ring
  obtain ⟨r, hr⟩ := hb (N + M)
  let m : ι → T.B := fun i ↦ ∑ k, r k * (b i * b k) ^ M * n (i, k)
  have hm : ∀ i j, b j ^ (N + M) * m i - b i ^ (N + M) * m j = (b i * b j) ^ M * n (i, j) := by
    intro i j
    rw [← one_mul ((b i * b j) ^ M * n (i, j)), ← hr, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by linear_combination (exp := 1) (-r k) * hM (i, j, k)
  have ex : ∀ (S : Thick κ s) (a : T ⟶ S), (∃ i, IsUnit (a.φ (b i))) →
      ∃ y : S.B, ∀ j hj, (c S a j hj - y) * a.φ (b j) ^ (N + M) = a.φ (m j) := by
    rintro S a ⟨i, hi⟩
    obtain ⟨v, hv⟩ := (hi.pow (N + M)).exists_right_inv
    refine ⟨c S a i hi - a.φ (m i) * v, fun j hj ↦ (hi.pow (N + M)).mul_right_cancel ?_⟩
    have := congrArg a.φ (hm i j)
    simp only [map_sub, map_mul, map_pow, hn' S a i j hi hj] at this
    linear_combination (exp := 1) this + a.φ (m i) * a.φ (b j) ^ (N + M) * hv
  choose e he using ex
  refine ⟨e, fun S S' a u i hi hi' ↦ (hi'.pow (N + M)).mul_right_cancel ?_⟩
  rw [he, Thick.comp_φ, Thick.comp_φ, ← he S a ⟨i, hi⟩ i hi, map_mul, map_pow]
end Gen
end GlobalTheory.Cris.SmallDescent
