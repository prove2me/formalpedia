-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BlockRatio.ratios_quotients_of_forms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:43:52.815138+00:00
-- url     : https://prove2.me/submissions/6029fbf0-a8f9-46c3-a51c-1a7080e960b3

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Definitions.hex_00.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmallPointsCoordRatioBound
import Theorems.hex_a6.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_BlockRatio_isFormQuot_of_mem
import Theorems.hex_34.hex_55.Thm_GlobalTheory_CompanionTheory_Ar_BlockRatio_common_denominator
import Theorems.hex_02.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_BlockRatio_aeval_ne_zero_of_unit
import Theorems.hex_70.hex_17.Thm_GlobalTheory_CompanionTheory_Ar_BlockRatio_exists_unit_germ
import Theorems.hex_d8.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_BlockRatio_unitAt_natCast
import Theorems.hex_16.hex_54.Thm_GlobalTheory_T_local_ring_points_existsUnique
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BlockRatio
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
namespace GlobalTheory.CompanionTheory.Ar.BlockRatio
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] [CharZero Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (k₀ : K), CoordTie ℤ ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩) → EmbedsGeneric ξ (fun i : J k₀ => y ⟨k₀, i⟩) → ∀ (L : Type) [Field L] [CharZero L] (z : (Σ k, J k) → L), z ∈ Small.ptsOver L (mCoordIdeal y) → ∀ (i : J k₀) (k : K) (c : J k), z ⟨k₀, i⟩ ≠ 0 → z ⟨k, c⟩ ≠ 0 → ∃ (n : ℕ) (F : J k → MvPolynomial (J k₀) ℤ), (∀ j, (F j).IsHomogeneous n) ∧ (∀ j, MvPolynomial.aeval (fun i' : J k₀ => y ⟨k₀, i'⟩) (F j) * y ⟨k, c⟩ = MvPolynomial.aeval (fun i' : J k₀ => y ⟨k₀, i'⟩) (F c) * y ⟨k, j⟩) ∧ MvPolynomial.aeval (fun i' : J k₀ => z ⟨k₀, i'⟩) (F c) ≠ 0 := by
  intro X Ω _ _ ξ K _ J _ y k₀ hT hE L _ _ z hz i k c hzi hzc
  classical
  obtain ⟨hblk, hvan⟩ := hz
  obtain ⟨zz, ⟨hsp, hco⟩, -⟩ := (GlobalTheory.T.local_ring_points_existsUnique X Ω ξ K J y hT L).1 z
    (fun k' => (hblk k').imp fun _ h => IsUnit.mk0 _ h) hvan
  let p : Cpt ξ := ⟨centre zz, hsp⟩
  have hinj : Function.Injective (genMap ξ p) := hT.gen.inj p
  have hfib : ∀ r : ℕ, r.Prime → ¬ InFibre ξ r p := fun r hr hn => hn (unitAt_natCast hsp hr.ne_zero)
  obtain ⟨hyi, hrat⟩ := hco.2 k₀ i (IsUnit.mk0 _ hzi)
  obtain ⟨hyc, hrat'⟩ := hco.2 k c (IsUnit.mk0 _ hzc)
  have hgerm : ∀ i' : J k₀, ∃ t : X.presheaf.stalk (centre zz),
      genMap ξ p t = y ⟨k₀, i'⟩ / y ⟨k₀, i⟩ ∧ (Scheme.stalkClosedPointTo zz).hom t * z ⟨k₀, i⟩ = z ⟨k₀, i'⟩ := by
    intro i'
    obtain ⟨r, ⟨_, t, h1, h2⟩, h3⟩ := hrat i'
    exact ⟨t, h1, by rw [h2, h3]⟩
  choose t ht ht' using hgerm
  have hchart : InChart ξ (fun i' : J k₀ => y ⟨k₀, i'⟩) i p := ⟨hyi, fun i' => ⟨t i', ht i'⟩⟩
  have hreg : ∀ j, y ⟨k, j⟩ / y ⟨k, c⟩ ∈ regAt ξ p := by
    intro j
    obtain ⟨r, ⟨_, u, h1, _⟩, _⟩ := hrat' j
    exact ⟨u, h1⟩
  choose s hsB hsU hsa using fun j => ((hE p hfib).2 i hchart).1 _ (hreg j)
  have hSU : unitAt ξ p (∏ j, s j) := by
    refine ⟨Finset.prod_ne_zero_iff.2 fun j _ => (hsU j).1, Subring.prod_mem _ fun j _ => (hsU j).2.1, ?_⟩
    rw [← Finset.prod_inv_distrib]
    exact Subring.prod_mem _ fun j _ => (hsU j).2.2
  have hSa : ∀ j, (∏ j, s j) * (y ⟨k, j⟩ / y ⟨k, c⟩) ∈
      Algebra.adjoin ℚ (Set.range fun j => y ⟨k₀, j⟩ / y ⟨k₀, i⟩) := by
    intro j
    rw [← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ j), mul_right_comm]
    exact Subalgebra.mul_mem _ (hsa j) (Subalgebra.prod_mem _ fun l _ => hsB l)
  obtain ⟨N, n, F, hN, hF, he⟩ := common_denominator (x := fun i' : J k₀ => y ⟨k₀, i'⟩) (i := i)
    (b := fun j => (∏ j, s j) * (y ⟨k, j⟩ / y ⟨k, c⟩)) fun j =>
      isFormQuot_of_mem (x := fun i' : J k₀ => y ⟨k₀, i'⟩) (i := i) hyi (hSa j)
  obtain ⟨e, heu, hee⟩ := exists_unit_germ hinj hSU
  refine ⟨n, F, hF, fun j => ?_, ?_⟩
  · rw [he j, he c, div_self hyc]
    field_simp
  · refine aeval_ne_zero_of_unit (x := fun i' : J k₀ => y ⟨k₀, i'⟩) (w := fun i' : J k₀ => z ⟨k₀, i'⟩) (i := i)
      (genMap ξ p) hinj (Scheme.stalkClosedPointTo zz).hom hyi hzi t ht ht' hN (hF c) heu ?_
    rw [he c, div_self hyc, _root_.mul_one, hee]
end GlobalTheory.CompanionTheory.Ar.BlockRatio
