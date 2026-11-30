-- Prove2me | solution 1 for DensityHalesJewett.FiniteUnions.exists_monochromaticUnions
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:42:08.168487+00:00
-- url     : https://prove2.me/submissions/7cbf672e-0490-469d-ad6f-aa24aa004467

module
public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Sort
public import Definitions.hex_fc.hex_23.Def_DensityHalesJewett_FiniteUnions
public import Theorems.hex_f2.hex_99.Thm_DensityHalesJewett_FiniteUnions_exists_minCanonical

set_option autoImplicit true
@[expose] public section
public section
open Finset
open Combinatorics
open DensityHalesJewett
open DensityHalesJewett.FiniteUnions
namespace DensityHalesJewett.FiniteUnions
theorem _root_.solution (C : Type*) [Finite C] (m : ℕ) :
    ∃ D : ℕ, ∀ d : Finset (Fin D) → C, ∃ E : Fin m → Finset (Fin D),
      (∀ i, (E i).Nonempty) ∧ (∀ i j, i ≠ j → Disjoint (E i) (E j)) ∧
        ∃ c, ∀ J : Finset (Fin m), J.Nonempty → d (J.biUnion E) = c := by
  classical
  let _ := Fintype.ofFinite C
  obtain ⟨D, hD⟩ := exists_minCanonical C ((m - 1) * Fintype.card C + 1)
  refine ⟨D, ?_⟩
  intro d
  obtain ⟨E, hE, hEE, f, hf⟩ := hD d
  obtain ⟨c, -, hcard⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := Finset.univ)
      (t := (Finset.univ : Finset C)) (f := f) (n := m - 1) (fun a _ ↦ Finset.mem_univ _) (by
        simp only [Finset.card_univ, Fintype.card_fin]
        rw [Nat.mul_comm]
        omega)
  obtain ⟨T, hTsub, hTcard⟩ :=
    Finset.exists_subset_card_eq (s := {i | f i = c}) (n := m) (by omega)
  refine ⟨fun j ↦ E (T.orderEmbOfFin hTcard j), fun j ↦ hE _,
    fun i j hij ↦ hEE _ _ fun h ↦ hij ((T.orderEmbOfFin hTcard).injective h), c, ?_⟩
  intro J hJ
  rw [← Finset.image_biUnion, hf _ (hJ.image _)]
  obtain ⟨j, -, hj⟩ :=
    Finset.mem_image.1 (Finset.min'_mem _ (hJ.image (T.orderEmbOfFin hTcard)))
  rw [← hj]
  simpa using hTsub (T.orderEmbOfFin_mem hTcard j)
end DensityHalesJewett.FiniteUnions
