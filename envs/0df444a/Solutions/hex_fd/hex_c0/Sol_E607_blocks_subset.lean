-- Prove2me | solution 1 for E607.blocks_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:24:46.069961+00:00
-- url     : https://prove2.me/submissions/261cc08d-c43d-4cee-b7e8-4f11bf65dd26

module
public import Mathlib
public import Definitions.hex_ea.hex_de.Def_Erdos607_Solution

set_option autoImplicit true
@[expose] public section
open Set Finset
attribute [instance] Classical.propDecidable
open E607
namespace E607
theorem _root_.solution (P : Finset (ℝ × ℝ)) (B : Finset (ℝ × ℝ))
    (hB : B ∈ blocks P) : B ⊆ P := by
  have hB' : B ∈ (Finset.biUnion P (fun p => Finset.image (fun q => collinearSet P p q) (P.erase p))).filter (fun B => 2 ≤ B.card) := by
    simpa [blocks] using hB
  have hBf : B ∈ Finset.biUnion P (fun p => Finset.image (fun q => collinearSet P p q) (P.erase p)) :=
    (Finset.mem_filter.mp hB').1
  rcases (Finset.mem_biUnion.mp hBf) with ⟨p, hp, hBim⟩
  rcases (Finset.mem_image.mp hBim) with ⟨q, hq, rfl⟩
  intro z hz
  rw [collinearSet] at hz
  exact (Finset.mem_filter.mp hz).1
end E607
