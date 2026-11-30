-- Prove2me | solution 1 for Erdos274.ApexCharging.W_up_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T19:08:01.073543+00:00
-- url     : https://prove2.me/submissions/fb35d233-133c-4826-8b5c-bc1ede85b1e2

module
public import Definitions.hex_78.hex_e2.Def_Erdos274_KnownCases_Solvable_ExpWeight
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Order.UpperLower.Closure
public import Definitions.hex_c9.hex_eb.Def_Erdos274_KnownCases_Solvable_ApexCharging
public import Theorems.hex_8f.hex_4c.Thm_Erdos274_ExpWeight_W_Ici
public import Theorems.hex_fc.hex_67.Thm_Erdos274_ExpWeight_W_biUnion_le
public import Theorems.hex_9f.hex_13.Thm_Erdos274_ExpWeight_W_empty
public import Theorems.hex_9b.hex_16.Thm_Erdos274_ExpWeight_W_mono
public import Theorems.hex_db.hex_05.Thm_Erdos274_ExpWeight_W_union_le
public import Theorems.hex_01.hex_b7.Thm_Erdos274_SevenClosure_W_biUnion_le
attribute [local simp] Erdos274.ExpWeight.W_empty



set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.ApexCharging
open Set ExpWeight
open scoped ENNReal
variable {ι : Type*}
namespace Erdos274.ApexCharging
theorem _root_.solution [Fintype ι] {r : ι → ℝ≥0∞} (H₀ A : Finset (ι → ℕ)) :
    W r (up (H₀ : Set (ι → ℕ))) ≤ W r (up (A : Set (ι → ℕ))) +
      W r univ * ∑ h ∈ H₀ \ A, w r h := by
  classical
  have hsub : up (H₀ : Set (ι → ℕ)) ⊆ up (A : Set (ι → ℕ)) ∪ ⋃ h ∈ H₀ \ A, Ici h := by
    rintro z ⟨g, hg, hgz⟩
    by_cases hgA : g ∈ A
    · exact Or.inl ⟨g, hgA, hgz⟩
    · exact Or.inr (mem_iUnion₂.2 ⟨g, Finset.mem_sdiff.2 ⟨hg, hgA⟩, hgz⟩)
  calc W r (up (H₀ : Set (ι → ℕ)))
      ≤ W r (up (A : Set (ι → ℕ))) + W r (⋃ h ∈ H₀ \ A, Ici h) :=
        (W_mono hsub).trans (W_union_le _ _)
    _ ≤ W r (up (A : Set (ι → ℕ))) + ∑ h ∈ H₀ \ A, W r (Ici h) := by
        gcongr
        exact ExpWeight.W_biUnion_le r _ _
    _ = W r (up (A : Set (ι → ℕ))) + W r univ * ∑ h ∈ H₀ \ A, w r h := by
        rw [Finset.mul_sum]
        simp only [W_Ici, mul_comm]
end Erdos274.ApexCharging
