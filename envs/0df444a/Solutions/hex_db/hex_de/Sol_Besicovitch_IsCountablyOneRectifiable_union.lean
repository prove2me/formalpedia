-- Prove2me | solution 1 for Besicovitch.IsCountablyOneRectifiable.union
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:12:29.565906+00:00
-- url     : https://prove2.me/submissions/16596117-02e7-4aa6-b5ac-0a74e24efd94

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Mathlib.Data.Nat.Pairing
public import Definitions.hex_dc.hex_8a.Def_Besicovitch_Rectifiability_Basic
public import Theorems.hex_d1.hex_76.Thm_Besicovitch_isCountablyOneRectifiable_empty
public import Theorems.hex_89.hex_8c.Thm_Besicovitch_isCountablyOneRectifiable_iUnion
attribute [local simp] Besicovitch.isCountablyOneRectifiable_empty

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped MeasureTheory NNReal
open Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
namespace Besicovitch
namespace IsCountablyOneRectifiable
theorem _root_.solution {s t : Set X} (hs : IsCountablyOneRectifiable s)
    (ht : IsCountablyOneRectifiable t) : IsCountablyOneRectifiable (s ∪ t) := by
  rw [show s ∪ t = (⋃ n : ℕ, if n = 0 then s else t) by
    ext x
    constructor
    · rintro (hxs | hxt)
      · exact mem_iUnion_of_mem 0 (by simpa using hxs)
      · exact mem_iUnion_of_mem 1 (by simpa using hxt)
    · intro hx
      obtain ⟨n, hxn⟩ := mem_iUnion.mp hx
      by_cases hn : n = 0
      · exact Or.inl (by simpa [hn] using hxn)
      · exact Or.inr (by simpa [hn] using hxn)]
  apply isCountablyOneRectifiable_iUnion
  intro n
  split_ifs <;> assumption
end IsCountablyOneRectifiable
end Besicovitch
