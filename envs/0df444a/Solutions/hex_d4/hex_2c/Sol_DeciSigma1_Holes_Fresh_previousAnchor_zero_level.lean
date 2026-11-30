-- Prove2me | solution 1 for DeciSigma1.Holes.Fresh.previousAnchor_zero_level
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T13:48:33.697746+00:00
-- url     : https://prove2.me/submissions/a365b591-6851-4982-9cb5-45ebbd59ecfc

module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Definitions.hex_f1.hex_df.Def_LeanPool_DeciSigma1_Holes_Fresh_ChannelPreservation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Definitions.hex_06.hex_4d.Def_LeanPool_DeciSigma1_Holes_Fresh_Bound
public import Theorems.hex_2a.hex_32.Thm_DeciSigma1_Holes_Fresh_le_previousAnchor
public import Theorems.hex_91.hex_5e.Thm_DeciSigma1_Holes_Fresh_previousAnchor_le


set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Holes DeciSigma1.Holes.Fresh
open DeciSigma1.Readers
open Finset
variable {α : Type} [DecidableEq α] {k : ℕ} {W : Fin k → List α}
variable {S : Type} [Fintype S] [DecidableEq S] {T : Table α S k}
namespace DeciSigma1.Holes.Fresh
theorem _root_.solution (l : Fin k) {q : ℕ}
    (hq : 1 ≤ q) (hql : q ≤ (W l).length) : previousAnchor (anchors W 0 l) q = q - 1 := by
  apply le_antisymm
  · exact previousAnchor_le (fun p _ hp => by omega)
  · by_cases h1 : q = 1
    · omega
    · apply le_previousAnchor
      · exact mem_insert_of_mem (mem_Icc.mpr ⟨by omega, by omega⟩)
      · omega
end DeciSigma1.Holes.Fresh
