-- Prove2me | solution 1 for Tile.Construction.Select.Select.BF3e.out_endCheck
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:37:27.492816+00:00
-- url     : https://prove2.me/submissions/3ceed1a1-0c07-4d16-8aef-dd409f696f56

import Theorems.hex_ca.hex_3b.Thm_Tile_Construction_Select_Select_BF3e_out_side
import Theorems.hex_8d.hex_28.Thm_Tile_Construction_Select_Select_BF_out_endCheck
import Definitions.hex_5e.hex_a0.Def_Tile_Construction_Select_Transfer
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Init.Core
import Init.Data.List.Basic
import Init.Prelude

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Select.BF3eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- All BF tables have the same key table. -/
theorem keyTable_eq : BF3e.keyTable = BF.keyTable := id rfl

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Select.BF3eInstance
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

/-- **The BF3e machine table agrees with the `BF` table outside `diffStates`.** -/
theorem tables_agree : Data.TablesAgree diffStates BF.data data :=
  Data.TablesAgree.of_check (by decide) (by decide +kernel)
    BF3e.keyTable_eq.symm
    (show [BF.keyALIGN, BF.keyFUP, BF.keyPACE, BF.keyBterm] =
      [BF3e.keyALIGN, BF3e.keyFUP, BF3e.keyPACE, BF3e.keyBterm] from rfl)

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Select.OutSide
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

/-- The key of a wrapped OUT state does not read the digit value. -/
theorem keyG_outRelabel (d : Fin 4) (g : Ph × (ℕ × OState)) :
    keyG outKeyN (outRelabel d g) = keyG outKeyN g := rfl

namespace Data

variable {d : Fin 4} {R : List ℕ} {D E : Data} {kb : ℕ}
  {L M : List ((Ph × (ℕ × OState)) × ℕ)}

theorem outSideB_left (h : outSideB d R D kb L M = true) {x : (Ph × (ℕ × OState)) × ℕ}
    (hx : x ∈ L) :
    (if x.1.2.1 = 2 then
      decide (x.1.2.2.dig < 4) && decide (lookupCode M (outRelabel d x.1) = some x.2) &&
        !R.contains x.2
    else D.rowCheckB (gstep (outStepN d)) (admG outAdm) outAlphabet L x &&
      D.endScanCheckB (keyG outKeyN) (kidOut kb) [x]) = true := by
  unfold outSideB at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  exact h.1 x hx

theorem outSideB_post (h : outSideB d R D kb L M = true) {x : (Ph × (ℕ × OState)) × ℕ}
    (hx : x ∈ L)
    (hn : x.1.2.1 = 2) :
    x.1.2.2.dig < 4 ∧ lookupCode M (outRelabel d x.1) = some x.2 ∧ R.contains x.2 = false := by
  have h1 := outSideB_left h hx
  rw [if_pos hn] at h1
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h1
  exact ⟨h1.1.1, h1.1.2, h1.2⟩

theorem outSideB_pre (h : outSideB d R D kb L M = true) {x : (Ph × (ℕ × OState)) × ℕ}
    (hx : x ∈ L)
    (hn : ¬x.1.2.1 = 2) :
    D.rowCheckB (gstep (outStepN d)) (admG outAdm) outAlphabet L x = true ∧
      D.endScanCheckB (keyG outKeyN) (kidOut kb) [x] = true := by
  have h1 := outSideB_left h hx
  rw [if_neg hn, Bool.and_eq_true] at h1
  exact h1

/-- **The side-`d` OUT end check from the side-`0` one.** -/
theorem outSide_endScanCheckB (hrel : outSideB d R D kb L M = true) (h : TablesAgree R E D)
    (hE : E.endScanCheckB (keyG outKeyN) (kidOut kb) M = true) :
    D.endScanCheckB (keyG outKeyN) (kidOut kb) L = true := by
  unfold Data.endScanCheckB at hE ⊢
  rw [List.all_eq_true] at hE ⊢
  intro x hx
  by_cases hn : x.1.2.1 = 2
  · obtain ⟨-, hlook, hR⟩ := outSideB_post hrel hx hn
    have hx0 := hE _ (mem_of_lookupCode hlook)
    dsimp only at hx0
    rw [h.tableScan _ _ hR, h.keyOf_eq, h.keyOK_eq, keyG_outRelabel] at hx0
    exact hx0
  · have h1 := (outSideB_pre hrel hx hn).2
    unfold Data.endScanCheckB at h1
    simpa only [List.all_cons, List.all_nil, Bool.and_true] using h1

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.BF3eOut
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

/-- **The OUT end check** (the `BF` check, transferred through `out_side`). -/
theorem out_endCheck_proof :
    data.endScanCheckB (keyG outKeyN) (kidOut keyBterm) (outCodeOf outCode) = true :=
  Data.outSide_endScanCheckB out_side tables_agree BF.out_endCheck

end Tile.Construction.Select.Select.BF3e



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Select in
open Tile.Construction.Select.Select in
open Tile.Construction.Select.Select.BF3e in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Passes.Choice in
open Tile.Construction.Select.Select in
open Tile.Construction.Passes.Out.CarriedWord in
theorem solution :
    data.endScanCheckB (keyG outKeyN) (kidOut keyBterm) (outCodeOf outCode) = true :=
  @Tile.Construction.Select.Select.BF3e.out_endCheck_proof
end
