-- Prove2me | solution 1 for Tile.Construction.Select.Select.BF1e.out_scanCheck
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T00:19:43.303401+00:00
-- url     : https://prove2.me/submissions/e3aaf5db-1427-47b8-91b0-2d5ef8f091a8

import Definitions.hex_5e.hex_a0.Def_Tile_Construction_Select_Transfer
import Theorems.hex_a1.hex_b1.Thm_Tile_Construction_Select_Select_BF1e_out_side
import Theorems.hex_37.hex_2b.Thm_Tile_Construction_Select_Select_BF_out_scanCheck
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

-- source: Tile.Construction.Select.BF1eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- All BF tables have the same key table. -/
theorem keyTable_eq : BF1e.keyTable = BF.keyTable := id rfl

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF1eInstance
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

/-- **The BF1e machine table agrees with the `BF` table outside `diffStates`.** -/
theorem tables_agree : Data.TablesAgree diffStates BF.data data :=
  Data.TablesAgree.of_check (by decide) (by decide +kernel)
    BF1e.keyTable_eq.symm
    (show [BF.keyALIGN, BF.keyFUP, BF.keyPACE, BF.keyBterm] =
      [BF1e.keyALIGN, BF1e.keyFUP, BF1e.keyPACE, BF1e.keyBterm] from rfl)

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.OutSide
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

theorem outUnlabel_outRelabel (d : Fin 4) (g : Ph × (ℕ × OState)) (h : g.2.2.dig < 4) :
    outUnlabel d (outRelabel d g) = g := by
  obtain ⟨p, n, ⟨dig, insel, seg, tgt, ok⟩⟩ := g
  have hd := d.isLt
  simp only at h
  simp only [outUnlabel, outRelabel, outUnrelQ, outRelQ, turnSeg, Prod.mk.injEq, OState.mk.injEq,
    true_and, and_true]
  omega

/-- The side-`0` segment index of a segment index below `4` is itself. -/
theorem turnSeg_zero_turnSeg (d : Fin 4) (k : ℕ) : turnSeg 0 (turnSeg d k) = turnSeg d k := by
  change ((k + (4 - d.val)) % 4 + (4 - 0)) % 4 = (k + (4 - d.val)) % 4
  omega

/-- **One OUT step commutes with the relabelling** (any symbol but a digit). -/
theorem outStep_relQ (d : Fin 4) (q : OState) (s : Sym) (hs : isD s = false) :
    outStep 0 (outRelQ d q) s = ((outStep d q s).1, outRelQ d (outStep d q s).2) := by
  cases s with
  | D x => simp [isD] at hs
  | SEG l => simp only [outStep, outRelQ, turnSeg_zero_turnSeg]
  | cnt b a => rfl
  | S st => rfl
  | B st dg => rfl
  | flag m em t => rfl
  | P x => rfl
  | E => rfl

theorem outStepN_ne_E (d : Fin 4) (g : ℕ × OState) (s : Sym) (hE : s ≠ Sym.E) :
    outStepN d g s =
      ((outStep d g.2 s).1, (g.1 + (if isD s then 1 else 0), normO (outStep d g.2 s).2)) := by
  cases s with
  | E => exact absurd rfl hE
  | _ => rfl

/-- **One finite OUT step commutes with the relabelling** (any symbol but a digit). -/
theorem outStepN_relQ (d : Fin 4) (g : ℕ × OState) (s : Sym) (hs : isD s = false) :
    outStepN 0 (g.1, outRelQ d g.2) s =
      ((outStepN d g s).1, ((outStepN d g s).2.1, outRelQ d (outStepN d g s).2.2)) := by
  by_cases hE : s = Sym.E
  · subst hE
    rfl
  · rw [outStepN_ne_E 0 _ s hE, outStepN_ne_E d g s hE, outStep_relQ d g.2 s hs]
    rfl

/-- A finite OUT step on any symbol but a digit keeps the digit count. -/
theorem outStepN_count (d : Fin 4) (g : ℕ × OState) (s : Sym) (hs : isD s = false) :
    (outStepN d g s).2.1 = g.1 := by
  by_cases hE : s = Sym.E
  · subst hE
    rfl
  · rw [outStepN_ne_E d g s hE]
    simp [hs]

/-- A finite OUT step on any symbol but a digit keeps the digit value. -/
theorem outStepN_dig (d : Fin 4) (g : ℕ × OState) (s : Sym) (hs : isD s = false) :
    (outStepN d g s).2.2.dig = g.2.dig := by
  cases s with
  | D x => simp [isD] at hs
  | E => rfl
  | _ => rfl

/-- Admissibility of a wrapped OUT step does not read the digit value. -/
theorem admG_outRelabel (d : Fin 4) (g : Ph × (ℕ × OState)) (s : Sym) :
    admG outAdm (outRelabel d g) s = admG outAdm g s := by
  cases s <;> rfl

/-- After both digits no digit is admissible. -/
theorem isD_of_admG (g : Ph × (ℕ × OState)) (s : Sym) (hn : g.2.1 = 2)
    (ha : admG outAdm g s = true) : isD s = false := by
  cases s with
  | D x => simp [admG, outAdm, hn] at ha
  | _ => rfl

/-- **A wrapped OUT step past the digits commutes with the relabelling.** -/
theorem gstep_outRelabel (d : Fin 4) (g : Ph × (ℕ × OState)) (s : Sym) (hn : g.2.1 = 2)
    (ha : admG outAdm g s = true) :
    gstep (outStepN 0) (outRelabel d g) s =
      ((gstep (outStepN d) g s).1, outRelabel d (gstep (outStepN d) g s).2) := by
  have hs := isD_of_admG g s hn ha
  have h := outStepN_relQ d g.2 s hs
  change (((outStepN 0 (g.2.1, outRelQ d g.2.2) s).1,
      (phStep g.1 s, (outStepN 0 (g.2.1, outRelQ d g.2.2) s).2)) :
        Sym × (Ph × (ℕ × OState))) = _
  rw [h]
  rfl

/-- A wrapped OUT step past the digits stays past the digits. -/
theorem gstep_count (d : Fin 4) (g : Ph × (ℕ × OState)) (s : Sym) (hn : g.2.1 = 2)
    (ha : admG outAdm g s = true) : (gstep (outStepN d) g s).2.2.1 = 2 := by
  change (outStepN d g.2 s).2.1 = 2
  rw [outStepN_count d g.2 s (isD_of_admG g s hn ha)]
  exact hn

/-- A wrapped OUT step past the digits keeps the digit value. -/
theorem gstep_dig (d : Fin 4) (g : Ph × (ℕ × OState)) (s : Sym) (hn : g.2.1 = 2)
    (ha : admG outAdm g s = true) : (gstep (outStepN d) g s).2.2.2.dig = g.2.2.dig := by
  change (outStepN d g.2 s).2.2.dig = g.2.2.dig
  exact outStepN_dig d g.2 s (isD_of_admG g s hn ha)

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

theorem outSideB_right (h : outSideB d R D kb L M = true) {y : (Ph × (ℕ × OState)) × ℕ}
    (hy : y ∈ M)
    (hn : y.1.2.1 = 2) :
    y.1.2.2.dig < 4 ∧ lookupCode L (outUnlabel d y.1) = some y.2 := by
  unfold outSideB at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  have h1 := h.2 y hy
  simp only [Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · simp [hn] at h1
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1

/-- **The side-`d` OUT symbol check from the side-`0` one.** -/
theorem outSide_scanCheckB (hrel : outSideB d R D kb L M = true) (h : TablesAgree R E D)
    (hE : E.scanCheckB (gstep (outStepN 0)) (admG outAdm) outAlphabet M = true) :
    D.scanCheckB (gstep (outStepN d)) (admG outAdm) outAlphabet L = true := by
  unfold Data.scanCheckB
  rw [List.all_eq_true]
  intro x hx
  by_cases hn : x.1.2.1 = 2
  · obtain ⟨hdig, hlook, hR⟩ := outSideB_post hrel hx hn
    have hrow := List.all_eq_true.mp hE _ (mem_of_lookupCode hlook)
    unfold Data.rowCheckB at hrow ⊢
    rw [List.all_eq_true] at hrow ⊢
    intro s hs
    have hrs := hrow s hs
    dsimp only at hrs
    cases ha : admG outAdm x.1 s with
    | false => rfl
    | true =>
      have ha0 : admG outAdm (outRelabel d x.1) s = true := (admG_outRelabel d x.1 s).trans ha
      simp only [ha0, Bool.not_true, Bool.false_or] at hrs
      simp only [Bool.not_true, Bool.false_or]
      rw [gstep_outRelabel d x.1 s hn ha] at hrs
      dsimp only at hrs
      cases hc : lookupCode M (outRelabel d (gstep (outStepN d) x.1 s).2) with
      | none =>
        rw [hc] at hrs
        simp at hrs
      | some c' =>
        rw [hc] at hrs
        have hback := (outSideB_right hrel (mem_of_lookupCode hc)
          (gstep_count d x.1 s hn ha)).2
        dsimp only at hback
        rw [outUnlabel_outRelabel d (gstep (outStepN d) x.1 s).2
          (by rw [gstep_dig d x.1 s hn ha]; exact hdig)] at hback
        rw [hback]
        rw [h.tableScan _ _ hR] at hrs
        exact hrs
  · exact (outSideB_pre hrel hx hn).1

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.BF1eOut
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

/-- **The OUT symbol check** (the `BF` check, transferred through `out_side`). -/
theorem out_scanCheck_proof :
    data.scanCheckB (gstep (outStepN ⟨side, by decide⟩)) (admG outAdm) outAlphabet
      (outCodeOf outCode) = true :=
  Data.outSide_scanCheckB out_side tables_agree BF.out_scanCheck

end Tile.Construction.Select.Select.BF1e



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Select in
open Tile.Construction.Select.Select in
open Tile.Construction.Select.Select.BF1e in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Construction.Passes.Choice in
open Tile.Construction.Select.Select in
open Tile.Construction.Passes.Out.CarriedWord in
theorem solution :
    data.scanCheckB (gstep (outStepN ⟨side, by decide⟩)) (admG outAdm) outAlphabet
      (outCodeOf outCode) = true :=
  @Tile.Construction.Select.Select.BF1e.out_scanCheck_proof
end
