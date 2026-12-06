-- Prove2me | solution 1 for Tile.Construction.Passes.Lift.Lift1RouteJ.faces_all
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-22T21:42:02.180992+00:00
-- url     : https://prove2.me/submissions/ed2cca1f-797c-4985-a040-73bab757d4b5

import Definitions.hex_47.hex_14.Def_Tile_Construction_Passes_Lift_Lift1RouteJBase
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
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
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
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Init.Data.String.Lemmas.Intercalate
import Init.Data.String.Lemmas.Pattern.Split.Basic
import Init.Data.String.Lemmas.Pattern.String.ForwardSearcher
import Mathlib.Data.String.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Passes.Out.BtermLiftJCell
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.BtermLiftJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.SelectKeyedRoute (xp xm yp ym zp zm)

theorem mem_dirs (d : Direction 3) : d ∈ dirs := by
  obtain ⟨a, s⟩ := d
  fin_cases a <;> cases s <;> simp [dirs, xp, xm, yp, ym, zp, zm]

end Tile.Construction.Passes.Out.BtermLiftJ



end

-- source: Tile.Construction.Passes.Lift.Lift1RouteJBase
section

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.Lift1RouteJ

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lft1Control

open Tile.Construction.Passes.Lift.Lft1Route (RouteKey)

open Tile.Construction.Passes.Lift.Lift1J (Parity Pt SMove relabel relabelMove)

section Mirror

open Tile.Construction.Passes.Lift.Lft1Route (point prior)

open Tile.Construction.Passes.Fan.StructuralGuide (toward)

open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints)

end Mirror

section Shear

variable (base : LR → String)

end Shear

section LocalCheck

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs mv dv P)

open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo)

/-- The face grammar, kernel-checked on the five fixed blocks. -/
theorem facesOK_true : facesOK = true := by decide +kernel

end LocalCheck

section RouteRef

open Tile.Construction.Passes.Out.BtermLiftJ (dirs mem_dirs)

open Tile.Construction.Passes.Lift.Lift1J (tileEqB)

theorem headE_mem {L : List EntR} (h : ∀ x ∈ L, x ∈ allE) : headE L ∈ allE := by
  cases L with
  | nil => exact luE_mem
  | cons x L => exact h x (by simp)

theorem faceOKR_sound {en : EntR} {nx : List EntR} (hnx : ∀ n ∈ nx, n ∈ allE) {e : Direction 3}
    (h : faceOKR en nx e = true) : FaceR en e := by
  unfold faceOKR at h
  cases ht : en.t e with
  | none => exact Or.inl ht
  | some l =>
    rw [ht] at h
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨n, hn, h1, h2⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨n, hnx n hn, h1, by rw [ht, h2]⟩)

theorem facesCk_sound {last : List EntR} (hl : ∀ n ∈ last, n ∈ allE) :
    ∀ L : List EntR, (∀ x ∈ L, x ∈ allE) → facesCk last L = true →
      ∀ en ∈ L, (en.t en.ind).isSome ∧ ∀ e, FaceR en e
  | [], _, _ => by simp
  | [en], _, h => by
    intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    simp only [facesCk, Bool.and_eq_true, List.all_eq_true] at h
    exact ⟨h.1, fun e => faceOKR_sound hl (h.2 e (mem_dirs e))⟩
  | en :: en' :: rest, hsub, h => by
    simp only [facesCk, Bool.and_eq_true, List.all_eq_true] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨h.1.1, fun e => faceOKR_sound (by simpa using hsub en' (by simp))
        (h.1.2 e (mem_dirs e))⟩
    · exact facesCk_sound hl (en' :: rest) (fun y hy => hsub y (List.mem_cons_of_mem _ hy))
        h.2 x hx

theorem sub_allE : (∀ x ∈ eT, x ∈ allE) ∧ (∀ x ∈ eLo true, x ∈ allE) ∧
    (∀ x ∈ eLo false, x ∈ allE) ∧ (∀ x ∈ eW, x ∈ allE) ∧ (∀ x ∈ eH, x ∈ allE) := by
  simp only [allE, List.mem_append, List.mem_singleton]
  exact ⟨fun x h => by simp [h], fun x h => by simp [h], fun x h => by simp [h],
    fun x h => by simp [h], fun x h => by simp [h]⟩

/-- **The route face grammar**: every entry has a non-blank receiving face and
every face is blank, receiving, or producing towards a receiving face. -/
theorem faces_all_proof : ∀ en ∈ allE, (en.t en.ind).isSome ∧ ∀ e, FaceR en e := by
  have h := facesOK_true
  simp only [facesOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, -⟩ := h
  obtain ⟨sT, sLt, sLf, sW, sH⟩ := sub_allE
  intro en hen
  simp only [allE, List.mem_append, List.mem_singleton] at hen
  rcases hen with ((((hen | hen) | hen) | hen) | hen) | rfl
  · exact facesCk_sound (by simp [headE_mem sLt, headE_mem sH]) eT sT h1 en hen
  · exact facesCk_sound (by simp [headE_mem sW]) _ sLt h2 en hen
  · exact facesCk_sound (by simp [headE_mem sW]) _ sLf h3 en hen
  · exact facesCk_sound (by simp [headE_mem sLf, headE_mem sH]) eW sW h4 en hen
  · exact facesCk_sound (by simp [luE_mem]) eH sH h5 en hen
  · exact facesCk_sound (by simp) [luE] (by simp [luE_mem]) h6 luE (by simp)

end RouteRef

end Tile.Construction.Passes.Lift.Lift1RouteJ



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Passes in
open Tile.Construction.Passes.Lift in
open Tile.Construction.Passes.Lift.Lift1RouteJ in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Lift.Lft1Control in
open Tile.Construction.Passes.Lift.Lft1Route (RouteKey) in
open Tile.Construction.Passes.Lift.Lift1J (Parity Pt SMove relabel relabelMove) in
open Tile.Construction.Passes.Lift.Lft1Route (point prior) in
open Tile.Construction.Passes.Fan.StructuralGuide (toward) in
open Tile.Construction.Passes.Delay.StructuralRouteGeometry (tailPoints lowerPoints headPoints) in
open Tile.Construction.Passes.Out.BtermLiftJ (dirs mv dv P) in
open Tile.Construction.Passes.Lift.Lift1J (P3 dirTo) in
open Tile.Construction.Passes.Out.BtermLiftJ (dirs) in
open Tile.Construction.Passes.Lift.Lift1J (tileEqB) in
theorem solution :
    ∀ en ∈ allE, (en.t en.ind).isSome ∧ ∀ e, FaceR en e :=
  @Tile.Construction.Passes.Lift.Lift1RouteJ.faces_all_proof
end
