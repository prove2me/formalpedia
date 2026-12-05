-- Prove2me | solution 1 for GlobalTheory.BCAllPlaces.allRep_foldr
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:09:06.372786+00:00
-- url     : https://prove2.me/submissions/337c860e-780b-4d1c-84a5-8b495fd37677

import Definitions.hex_20.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaloisRepBaseChangeTwist

open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
open GlobalTheory GlobalTheory.BCAllPlaces
open Formalism.MainNotions.SumRepresentations.At GlobalTheory.TwistLG GlobalTheory.BCGal

variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N) (i : N.Loc)

theorem solution (hGal : TieGal N A) {α : Type} (m : α → ℕ) (L : α → ∀ w, A.LP w) :
    ∀ xs : List α, xs ≠ [] → (∀ x ∈ xs, AllRep N A i (m x) (L x)) →
      AllRep N A i (xs.map m).sum fun w => xs.foldr (fun x acc => A.lpSum (L x w) acc) (A.lpZero w) := by
  intro xs
  induction xs with
  | nil => intro h; exact (h rfl).elim
  | cons x xs ih =>
    intro _ h
    cases xs with
    | nil => simpa [A.lpSum_zero] using h x (by simp)
    | cons y ys =>
      have ht := ih (by simp) (fun z hz => h z (List.mem_cons_of_mem x hz))
      simpa only [List.map_cons, List.sum_cons, List.foldr_cons] using
        (GlobalTheory.BCAllPlaces.AllRep.sum N A i hGal (h x (by simp)) ht)
