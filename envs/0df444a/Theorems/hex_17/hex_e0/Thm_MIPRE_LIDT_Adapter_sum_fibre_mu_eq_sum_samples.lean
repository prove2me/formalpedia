-- Prove2me | Theorems.hex_17.hex_e0.Thm_MIPRE_LIDT_Adapter_sum_fibre_mu_eq_sum_samples
-- name    : MIPRE.LIDT.Adapter.sum_fibre_mu_eq_sum_samples
-- status  : Proved
-- author  : @thomasvidick
-- created : 2026-10-17T01:00:57.898382+00:00
-- url     : https://prove2.me/theorems/17e0ce32-5cc0-4a08-9a25-d956ce24dcba
-- title:
--   Lemma sum_fibre_mu_eq_sum_samples of the MIP* = RE formalization
-- statement:
--   A statement of the module `MIPRE.Background.LIDT.Adapter.Weights` of the MIP\* = RE formalization (commit `70cbf1c` of vidick/MIPRE-formalization). The seeded-CL adapter, part 5: both tests' distributions, as counts. The reduction's remaining obligation is a push-forward bound between the two tests' question distributions, and both are defined as sums over a `Sample` type against an indicator. So the first thing to do is to turn each into a *count*, after which the bound is arithmetic on cardinalities rather than on sums. * `clGame`'s distribution is uniform over its samples, so it is the number of samples producing the question pair, over the total (`clGame_μ_eq`). * `lidtGame`'s is not uniform — its three subtests are weighted `1/3`…
--
--   **Formal statement.** In Lean, with the scope shown:
--
--   ```lean
--   open MIPRE
--   open MIPRE.LIDT
--   open MIPRE.LIDT.Adapter
--   open Finset MIPRE.LIDT MIPRE.LIDT.CL
--   variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m d ldc : ℕ} [NeZero m]
--
--   theorem MIPRE.LIDT.Adapter.sum_fibre_mu_eq_sum_samples (f g : Question F m → CL.Question F m)
--       (x y : CL.Question F m) :
--       (∑ x' ∈ Finset.univ.filter (fun x' => f x' = x),
--           ∑ y' ∈ Finset.univ.filter (fun y' => g y' = y), (lidtGame F m d).μ x' y')
--         = ∑ s ∈ Finset.univ.filter (fun s : Sample F m =>
--             f s.questions.1 = x ∧ g s.questions.2 = y), s.weight
--   ```
--
--   **Formalization Note** `MIPRE.LIDT.Adapter.sum_fibre_mu_eq_sum_samples` is declared in `MIPRE/Background/LIDT/Adapter/Weights.lean`, lines 442–501. The binders, hypotheses and conclusion are exactly those of the Lean statement above; the uploaded statement elaborates to the same type as the declaration in the repository (there named `MIPRE.LIDT.Adapter.sum_fibre_μ_eq_sum_samples`; renamed for the platform, which requires ASCII identifiers). The definitions it mentions are those of the published definition bundles of the module's import closure.
-- source:
--   https://github.com/vidick/MIPRE-formalization/blob/70cbf1c52e3d5e1dff1162fdf952c9a9f4bd99ed/MIPRE/Background/LIDT/Adapter/Weights.lean#L442-L501

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.DeriveFintype
import Definitions.hex_28.hex_94.Def_MIPRE_Foundations_Games
import Definitions.hex_d4.hex_db.Def_MIPRE_Foundations_Distances
import Definitions.hex_d9.hex_5d.Def_MIPRE_Background_LIDT_Game
import Definitions.hex_32.hex_a9.Def_MIPRE_Foundations_CL_Register
import Definitions.hex_92.hex_c1.Def_MIPRE_Foundations_CL_Canonical
import Definitions.hex_a4.hex_49.Def_MIPRE_Background_LIDT_CLGame
import Definitions.hex_17.hex_e9.Def_MIPRE_Foundations_GameTransport
import Definitions.hex_96.hex_6d.Def_MIPRE_Foundations_GameAdapt
import Definitions.hex_f4.hex_a8.Def_MIPRE_Background_LIDT_Adapter_Geometry
import Definitions.hex_d3.hex_f5.Def_MIPRE_Background_LIDT_Adapter_Seeds
import Definitions.hex_eb.hex_56.Def_MIPRE_Background_LIDT_Adapter_Reparam
import Definitions.hex_e2.hex_e5.Def_MIPRE_Background_LIDT_Adapter_Strategy
import Definitions.hex_0c.hex_b4.Def_MIPRE_Background_LIDT_Adapter_Weights

open MIPRE
open MIPRE.LIDT
open MIPRE.LIDT.Adapter
open Finset MIPRE.LIDT MIPRE.LIDT.CL
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m d ldc : ℕ} [NeZero m]

theorem MIPRE.LIDT.Adapter.sum_fibre_mu_eq_sum_samples (f g : Question F m → CL.Question F m)
    (x y : CL.Question F m) :
    (∑ x' ∈ Finset.univ.filter (fun x' => f x' = x),
        ∑ y' ∈ Finset.univ.filter (fun y' => g y' = y), (lidtGame F m d).μ x' y')
      = ∑ s ∈ Finset.univ.filter (fun s : Sample F m =>
          f s.questions.1 = x ∧ g s.questions.2 = y), s.weight := by sorry
