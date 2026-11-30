-- Prove2me | Theorems.hex_30.hex_22.Thm_ThreeSumFuture_alphabet_words_in_subspace
-- name    : ThreeSumFuture.alphabet_words_in_subspace
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T00:11:46.562853+00:00
-- url     : https://prove2.me/theorems/3022a871-8ade-5f1d-bce0-c354322d665c
-- title:
--   A rank-d subspace contains at most k^d words over a k-letter alphabet
-- statement:
--   Embed a finite nonempty alphabet A into a field K coordinatewise. If a collection of words takes its values in a linear subspace V of the ambient coordinate space, then its cardinality is at most |A| to the power dim_K V. In particular, more than 27 ternary words in one raw-label fiber force four linearly independent words.
-- source:
--   Coordinate restriction bound used for raw-label batches in the fixed-histogram weighted-cache 3SUM interpolation obstruction.

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Fintype.Pi

theorem ThreeSumFuture.alphabet_words_in_subspace {K I A : Type} [Field K] [Fintype I] [Fintype A] [Nonempty A]
    (encode : A → K) (hencode : Function.Injective encode)
    (V : Submodule K (I → K)) (words : Finset (I → A))
    (hwords : ∀ w ∈ words, (fun i => encode (w i)) ∈ V) :
    words.card ≤ Fintype.card A ^ Module.finrank K V := by sorry
