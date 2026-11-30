-- Prove2me | Theorems.hex_20.hex_0e.Thm_GlobalTheory_HermNbr_graph_sum
-- name    : GlobalTheory.HermNbr.graph_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:20:30.199963+00:00
-- url     : https://prove2.me/theorems/200e9be6-8d91-40f4-837f-16dd82b60a90
-- title:
--   Herm Nbr: graph sum
-- statement:
--   The Herm Nbr construction uses the graph sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HfAlgSmulRight.lean#L136-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HfAlgSmulRight.lean#L136-L238

import Mathlib
import Definitions.hex_d3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HfAlgSmulRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory GlobalTheory.HermNbr
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {r : ℕ}
open scoped BigOperators
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {r : ℕ}

theorem GlobalTheory.HermNbr.graph_sum {X : Type} (S : Set X) (i : X → X → ℕ)
    (Nb : X → Set X) (Q : ℕ) (hQ : 2 ≤ Q)
    (s D : ℝ) (hs : 0 < s) (hD : 0 ≤ D)
    (hρ : D * (Q : ℝ) ^ (-s) < 1)
    (hself : ∀ L ∈ S, i L L = 1)
    (hstep : ∀ L ∈ S, ∀ Λ ∈ S, L ≠ Λ → i L Λ ≠ 0 →
      ∃ L' ∈ Nb L, L' ∈ S ∧ i L' Λ ≠ 0 ∧ Q * i L' Λ ≤ i L Λ)
    (hcard : ∀ L ∈ S, ∀ t : Finset X, (t : Set X) ⊆ Nb L → (t.card : ℝ) ≤ D)
    (L : X) (hL : L ∈ S) (C : Finset X) (hC : (C : Set X) ⊆ S) (hLC : L ∉ C) :
    ∑ Λ ∈ C, (i L Λ : ℝ) ^ (-s) ≤
      D * (Q : ℝ) ^ (-s) / (1 - D * (Q : ℝ) ^ (-s)) := by sorry
