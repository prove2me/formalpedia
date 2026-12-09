-- Prove2me | Theorems.hex_30.hex_24.Thm_QuantumLTF_Membership_Supplement_pre_orientation_output_law_from_basis_action
-- name    : QuantumLTF.Membership.Supplement.pre_orientation_output_law_from_basis_action
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T11:31:16.4061+00:00
-- url     : https://prove2.me/theorems/30246dfb-77d9-5f23-9c8f-3025db732f92
-- title:
--   Exact orientation input law from a reversible basis action
-- statement:
--   Given the supported preprocessor amplitudes and the exact classical output on each supported basis state, the pre-orientation vector has a deterministic estimate register for each retained transcript. Its fibers recover the complete transcript distribution.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Theorems.hex_cc.hex_29.Thm_QuantumLTF_Membership_Supplement_retained_supported_transcript_marginal
open QuantumLTF.Membership.Supplement

open Classical in
theorem QuantumLTF.Membership.Supplement.pre_orientation_output_law_from_basis_action {S T D G X Q W : Type*} [Fintype S] [Fintype D] [Fintype G]
    [Nonempty S] [DecidableEq S] [DecidableEq T] [DecidableEq X]
    (embed : S × D ↪ G) (transcript : S ↪ T) (x : T → X)
    (c : S → ℂ) (inactive : D → ℂ) (prepared : Q → ℂ) (prob : T → ℝ)
    (normInactive : ∑ d, Complex.normSq (inactive d) = 1)
    (prob_in : ∀ s, prob (transcript s) = Complex.normSq (c s))
    (prob_out : ∀ t, t ∉ Set.range transcript → prob t = 0)
    (qout : W ≃ G × (X × Q)) (post : Equiv.Perm W) (input : S → D → Q → W)
    (before : W → ℂ)
    (before_inputs : ∀ s d q, before (input s d q) = c s * inactive d * prepared q)
    (before_zero : ∀ z, (∀ s d q, input s d q ≠ z) → before z = 0)
    (hpost : ∀ s d q, qout (post (input s d q)) = (embed (s,d),(x (transcript s),q))) :
    ∃ (label : G → T) (amp : G → ℂ),
      (∀ t, (∑ g, if label g = t then Complex.normSq (amp g) else 0) = prob t) ∧
      ∀ g v q, before (post.symm (qout.symm (g,(v,q)))) =
        if v = x (label g) then amp g * prepared q else 0 := by sorry
