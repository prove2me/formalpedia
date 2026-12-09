-- Prove2me | Theorems.hex_27.hex_2d.Thm_QuantumLTF_Membership_Supplement_retained_spectator_exact_marginal
-- name    : QuantumLTF.Membership.Supplement.retained_spectator_exact_marginal
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T01:15:37.084225+00:00
-- url     : https://prove2.me/theorems/272d3199-311c-5efb-a8df-29848a691c64
-- title:
--   Exact transcript marginal for retained spectator coordinates
-- statement:
--   If the physical spectator word injectively records a transcript and a normalized dormant register, its fibers recover the transcript probabilities exactly. The physical vector has the prescribed deterministic estimate bits and the independent prepared-register amplitude.
-- source:
--   Finite tomography implementation for Haah et al., https://arxiv.org/abs/2302.14066, Appendix C

import Mathlib

theorem QuantumLTF.Membership.Supplement.retained_spectator_exact_marginal {T D G X Q : Type*} [Fintype T] [Fintype D] [Fintype G] [Nonempty T] [DecidableEq T] [DecidableEq X]
    (embed : T × D ↪ G) (x : T → X) (c : T → ℂ) (inactive : D → ℂ) (prepared : Q → ℂ)
    (normInactive : ∑ d, Complex.normSq (inactive d) = 1)
    (out : G → X → Q → ℂ)
    (onRange : ∀ t d v q, out (embed (t,d)) v q =
      if v = x t then c t * inactive d * prepared q else 0)
    (offRange : ∀ g, g ∉ Set.range embed → ∀ v q, out g v q = 0) :
    ∃ (label : G → T) (amp : G → ℂ),
      (∀ t, (∑ g, if label g = t then Complex.normSq (amp g) else 0) = Complex.normSq (c t)) ∧
      ∀ g v q, out g v q = if v = x (label g) then amp g * prepared q else 0 := by
  sorry
