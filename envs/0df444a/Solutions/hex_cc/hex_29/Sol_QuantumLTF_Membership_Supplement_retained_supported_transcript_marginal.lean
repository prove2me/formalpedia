-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.retained_supported_transcript_marginal
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T11:25:54.084774+00:00
-- url     : https://prove2.me/submissions/45e63628-4b41-4fec-af74-a32382bc6e04

import Mathlib
import Theorems.hex_27.hex_2d.Thm_QuantumLTF_Membership_Supplement_retained_spectator_exact_marginal

set_option autoImplicit false
set_option linter.all false

open QuantumLTF.Membership.Supplement

theorem solution {S T D G X Q : Type*} [Fintype S] [Fintype D] [Fintype G]
    [Nonempty S] [DecidableEq S] [DecidableEq T] [DecidableEq X]
    (embed : S × D ↪ G) (transcript : S ↪ T) (x : T → X)
    (c : S → ℂ) (inactive : D → ℂ) (prepared : Q → ℂ) (prob : T → ℝ)
    (normInactive : ∑ d, Complex.normSq (inactive d) = 1)
    (prob_in : ∀ s, prob (transcript s) = Complex.normSq (c s))
    (prob_out : ∀ t, t ∉ Set.range transcript → prob t = 0)
    (out : G → X → Q → ℂ)
    (onRange : ∀ s d v q, out (embed (s,d)) v q =
      if v = x (transcript s) then c s * inactive d * prepared q else 0)
    (offRange : ∀ g, g ∉ Set.range embed → ∀ v q, out g v q = 0) :
    ∃ (label : G → T) (amp : G → ℂ),
      (∀ t, (∑ g, if label g = t then Complex.normSq (amp g) else 0) = prob t) ∧
      ∀ g v q, out g v q = if v = x (label g) then amp g * prepared q else 0 := by
  obtain ⟨lab,amp,hLab,hAmp⟩ :=
    retained_spectator_exact_marginal embed (x ∘ transcript) c inactive prepared normInactive out onRange offRange
  refine ⟨transcript ∘ lab,amp,?_,hAmp⟩
  intro t
  by_cases h : t ∈ Set.range transcript
  · obtain ⟨s,rfl⟩ := h
    simpa only [Function.comp_apply,transcript.injective.eq_iff,prob_in] using hLab s
  · rw [prob_out t h]
    apply Finset.sum_eq_zero
    intro g _
    exact if_neg (fun E => h ⟨lab g,E⟩)
