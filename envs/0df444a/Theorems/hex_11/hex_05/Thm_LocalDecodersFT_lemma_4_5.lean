-- Prove2me | Theorems.hex_11.hex_05.Thm_LocalDecodersFT_lemma_4_5
-- name    : LocalDecodersFT.lemma_4_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:47.64122+00:00
-- url     : https://prove2.me/theorems/11059357-e97b-5546-a274-c4a0d7e517c4
-- title:
--   Lemma 4.5 — message growth (repetition code)
-- statement:
--   For times $t\le t'$ let $N(t,t')=|\{\tau\in[t,t'-1]:c(\tau)=0\}|$ count the growth opportunities of the global clock $c(\tau)=\tau\bmod q$. Then:
--   1. $N(t,t')\ge\dfrac{t'-t}q-1$;
--   2. for every run of the repetition-code decoder, every site $x$ and all times $t\le t'$: if $m(x,\tau)=1$ for all $\tau\in[t,t']$, then $m(x+i,\tau)=1$ for every $\tau\in[t,t']$ and every integer $i\in[0,N(t,\tau)]$.
--
--   A persistent message spreads to the right at average speed $1/q$.
--
--   Differences from the source:
--   - generalization: clause 2 for runs of the decoder → clause 2 for runs started from an arbitrary configuration at any start time t₀ ≤ t; reason: covers every run, in particular those from the default configuration
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Lemma 4.5, p. 30

import Mathlib
import Definitions.hex_1e.hex_b7.Def_LocalDecodersFT_RepetitionCA

namespace LocalDecodersFT

/-- Lemma 4.5 (message growth; arXiv:2609.11457v2, p. 30). Let `N(t, t') = |{τ ∈ [t, t'−1] :
c(τ) = 0}|` for the global clock `c(τ) = τ mod q`. Then (a) `N(t, t') ≥ (t' − t)/q − 1`; and
(b) for every run of the repetition-code decoder (from an arbitrary configuration at any start
time `t₀ ≤ t`), every site `x` and times `t ≤ t'`: if `m(x, τ) = 1` for all `τ ∈ [t, t']`,
then `m(x + i, τ) = 1` for every `τ ∈ [t, t']` and every integer `i ∈ [0, N(t, τ)]`. -/
theorem lemma_4_5 (q : ℕ) (hq : 2 ≤ q) :
    (∀ t t' : ℕ, t ≤ t' → ((t' : ℝ) - t) / q - 1 ≤ (repGrowthOpp q t t' : ℝ)) ∧
    ∀ (st : RepState) (t0 : ℕ) (x : ℤ) (t t' : ℕ), t0 ≤ t → t ≤ t' →
      (∀ τ, t ≤ τ → τ ≤ t' → (repRunFrom q st t0 τ).m x = true) →
      ∀ τ, t ≤ τ → τ ≤ t' → ∀ i : ℕ, i ≤ repGrowthOpp q t τ →
        (repRunFrom q st t0 τ).m (x + i) = true := by sorry

end LocalDecodersFT
