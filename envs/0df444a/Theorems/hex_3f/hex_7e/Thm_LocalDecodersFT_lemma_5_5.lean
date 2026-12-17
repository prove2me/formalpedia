-- Prove2me | Theorems.hex_3f.hex_7e.Thm_LocalDecodersFT_lemma_5_5
-- name    : LocalDecodersFT.lemma_5_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:42:08.479178+00:00
-- url     : https://prove2.me/theorems/3f7e6c6c-fe0e-5324-9cfe-bd908d03e131
-- title:
--   Lemma 5.5 — message growth in quadrants (toric code)
-- statement:
--   For times $t\le t'$ let $N(t,t')=|\{\tau\in[t,t'-1]:c(\tau)\in\{0,1\}\}|$ for the clock $c(\tau)=\tau\bmod3$. Then:
--   1. $N(t,t')\ge\dfrac{2(t'-t)}3-1$;
--   2. for every run of the toric-code decoder with $q=3$, every site $x$, times $t\le t'$ and channel $(i,j)\in\mathcal M_2$: if $m_{ij}(x,\tau)=1$ for all $\tau\in[t,t']$, then for every $\tau\in[t,t']$ and all $a,b\in\mathbb Z_{\ge0}$ with $a+b\le N(t,\tau)$,
--   $$m_{ij}\big(x+(-1)^ia\,\hat x+(-1)^jb\,\hat y,\ \tau\big)=1.$$
--
--   Differences from the source:
--   - generalization: clause 2 for runs of the decoder → clause 2 for runs started from an arbitrary configuration at any start time t₀ ≤ t; reason: covers every run, in particular those from the default configuration
-- source:
--   Selub, Bhardwaj, Lake, Local decoders for fault-tolerant quantum computation and translation-invariant stabilizer codes, arXiv:2609.11457v2, Lemma 5.5, p. 41

import Mathlib
import Definitions.hex_a6.hex_63.Def_LocalDecodersFT_ToricCA

namespace LocalDecodersFT

/-- Lemma 5.5 (message growth; arXiv:2609.11457v2, p. 41). Let
`N(t, t') = |{τ ∈ [t, t'−1] : c(τ) ∈ {0, 1}}|` for the clock `c(τ) = τ mod 3`. Then
(a) `N(t, t') ≥ 2(t' − t)/3 − 1`; and (b) for every run of the toric-code decoder with `q = 3`
(from an arbitrary configuration at any start time `t₀ ≤ t`), every site `x`, times `t ≤ t'` and
channel `(i, j) ∈ ℳ₂`: if `m_{ij}(x, τ) = 1` for all `τ ∈ [t, t']`, then for every `τ ∈ [t, t']`
and every `(a, b) ∈ ℤ²_{≥0}` with `a + b ≤ N(t, τ)`,
`m_{ij}(x + (−1)^i a x̂ + (−1)^j b ŷ, τ) = 1`. -/
theorem lemma_5_5 :
    (∀ t t' : ℕ, t ≤ t' → 2 * ((t' : ℝ) - t) / 3 - 1 ≤ (toricGrowthOpp t t' : ℝ)) ∧
    ∀ (st : ToricState) (t0 : ℕ) (x : Z2) (t t' : ℕ) (ch : Chan), t0 ≤ t → t ≤ t' →
      (∀ τ, t ≤ τ → τ ≤ t' → (toricRunFrom 3 st t0 τ).m ch x = true) →
      ∀ τ, t ≤ τ → τ ≤ t' → ∀ a b : ℕ, a + b ≤ toricGrowthOpp t τ →
        (toricRunFrom 3 st t0 τ).m ch
          (x + ((-1 : ℤ) ^ ch.i * (a : ℤ), (-1 : ℤ) ^ ch.j * (b : ℤ))) = true := by sorry

end LocalDecodersFT
