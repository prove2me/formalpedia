-- Prove2me | Theorems.hex_02.hex_a2.Thm_UnivCQCoding_lemma_S_8
-- name    : UnivCQCoding.lemma_S_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:17:16.368709+00:00
-- url     : https://prove2.me/theorems/02a2025b-95c9-57ec-8460-00bea63cca30
-- title:
--   Lemma S.8 — perturbing σ* to full rank keeps the saddle value: $\lim_{\delta\downarrow0}\sup_{s\ge0}F_R(s,\sigma_\delta)=F_R(s^*,\sigma^*)$
-- statement:
--   **Lemma S.8.** Let $R>0$ be the target rate in the high-rate regime $R_{\rm crit}(P)<R<I(P;W)$, and let $(s^*,\sigma^*)$ be the saddle point of Proposition S.7: $\sigma^*$ any minimizer of $\sigma\mapsto\sup_{0\le s\le1}F_R(s,\sigma)$ over $\mathrm D(\mathbb C^d)$ and $s^*$ any maximizer of $s\mapsto\inf_\sigma F_R(s,\sigma)$ over $[0,1]$. Set $\sigma_\delta:=(1-\delta)\sigma^*+\delta I/d$ for $\delta>0$. Then
--
--   $$\lim_{\delta\downarrow0}\sup_{s\ge0}F_R(s,\sigma_\delta)=F_R(s^*,\sigma^*).$$
--
--   Differences from the source:
--   - reading: Lemma S.8 assumes only "$R>0$"; $\sigma^*$, $s^*$ are not defined in its statement → hypotheses $R_{\rm crit}(P)<R<I(P;W)$, $\sigma^*$ a minimizer and $s^*$ a maximizer of Proposition S.7; reason: the saddle point is chosen on p. 15 for "the target rate $R$ so that it satisfies $R_{\rm crit}(P)<R<I(P;W)$ … Choose a saddle point $(s^*,\sigma^*)$ with $0<s^*<1$", and the proof (B36)-(B38) uses $s^*\in(0,1)$; the regimes $R\le R_{\rm crit}(P)$ and $R\ge I(P;W)$ are not claimed (there $s^*$ can be an endpoint)
--   - encoding: $\lim_{\delta\downarrow0}$ → limit along $\delta\to0^+$ (`nhdsWithin 0 (Ioi 0)`); reason: same notion
--   - encoding: error exponents $-\frac1n\log P_e$ with $-\log0=+\infty$ → values in `EReal`, `liminf`/`limsup` along `atTop`; reason: Lean convention for extended reals; same instances
-- source:
--   Watanabe, Hayashi, Matsuura, Cheng, Universality Sacrifices Reliability in Classical-Quantum Channel Coding, arXiv:2610.01941v1, Lemma S.8, p. 16

import Mathlib
import Definitions.hex_fc.hex_6a.Def_UnivCQCoding_Basic
import Definitions.hex_55.hex_d1.Def_UnivCQCoding_Divergences

open Matrix
open scoped ComplexOrder

namespace UnivCQCoding

/-- **Lemma S.8** (arXiv:2610.01941v1, Lemma S.8, p. 16). Let `R > 0` be the target rate, in the
high-rate regime `R_crit(P) < R < I(P;W)` in which the saddle point `(s*, σ*)` of Proposition S.7
is chosen (p. 15). Set `σ_δ := (1 − δ)σ* + δ I/d` for `δ > 0`. Then
`lim_{δ↓0} sup_{s≥0} F_R(s, σ_δ) = F_R(s*, σ*)` (B37).

`σ*` is any minimizer of `σ ↦ sup_{0≤s≤1} F_R(s,σ)` over `D(ℂ^d)` and `s*` any maximizer of
`s ↦ inf_{σ∈D} F_R(s,σ)` over `[0,1]` (Proposition S.7); the supremum in (B37) is over all
`s ≥ 0`. `F_R` is (B28), `R_crit(P)` is (B32), `I(P;W)` the mutual information; `EReal` values. -/
theorem lemma_S_8 {X : Type*} [Fintype X] (d : ℕ)
    (W : X → Matrix (Fin d) (Fin d) ℂ) (hW : ∀ x, IsDensity (W x))
    (P : X → ℝ) (hP : IsProb P) (R : ℝ) (hR : 0 < R)
    (hRcrit : critRate P W < (R : EReal)) (hRI : R < mutualInfo P W)
    (σs : Matrix (Fin d) (Fin d) ℂ) (hσs : IsDensity σs)
    (hσmin : (⨆ s : Set.Icc (0 : ℝ) 1, objF P W R s σs) =
      ⨅ σ : {σ : Matrix (Fin d) (Fin d) ℂ // IsDensity σ},
        ⨆ s : Set.Icc (0 : ℝ) 1, objF P W R s σ.1)
    (ss : ℝ) (hss : ss ∈ Set.Icc (0 : ℝ) 1)
    (hsmax : (⨅ σ : {σ : Matrix (Fin d) (Fin d) ℂ // IsDensity σ}, objF P W R ss σ.1) =
      ⨆ s : Set.Icc (0 : ℝ) 1, ⨅ σ : {σ : Matrix (Fin d) (Fin d) ℂ // IsDensity σ},
        objF P W R s σ.1) :
    Filter.Tendsto
      (fun δ : ℝ => ⨆ s : Set.Ici (0 : ℝ),
        objF P W R s (((1 - δ : ℝ) : ℂ) • σs + ((δ / d : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (objF P W R ss σs)) := by sorry

end UnivCQCoding
