-- Prove2me | Theorems.hex_03.hex_5f.Thm_PersuasionStopping_proposition_2
-- name    : PersuasionStopping.proposition_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:32.964353+00:00
-- url     : https://prove2.me/theorems/035fb7d6-bbbd-546c-8cf1-1bf4ab55f71f
-- title:
--   Proposition 2 — sufficient conditions for each generalized Suspense-ℓ strategy and for the static Suspense^0-ℓ^0 split
-- statement:
--   In the binary environment, let $t_1,t_2\in[0,\mu^{*-1}_{t_1}(1)]$ with $t_1<t_2$ (and $t_1<\mu_0$), on $[0,\bar T]$ with $\bar T>t_2$, and let (b)-(d) of Theorem 2 hold. Then:
--   1. if $t_2<\mu^{*-1}_{t_1}(1)$ and $\Delta v+\Delta h(t_2)=h'_r(t_2)$, $f^\ell_{t_1,t_2}$ solves (R);
--   2. if $t_2=\mu^{*-1}_{t_1}(1)$ and $h'_r(t_2)-2\Psi(t_1,t_2)\le\Delta v+\Delta h(t_2)\le h'_r(t_2)$, $f^\ell_{t_1,t_2}$ solves (R);
--   3. if $t_2<\mu^{*-1}_{t_1}(1)$ and $\Delta v+\Delta h(t_2)=h'_r(t_2)-2\Psi(t_1,t_2)$, the Suspense$^{t_1}$-Inconclusive-$\ell^{t_2}$ distribution $f^{I\ell}_{t_1,t_2}$ solves (R).
--   Moreover, on any $[0,\bar T]$, $\bar T>0$: if $h_\ell,h_r$ are concave and $|\Delta v|\ge\max\{h'_r(0),h'_\ell(0)\}$, then $f^\ell_{0,0}=(1-2\mu_0)\delta_{(0,0)}+2\mu_0\delta_{(1/2,0)}$ (Suspense$^0$-$\ell^0$) solves (R).
--
--   Differences from the source:
--   - reading: "the strategy is optimal" → its belief-time distribution solves (R) for the binary model; reason: the paper works with (R) "for the remainder of the paper" (p. 7); by Lemma 3 this is optimality in (P)
--   - reading: Section 3 fixes no time space → any [0, Tbar] with Tbar > t2; reason: the strategy's support lies in [0, t2]; the necessity proof perturbs t2 both ways
--   - reading: h_ℓ, h_r "differentiable" → twice differentiable on [0, ∞), with h′, h″ given as functions (one-sided derivatives at 0); reason: conditions (c) and (d) use h″
--   - encoding: the normalization v_r ≥ v_ℓ (p. 9) → a hypothesis vl ≤ vr; reason: standing normalization of §3.1
--   - reading: V at μ = 1/2 → the larger of the two action payoffs; reason: the definition of V selects the principal's preferred action among the agent's maximizers (p. 6)
--   - reading: Suspense^{t1}-Inconclusive-ℓ^{t2} → f^{Iℓ}_{t1,t2}: mass 1 − p₊ at (μ^L_{t1}, t1), density p₊e^{t1−t} on belief 0 over (t1, t2), mass p₊e^{t1−t2} at (1, t2), p₊ = t1/(2e^{−t2+t1} − 1), μ^L_{t1} = ½(2μ0 − t1 − p₊)/(1 − p₊); reason: §C.5 and footnote 11 (p. 40); the masses follow from Bayes plausibility, which reproduces footnote 11's μ^L_{t1}
--   - reading: Suspense^0-ℓ^0 → f^ℓ_{0,0}, the static split into beliefs 0 and 1/2 at t = 0; reason: §C.5: "beliefs {0, 0.5} are induced at t = 0 if ∆v > 0"; the case ∆v < 0 lies outside the normalization v_r ≥ v_ℓ
--   - encoding: t1, t2 ∈ [0, μ*⁻¹_{t1}(1)], t1 < t2 → the same, and t1 < μ0; reason: footnotes 5 and 11; keeps Real.log away from nonpositive arguments
-- source:
--   A. Koh, S. Sanguanmoo, W. Zhong, Persuasion and Optimal Stopping, arXiv:2406.12278v4, Proposition 2, p. 41

import Mathlib
import Definitions.hex_5c.hex_d2.Def_PersuasionStopping_Binary

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace PersuasionStopping

/-- **Proposition 2** (arXiv:2406.12278v4, Proposition 2, p. 41). In the binary environment on
`[0, Tbar]`, `Tbar > t2`, suppose `t1, t2 ∈ [0, μ*_{t1}⁻¹(1)]` with `t1 < t2` (and `t1 < μ0`), and let
conditions (b)–(d) from Theorem 2 hold. Then:
1. if `t2 < μ*_{t1}⁻¹(1)` and `Δv + Δh(t2) = h'_r(t2)`, `Suspense^{t1}-ℓ^{t2}` is optimal;
2. if `t2 = μ*_{t1}⁻¹(1)` and `Δv + Δh(t2) ∈ [h'_r(t2) − 2Ψ(t1, t2), h'_r(t2)]`,
   `Suspense^{t1}-ℓ^{t2}` is optimal;
3. if `t2 < μ*_{t1}⁻¹(1)` and `Δv + Δh(t2) = h'_r(t2) − 2Ψ(t1, t2)`,
   `Suspense^{t1}-Inconclusive-ℓ^{t2}` is optimal.
Moreover, if `h_ℓ` and `h_r` are concave and `|Δv| ≥ max{h'_r(0), h'_ℓ(0)}`, the `Suspense^0-ℓ^0`
strategy (the static split of the prior into beliefs `0` and `1/2` at `t = 0`) is optimal. -/
theorem proposition_2 (μ0 vl vr : ℝ) (hl hr hl1 hr1 hl2 hr2 : ℝ → ℝ)
    (hE : Binary.Env μ0 hl hr hl1 hr1 hl2 hr2) (hv : vl ≤ vr) :
    (∀ Tbar t1 t2 : ℝ, 0 ≤ t1 → t1 < t2 → t1 < μ0 → t2 ≤ Binary.muStarInv μ0 t1 → t2 < Tbar →
      (hl1 t1 ≤ Binary.psiL hl1 hr1 t1 t2 ∧ (0 < t1 → Binary.psiL hl1 hr1 t1 t2 = hl1 t1)) → (hl2 t1 * t1 ≤ 0 ∧ hr2 t2 ≤ hr1 t2 - hl1 t2) → ((∀ t, 0 ≤ t → t < t1 → hl2 t ≤ 0 ∧ hr2 t ≤ 0) ∧
      ∀ t, t1 ≤ t → t ≤ Tbar →
        max (hr2 t) 0 ≤ derivWithin (fun s => Binary.psiL hl1 hr1 s t2) (Ici t) t - hl1 t) →
      (t2 < Binary.muStarInv μ0 t1 → vr - vl + (hr t2 - hl t2) = hr1 t2 →
        (Binary.model Tbar μ0 vl vr hl hr).SolvesR (Binary.fL μ0 t1 t2)) ∧
      (t2 = Binary.muStarInv μ0 t1 →
        hr1 t2 - 2 * Binary.psiL hl1 hr1 t1 t2 ≤ vr - vl + (hr t2 - hl t2) →
        vr - vl + (hr t2 - hl t2) ≤ hr1 t2 →
        (Binary.model Tbar μ0 vl vr hl hr).SolvesR (Binary.fL μ0 t1 t2)) ∧
      (t2 < Binary.muStarInv μ0 t1 →
        vr - vl + (hr t2 - hl t2) = hr1 t2 - 2 * Binary.psiL hl1 hr1 t1 t2 →
        (Binary.model Tbar μ0 vl vr hl hr).SolvesR (Binary.fIL μ0 t1 t2))) ∧
    (∀ Tbar : ℝ, 0 < Tbar → ConcaveOn ℝ (Ici 0) hl → ConcaveOn ℝ (Ici 0) hr →
      max (hr1 0) (hl1 0) ≤ |vr - vl| →
      (Binary.model Tbar μ0 vl vr hl hr).SolvesR (Binary.fL μ0 0 0)) := by sorry

end PersuasionStopping
