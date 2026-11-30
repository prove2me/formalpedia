-- Prove2me | Theorems.hex_24.hex_6b.Thm_DirectedGlobalMincut_Sampling_amplified_simultaneous_minimal_cuts
-- name    : DirectedGlobalMincut.Sampling.amplified_simultaneous_minimal_cuts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:25:36.283533+00:00
-- url     : https://prove2.me/theorems/246b3e7d-b3e3-5ae7-920e-d2d35f14fa8e
-- title:
--   $R$ independent samples: all fail on some minimal rooted min cut w.p. $\le 2^{-R}$
-- statement:
--   Independent repetition: among $R$ samples, some arborescence 1-respects all minimal rooted minimum cuts except with probability $2^{-R}$.
--
--   Let $G=(V,E)$ be a digraph on $n$ vertices with root $r$ and nonnegative weights $w$. Let $\kappa$ be a marginal contraction kernel for $q$, with $q(\delta^-(S))\le1$ for every rooted minimum cut $S$. Let $\mu_t$ be the law of the arborescence after $t$ rounds from $T_0$, where $2n^2\le2^t$. Draw $T^{(1)},\dots,T^{(R)}$ independently from $\mu_t$. Then
--   $$\Pr\Bigl[\forall i\le R:\ T^{(i)}\ \text{fails to 1-respect some minimal rooted minimum cut}\Bigr]\le2^{-R}.$$
--
--   By `one_respect_all_minimal_cuts_sharp`, a single sample fails with probability at most $\frac{(n-1)(n-2)}{2}2^{-t}\le\frac14$. It therefore succeeds with probability greater than $\frac12$, and `repetition_amplification` gives the bound. With $R=\lceil\log_2(1/\delta)\rceil$ samples, the algorithm of Theorem 1.1 finds an arborescence 1-respecting every minimal rooted minimum cut with probability at least $1-\delta$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, proof of Theorem 1.1 (p. 3: constant success probability per sample, amplified by independent repetition) for the event that one sample 1-respects all inclusion-minimal rooted minimum cuts; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem amplified_simultaneous_minimal_cuts {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℝ)
    (hw : ∀ e, 0 ≤ w e) (q : Fin m → ℝ) (κ : Finset (Fin m) → PMF (Finset (Fin m)))
    (hκT : ∀ T, IsTree G r T → ∀ T' ∈ (κ T).support, IsTree G r T')
    (hκE : ∀ T, IsTree G r T → ∀ e,
      ∑ T', ((κ T) T').toReal * incidence T' e ≤ (incidence T e + q e) / 2)
    (hq : ∀ S, IsRootedMinimum G w r S → ∑ e ∈ G.enteringArcs S, q e ≤ 1)
    (T₀ : Finset (Fin m)) (hT₀ : IsTree G r T₀) (t : ℕ) (ht : 2 * n ^ 2 ≤ 2 ^ t) (R : ℕ) :
    ∑ x : Fin R → Finset (Fin m),
      (∏ i, (((fun μ => μ.bind κ)^[t] (PMF.pure T₀)) (x i)).toReal) *
        (if ∀ i, ∃ S, IsRootedMinimum G w r S ∧
            (∀ S', IsRootedMinimum G w r S' → S' ⊆ S → S' = S) ∧ ¬ OneRespects G (x i) S
          then 1 else 0) ≤ (1 / 2) ^ R := by sorry

end DirectedGlobalMincut.Sampling
