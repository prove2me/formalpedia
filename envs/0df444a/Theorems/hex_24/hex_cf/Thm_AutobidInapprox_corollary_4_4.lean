-- Prove2me | Theorems.hex_24.hex_cf.Thm_AutobidInapprox_corollary_4_4
-- name    : AutobidInapprox.corollary_4_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:53:16.518697+00:00
-- url     : https://prove2.me/theorems/24cfb1df-2df4-58f0-8fc5-ab97dfea6400
-- title:
--   Corollary 4.4 — simultaneously sound rounds
-- statement:
--   For $d$ label assignment gadgets side by side (labels $L$, scale $\eta>0$, $M\ge1$, $K>0$, autobidders of one gadget valuing the other gadgets' items at $0$), let $(m^{(t)},x^{(t)})_{t\le T}$ be a second-price sequence satisfying the $\beta$-approximate time-average RoS constraints with $\beta\le\eta M$, and $\lambda>1$. Let $T_{\mathrm{sound}}$ be the set of rounds $t\in[T]$ in which the second highest multiplier of every gadget $i\in[d]$ is at most $\lambda M|L|/K+1$. Then $|T_{\mathrm{sound}}|\ge T(1-2d/\lambda)$.
--
--   Differences from the source:
--   - reading: "in the setting of Lemma 4.3" with gadgets i ∈ [d] → an instance made of d label assignment gadgets side by side (labelGadgets); reason: the d variables of the CSP each have their own gadget (p. 19)
--   - generalization: scale η = 1 with β ≤ M → any scale η > 0 with β ≤ ηM; reason: as in Lemma 4.3
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Corollary 4.4, p. 20 (PDF 22)

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Corollary 4.4** (arXiv:2602.09110v1, p. 20). In the setting of Lemma 4.3 with `d` label
assignment gadgets side by side, let `T_sound` be the set of rounds `t ∈ [T]` in which the second
highest multiplier of every gadget `i ∈ [d]` is at most `λM|L|/K + 1`. Then
`|T_sound| ≥ T(1 − 2d/λ)`. -/
theorem corollary_4_4 {L : Type} [Fintype L] (d : ℕ) (η M K : ℝ) (hη : 0 < η) (hM : 1 ≤ M)
    (hK : 0 < K) (T : ℕ) (β : ℝ) (m : ℕ → Fin d × L → ℝ) (x : ℕ → Fin d × L → Fin d × Option L → ℝ)
    (hseq : (labelGadgets d L η M K).IsSecondPriceSeq T β m x) (lam : ℝ) (hlam : 1 < lam)
    (hβ : β ≤ η * M) :
    (T : ℝ) * (1 - 2 * d / lam) ≤
      (((Finset.Icc 1 T).filter (fun t => ∀ i : Fin d,
        secondHighest (fun σ => m t (i, σ)) ≤ lam * M * Fintype.card L / K + 1)).card : ℝ) := by sorry

end AutobidInapprox
