-- Prove2me | Theorems.hex_3e.hex_0f.Thm_AutobidInapprox_seq_scale
-- name    : AutobidInapprox.seq_scale
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:22:29.433138+00:00
-- url     : https://prove2.me/theorems/3e0f89cd-4146-59d8-af2c-ffb4622c41a5
-- title:
--   Rescaling values by $\eta$ rescales the RoS slack $\beta$ of second-price sequences
-- statement:
--   Footnote 12 (p. 32) of the paper says, about [Lemma 4.3](p2m:theorem/ef8b9815-6f21-53e7-a8bb-650677045c3c): "Eventually we will rescale the entries of the label assignment gadget by $\eta$, so $\beta$ needs to be rescaled as well." This lemma makes that rescaling precise. It is the analogue for second-price sequences of [Claim 2.3](p2m:theorem/5c8cb0a6-83c3-51cc-9c91-d6575fe446fe) (scale invariance of autobidding equilibria).
--
--   Let $I$ be an autobidding instance and let $I'$ be obtained from $I$ by multiplying every value by $\eta>0$, that is $v'_{ij}=\eta v_{ij}$. Let $(\boldsymbol m^{(t)},\boldsymbol x^{(t)})_{t\in[T]}$ be a sequence of multipliers and allocations, and let $\beta\in\mathbb R$. Then:
--
--   1. the sequence is a second-price sequence satisfying the $\eta\beta$-approximate time-average RoS constraints (Definition 4.1) for $I'$ if and only if it is one satisfying the $\beta$-approximate constraints for $I$;
--   2. its average welfare and average revenue are multiplied by $\eta$:
--   $$\frac1T\sum_{t=1}^T\mathrm{LWel}_{I'}(\boldsymbol x^{(t)})=\eta\cdot\frac1T\sum_{t=1}^T\mathrm{LWel}_{I}(\boldsymbol x^{(t)}),\qquad\frac1T\sum_{t=1}^T\mathrm{Revenue}_{I'}(\boldsymbol m^{(t)})=\eta\cdot\frac1T\sum_{t=1}^T\mathrm{Revenue}_{I}(\boldsymbol m^{(t)}).$$
--
--   Rescaling multiplies every bid and every second price by $\eta$, which leaves the winners unchanged. This is why the proof of Theorem 4.5 can scale the label assignment gadgets by $\eta$ and take $\beta=\eta M$ in place of the $\beta\le M$ of Lemma 4.3.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, footnote 12 (p. 32) to Lemma 4.3, and the parameter choice beta = eta*M in the proof of Theorem 4.5 (p. 33); cf. Claim 2.3 (p. 8)

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
noncomputable section
open Classical

namespace AutobidInapprox
/-- **Rescaling second-price sequences** (arXiv:2602.09110v1, footnote 12, p. 32: "Eventually we will
rescale the entries of the label assignment gadget by `η`, so `β` needs to be rescaled as well";
cf. Claim 2.3). If every value is multiplied by `η > 0`, a sequence `(m^{(t)}, x^{(t)})` is a
second-price sequence with the `ηβ`-approximate time-average RoS constraints for the rescaled
instance iff it is one with the `β`-approximate constraints for the original instance; its average
welfare and average revenue are multiplied by `η`. -/
theorem seq_scale {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (η : ℝ) (hη : 0 < η)
    (T : ℕ) (β : ℝ) (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) :
    ((I.scale η).IsSecondPriceSeq T (η * β) m x ↔ I.IsSecondPriceSeq T β m x) ∧
      (I.scale η).seqWelfare T x = η * I.seqWelfare T x ∧
      (I.scale η).seqRevenue T m x = η * I.seqRevenue T m x := by
  sorry
end AutobidInapprox
