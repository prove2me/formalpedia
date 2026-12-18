-- Prove2me | Theorems.hex_40.hex_9d.Thm_QaryBPQM_lemma_20
-- name    : QaryBPQM.lemma_20
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:35.51631+00:00
-- url     : https://prove2.me/theorems/409dc1de-37a3-5f9d-b0b3-17e6b689b0f2
-- title:
--   Lemma 20 — two-sided relation between Holevo information and channel fidelity
-- statement:
--   Let $q\ge2$ and let $W$ be a symmetric $q$-ary PSC. With natural logarithms,
--   $$F(W)\ \ge\ \frac{\sqrt{e^{\log q-I(W)}-1}}{q-1},\qquad F(W)\ \le\ \sqrt{\frac{2q}{q-1}\big(\log q-I(W)\big)} .$$
--
--   The quantity $\log q-I(W)$ is the Kullback–Leibler divergence of the normalized eigen list from the uniform distribution, so it is nonnegative; the bounds translate Holevo-information targets into fidelity targets and back.
--
--   Differences from the source:
--   - generalization: q prime ("we restrict our analysis to prime q for simplicity", PDF p. 2) → every integer q ≥ 2; reason: no proof in the paper uses primality (the update rules rely only on the DFT diagonalization, PDF p. 2); every prime satisfies q ≥ 2, so the Lean statement specializes to the source
--   - encoding: log, e^{·} and √· → Real.log, Real.exp and Real.sqrt; reason: natural logarithm as in the source (Lemma 20 uses e^{log q − I(W)}); the radicands are nonnegative, so Real.sqrt agrees with √
--   - encoding: "with circulant Gram matrix G and eigenvalue spectrum λ" → no eigen-list hypothesis; reason: the conclusion does not mention λ and every symmetric PSC has one, so naming it excludes nothing
-- source:
--   A. Mandal, H. D. Pfister, Belief Propagation with Quantum Messages for Symmetric Q-ary Pure-State Channels, arXiv:2601.21330v1, Lemma 20 (Appendix C-B, PDF pp. 10–11)

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures

namespace QaryBPQM

open Finset
open scoped Kronecker Matrix InnerProductSpace

/-- arXiv:2601.21330v1, Lemma 20 (Appendix C-B, PDF pp. 10–11): for a symmetric q-ary PSC `W`
(natural logarithms),
`F(W) ≥ √(e^{log q − I(W)} − 1)/(q − 1)` and `F(W) ≤ √((2q/(q − 1))(log q − I(W)))`. -/
theorem lemma_20 {q : ℕ} [NeZero q] (hq : 2 ≤ q) {ι : Type} [Fintype ι] [DecidableEq ι]
    (ψ : ZMod q → EuclideanSpace ℂ ι) (hψ : IsSymPSC ψ) :
    Real.sqrt (Real.exp (Real.log q - holevo (pureChan ψ)) - 1) / ((q : ℝ) - 1) ≤
        chanFid (pureChan ψ) ∧
    chanFid (pureChan ψ) ≤
        Real.sqrt ((2 * (q : ℝ) / ((q : ℝ) - 1)) * (Real.log q - holevo (pureChan ψ))) := by sorry

end QaryBPQM
