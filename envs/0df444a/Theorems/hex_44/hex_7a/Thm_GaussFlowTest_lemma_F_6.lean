-- Prove2me | Theorems.hex_44.hex_7a.Thm_GaussFlowTest_lemma_F_6
-- name    : GaussFlowTest.lemma_F_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:36:18.051911+00:00
-- url     : https://prove2.me/theorems/447aeda8-4d4a-5d5d-a083-04f2f80264e0
-- title:
--   Lemma F.6 — $(P_{1,2}+P_{1,3}+P_{2,3})/3\le\Pi+\beta(I-\Pi)$, $\beta=7/12$ for $P_{G_0,2}$ and $1/2$ for $P_{C,2}$
-- statement:
--   For either $P=P_{G_0,2}$ or $P=P_{C,2}$, place $P$ on each pair of three copies and let $\Pi$ project onto the intersection of the three accepted subspaces. Then $(P_{1,2}+P_{1,3}+P_{2,3})/3\le\Pi+\beta(I-\Pi)$ (F.29) in the Loewner order, with $\beta=7/12$ for $P_{G_0,2}$ and $\beta=1/2$ for $P_{C,2}$.
--
--   Differences from the source:
--   - encoding: Fock space $F_n$ and the families $G,G_0,C$ → $\ell^2(\mathrm{Fin}\,n\to\mathbb N)$ and the published `GaussTesting.Gb`, `Gb0`, `Coh` (all phases, no energy bound); reason: same objects
--   - encoding: Haar averages of copy rotations $\Gamma(I_n\otimes O)$ → the projectors onto the vectors unchanged by the rotations, written through Bargmann functions ($F(z)\mapsto F(zO)$); reason: the Haar average of a unitary representation is the projector onto its fixed vectors ((C.10), (F.11)-(F.12)); Bargmann functions determine vectors
--   - encoding: the Loewner order $A\le B$ → $B-A$ is a positive operator (`IsPositive`); reason: definition
-- source:
--   arXiv:2609.40270v1, Lemma F.6, p. 70

import Definitions.hex_1d.hex_1d.Def_GaussFlowTest_Boson
import Definitions.hex_38.hex_b6.Def_GaussFlowTest_MatOps

namespace GaussFlowTest

open GaussTesting Asymptotics
/-- **Lemma F.6** (overlap bounds for centered and coherent tests), arXiv:2609.40270v1, p. 70.
Place `P = P_{G0,2}` (resp. `P_{C,2}`) on each pair of three copies and let `Π` project onto the
intersection of the three accepted subspaces. Then `(P_{1,2} + P_{1,3} + P_{2,3})/3 ≤ Π + β(I − Π)`
(F.29) in the Loewner order, `β = 7/12` (resp. `1/2`). Copies are 0-based. -/
theorem lemma_F_6 (n : ℕ) (K : ClosedSubmodule ℂ (Ell2 (Fin 2 → Fin n → ℕ))) (β : ℝ)
    (hKβ : (K = testG0q n 2 ∧ β = 7 / 12) ∨ (K = testCq n 2 ∧ β = 1 / 2)) :
    ((proj (placeK (pairEmb (0 : Fin 3) 1 (by decide)) K ⊓ placeK (pairEmb (0 : Fin 3) 2 (by decide)) K ⊓
          placeK (pairEmb (1 : Fin 3) 2 (by decide)) K) +
        (β : ℂ) • (1 - proj (placeK (pairEmb (0 : Fin 3) 1 (by decide)) K ⊓
          placeK (pairEmb (0 : Fin 3) 2 (by decide)) K ⊓ placeK (pairEmb (1 : Fin 3) 2 (by decide)) K))) -
      (1 / 3 : ℂ) • (proj (placeK (pairEmb (0 : Fin 3) 1 (by decide)) K) +
        proj (placeK (pairEmb (0 : Fin 3) 2 (by decide)) K) +
        proj (placeK (pairEmb (1 : Fin 3) 2 (by decide)) K))).IsPositive := by sorry

end GaussFlowTest
