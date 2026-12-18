-- Prove2me | Theorems.hex_2e.hex_ef.Thm_GaussFlowTest_lemma_F_5
-- name    : GaussFlowTest.lemma_F_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:36:17.054545+00:00
-- url     : https://prove2.me/theorems/2eef67b8-2b96-5424-9a28-3e1406a0bbe3
-- title:
--   Lemma F.5 — $R_{C,2}(\psi)=0$ iff $\psi\in C$
-- statement:
--   For every $n$ and every unit $\psi\in F_n$, $R_{C,2}(\psi)=0$ iff $\psi\in C$, where $P_{C,2}$ accepts when the difference port of the balanced beam splitter is in vacuum (F.24).
--
--   Differences from the source:
--   - encoding: Fock space $F_n$ and the families $G,G_0,C$ → $\ell^2(\mathrm{Fin}\,n\to\mathbb N)$ and the published `GaussTesting.Gb`, `Gb0`, `Coh` (all phases, no energy bound); reason: same objects
--   - encoding: difference port in vacuum, $P_{C,2}=B^\dagger(I\otimes|\Omega\rangle\langle\Omega|)B$ → vectors annihilated by every $a_{\mu,1}-a_{\mu,2}$ (`testCq n 2`); reason: the difference-port annihilators are $(a_{\mu,1}-a_{\mu,2})/\sqrt2$
-- source:
--   arXiv:2609.40270v1, Lemma F.5, p. 69

import Definitions.hex_1d.hex_1d.Def_GaussFlowTest_Boson

namespace GaussFlowTest

open GaussTesting Asymptotics
/-- **Lemma F.5** (exact coherent-state criterion), arXiv:2609.40270v1, p. 69.
For a unit `ψ ∈ F_n`, `R_{C,2}(ψ) = 0` iff `ψ ∈ C`. -/
theorem lemma_F_5 (n : ℕ) (ψ : Ell2 (Fin n → ℕ)) (hψ : ‖ψ‖ = 1) :
    rejProb (testCq n 2) ψ = 0 ↔ ψ ∈ Coh n := by sorry

end GaussFlowTest
