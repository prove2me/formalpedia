-- Prove2me | Theorems.hex_28.hex_88.Thm_GaussFlowTest_lemma_F_14
-- name    : GaussFlowTest.lemma_F_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:38:50.576921+00:00
-- url     : https://prove2.me/theorems/2888768a-3c03-5bdd-8218-ba5568a283d2
-- title:
--   Lemma F.14 — closest coherent, centered Gaussian and Gaussian targets exist (no photon-number assumption)
-- statement:
--   For every $n$ and every unit $\psi\in F_n$ there are $g\in C$, $g\in G_0$ and $g\in G$ maximizing $|\langle g,\psi\rangle|$ over the respective family.
--
--   Differences from the source:
--   - encoding: Fock space $F_n$ and the families $G,G_0,C$ → $\ell^2(\mathrm{Fin}\,n\to\mathbb N)$ and the published `GaussTesting.Gb`, `Gb0`, `Coh` (all phases, no energy bound); reason: same objects
-- source:
--   arXiv:2609.40270v1, Lemma F.14, p. 79

import Definitions.hex_1d.hex_1d.Def_GaussFlowTest_Boson

namespace GaussFlowTest

open GaussTesting Asymptotics
/-- **Lemma F.14** (existence of closest bosonic targets), arXiv:2609.40270v1, p. 79.
For a fixed number of modes every unit input (no photon-number assumption) has a closest coherent, a
closest centered pure Gaussian and a closest pure Gaussian state. -/
theorem lemma_F_14 (n : ℕ) (ψ : Ell2 (Fin n → ℕ)) (hψ : ‖ψ‖ = 1) :
    (∃ g ∈ Coh n, ∀ g' ∈ Coh n, ‖inner ℂ g' ψ‖ ≤ ‖inner ℂ g ψ‖) ∧
    (∃ g ∈ Gb0 n, ∀ g' ∈ Gb0 n, ‖inner ℂ g' ψ‖ ≤ ‖inner ℂ g ψ‖) ∧
    (∃ g ∈ Gb n, ∀ g' ∈ Gb n, ‖inner ℂ g' ψ‖ ≤ ‖inner ℂ g ψ‖) := by sorry

end GaussFlowTest
