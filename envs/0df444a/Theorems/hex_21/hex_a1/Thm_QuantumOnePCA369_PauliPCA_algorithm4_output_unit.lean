-- Prove2me | Theorems.hex_21.hex_a1.Thm_QuantumOnePCA369_PauliPCA_algorithm4_output_unit
-- name    : QuantumOnePCA369.PauliPCA.algorithm4_output_unit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:16:46.626319+00:00
-- url     : https://prove2.me/theorems/21a1f58e-a003-5be4-ba8b-59432b03c1cc
-- title:
--   Algorithm 4 always outputs a unit vector
-- statement:
--   Let $n\ge 1$, $\Delta,\eta,\varepsilon>0$, $\delta\in\mathbb R$, let $C_M$ be any constant and let the spectral primitive be any exact eigensolver $\mathsf{ch}$ (a `SpectralChooser`, returning an orthonormal eigenbasis for Hermitian inputs). Then for **every** value $r$ of the internal randomness and **every** tuple $y$ of measurement outcomes, the vector $|\hat\psi\rangle$ returned by Algorithm 4 (subspace pruning) is a unit vector:
--
--   $$\big\|\,|\hat\psi(r,y)\rangle\,\big\|_2^2 = 1 .$$
--
--   This is the purity part of Lemma 4.3 ("Algorithm 4 produces a pure state $|\hat\psi\rangle$"). It holds deterministically: every Lepskii estimate $\hat\rho_s$ is Hermitian (it is an average of spectral extensions $V\,\mathrm{diag}(g(\mu))\,V^\dagger$ with real $g$), so the eigensolver returns isometries; the block-diagonal merges $|0\rangle\langle0|\otimes U_{s0}+|1\rangle\langle1|\otimes U_{s1}$ and the truncations $\tilde U_sV_s$ preserve isometries, and the final vector is an isometry applied to a unit eigenvector.
--
--   **Formalization Note** In the degenerate regime $\varepsilon\ge1$ or $\delta\ge1$ the protocol returns the basis vector $|0\cdots0\rangle$, which is also a unit vector; $k=\lceil n\eta/(\Delta\varepsilon)\rceil\ge1$ is what the positivity hypotheses are used for.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Section 4.2, Algorithm 4 (p. 15) and Lemma 4.3 (pp. 15–17); line 15 of Algorithm 4: $|\hat\psi\rangle=\tilde U_\emptyset|v_\emptyset\rangle$ is a pure state

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Definitions.hex_f2.hex_a7.Def_QuantumOnePCA369_PauliPCA_Protocol
import Definitions.hex_9f.hex_73.Def_QuantumOnePCA369_PauliPCA_SubspacePruning

namespace QuantumOnePCA369.PauliPCA

theorem algorithm4_output_unit : ∀ (ch : SpectralChooser) (CM : ℝ) (n : ℕ) (Δ η ε δ : ℝ),
    1 ≤ n → 0 < Δ → 0 < η → 0 < ε →
    ∀ (r : (alg4 ch CM n Δ η ε δ).Rand) (y : (alg4 ch CM n Δ η ε δ).Copy → Bits n),
      normSq2 ((alg4 ch CM n Δ η ε δ).output r y).toVec = 1 := by sorry

end QuantumOnePCA369.PauliPCA
