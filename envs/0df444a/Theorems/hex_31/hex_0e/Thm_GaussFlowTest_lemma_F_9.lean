-- Prove2me | Theorems.hex_31.hex_0e.Thm_GaussFlowTest_lemma_F_9
-- name    : GaussFlowTest.lemma_F_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:43:11.88801+00:00
-- url     : https://prove2.me/theorems/310eb339-1056-553f-a5a1-fbb44e7d746d
-- title:
--   Lemma F.9 — $\tilde P\Xi^{\otimes2}=\Xi^{\otimes2}$ iff $\Xi\in Z$, and $1-\|\tilde P\Xi^{\otimes2}\|^2\ge\ell_{1/8}(d_Z(\Xi)^2)$
-- statement:
--   For every $n$ and every unit joint state $\Xi\in F_{n,+}\otimes F_{n,-}$, with $\tilde P=I_+^{\otimes2}\otimes P_{G_0,2}$ and $Z=\{\chi\otimes g:\|\chi\|=1,g\in G_0\}$ (F.51): $\tilde P\Xi^{\otimes2}=\Xi^{\otimes2}$ iff $\Xi\in Z$, and $1-\|\tilde P\Xi^{\otimes2}\|^2\ge\ell_{1/8}(d_Z(\Xi)^2)$ (F.52).
--
--   Differences from the source:
--   - encoding: Fock space $F_n$ and the families $G,G_0,C$ → $\ell^2(\mathrm{Fin}\,n\to\mathbb N)$ and the published `GaussTesting.Gb`, `Gb0`, `Coh` (all phases, no energy bound); reason: same objects
--   - encoding: Haar averages of copy rotations $\Gamma(I_n\otimes O)$ → the projectors onto the vectors unchanged by the rotations, written through Bargmann functions ($F(z)\mapsto F(zO)$); reason: the Haar average of a unitary representation is the projector onto its fixed vectors ((C.10), (F.11)-(F.12)); Bargmann functions determine vectors
-- source:
--   arXiv:2609.40270v1, Lemma F.9, p. 74

import Definitions.hex_1d.hex_1d.Def_GaussFlowTest_Boson

namespace GaussFlowTest

open GaussTesting Asymptotics
/-- **Lemma F.9** (distance bound for the joint output state), arXiv:2609.40270v1, p. 74.
For a unit joint state `Ξ ∈ F_{n,+} ⊗ F_{n,−}`: `P̃ Ξ^{⊗2} = Ξ^{⊗2}` iff `Ξ ∈ Z`, and
`1 − ‖P̃ Ξ^{⊗2}‖² ≥ ℓ_{1/8}(d_Z(Ξ)²)` (F.52). -/
theorem lemma_F_9 (n : ℕ) (Ξ : Ell2 (Fin 2 → Fin n → ℕ)) (hΞ : ‖Ξ‖ = 1) :
    (proj (testJoint n) (tpow 2 Ξ) = tpow 2 Ξ ↔ Ξ ∈ jointZ n) ∧
      ellK (1 / 8) (distTo Ξ (jointZ n) ^ 2) ≤ 1 - ‖proj (testJoint n) (tpow 2 Ξ)‖ ^ 2 := by sorry

end GaussFlowTest
