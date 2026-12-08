-- Prove2me | Theorems.hex_42.hex_20.Thm_GaussFlowTest_lemma_F_10
-- name    : GaussFlowTest.lemma_F_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:43:41.869771+00:00
-- url     : https://prove2.me/theorems/422032ba-f6ab-552d-bd1c-766d4f37cb87
-- title:
--   Lemma F.10 — $d_Z(\Xi_\psi)^2=\inf_UR_{C,2}(U\psi)$ and $d_G(\psi)^2=\inf_Ud_C(U\psi)^2$ over homogeneous Gaussian unitaries
-- statement:
--   For every $n$ and unit $\psi\in F_n$, with $\Xi_\psi=B\psi^{\otimes2}$ (F.48) and $U$ ranging over the Gaussian unitaries without displacement: $d_Z(\Xi_\psi)^2=\inf_UR_{C,2}(U\psi)$ (F.58) and $d_G(\psi)^2=\inf_Ud_C(U\psi)^2$ (F.59).
--
--   Differences from the source:
--   - encoding: Fock space $F_n$ and the families $G,G_0,C$ → $\ell^2(\mathrm{Fin}\,n\to\mathbb N)$ and the published `GaussTesting.Gb`, `Gb0`, `Coh` (all phases, no energy bound); reason: same objects
--   - encoding: $\Xi_\psi=B\psi^{\otimes2}$ → every $\Xi$ with Bargmann function $\psi((z+w)/\sqrt2)\psi((z-w)/\sqrt2)$ (F.23), with its existence stated; reason: Bargmann functions determine vectors
--   - encoding: the Gaussian unitaries without displacement → `HomGauss n` (see Lemma F.8); reason: same set up to phases
-- source:
--   arXiv:2609.40270v1, Lemma F.10, p. 74

import Definitions.hex_1d.hex_1d.Def_GaussFlowTest_Boson

namespace GaussFlowTest

open GaussTesting Asymptotics
/-- **Lemma F.10** (distances under Gaussian unitaries), arXiv:2609.40270v1, p. 74.
With `U` ranging over the Gaussian unitaries without displacement and `Ξ_ψ = B ψ^{⊗2}` (F.48):
`d_Z(Ξ_ψ)² = inf_U R_{C,2}(Uψ)` (F.58) and `d_G(ψ)² = inf_U d_C(Uψ)²` (F.59). -/
theorem lemma_F_10 (n : ℕ) (ψ : Ell2 (Fin n → ℕ)) (hψ : ‖ψ‖ = 1) :
    (∃ Ξ, IsBSOutput ψ Ξ) ∧
    (∀ Ξ, IsBSOutput ψ Ξ →
      distTo Ξ (jointZ n) ^ 2 = ⨅ U : HomGauss n, rejProb (testCq n 2) ((U : Ell2 (Fin n → ℕ) ≃ₗᵢ[ℂ] _) ψ)) ∧
    distTo ψ (Gb n) ^ 2 = ⨅ U : HomGauss n, distTo ((U : Ell2 (Fin n → ℕ) ≃ₗᵢ[ℂ] _) ψ) (Coh n) ^ 2 := by sorry

end GaussFlowTest
