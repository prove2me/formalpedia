-- Prove2me | Theorems.hex_2b.hex_3e.Thm_QCMIRecon_footnote_30_converse
-- name    : QCMIRecon.footnote_30_converse
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:19.444228+00:00
-- url     : https://prove2.me/theorems/2b3e472b-6894-5f52-916a-5c9d56a2b712
-- title:
--   Footnote [30] — a perfect reconstruction $\Lambda\otimes\mathrm{id}_R(\rho_{BR})=\rho_{BCR}$ forces $I(C:R|B)_\rho=0$
-- statement:
--   Let $\rho_{BCR}$ be a state and $\Lambda:B\to BC$ a quantum channel. If $\Lambda\otimes\mathrm{id}_R(\rho_{BR})=\rho_{BCR}$, then $I(C:R|B)_\rho=0$.
--
--   This is the converse of the fact, from Ref. [8], that quantum Markov states have perfect reconstruction maps; the footnote proves it by monotonicity of the relative entropy under $\Lambda\otimes\mathrm{id}_R$ and then $\operatorname{tr}_C$.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces $B$, $C$, $R$ and a state $\rho_{BCR}$ → finite index types, $\rho$ a positive semidefinite trace-one matrix indexed by `(B × C) × R`; reason: Lean convention for finite-dimensional quantum systems; same instances
--   - encoding: $I(C:R|B)$ with an unspecified logarithm → base 2; reason: the conclusion $I=0$ does not depend on the base
-- source:
--   Brandão, Harrow, Oppenheim, Strelchuk, Quantum Conditional Mutual Information, Reconstructed States, and State Redistribution, arXiv:1411.4921v4, Footnote [30] (p. 7): converse of the Markov reconstruction, p. 7

import Mathlib
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_f5.hex_95.Def_WildeQIT_EntBreaking_IsQuantumChannel
import Definitions.hex_65.hex_ee.Def_QCMIRecon_Systems
import Definitions.hex_66.hex_a6.Def_QCMIRecon_cmi

open Matrix

namespace QCMIRecon

/-- **Footnote [30]: converse of the Markov reconstruction** (arXiv:1411.4921v4, footnote [30],
p. 7). If a quantum channel `Λ : B → BC` reconstructs `ρ_BCR` exactly, `Λ ⊗ id_R(ρ_BR) = ρ_BCR`, then
`I(C : R|B)_ρ = 0`. -/
theorem footnote_30_converse {B C R : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    [Fintype R] [DecidableEq R] (ρ : Matrix ((B × C) × R) ((B × C) × R) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) (Λ : Matrix B B ℂ →ₗ[ℂ] Matrix (B × C) (B × C) ℂ)
    (hΛ : WildeQIT.EntBreaking.IsQuantumChannel Λ) (hrec : recon Λ ρ = ρ) :
    cmi ρ = 0 := by sorry

end QCMIRecon
