-- Prove2me | Theorems.hex_02.hex_82.Thm_QEntropyRemainder_eq_2_5
-- name    : QEntropyRemainder.eq_2_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:12.928097+00:00
-- url     : https://prove2.me/theorems/028275b3-7419-504c-b939-ced4408450cc
-- title:
--   Equation (2.5) — $S_1+S_2-S_{12}=D(\rho_{12}\|\rho_1\otimes\rho_2)$
-- statement:
--   For every density matrix $\rho_{12}$ on $\mathcal H_1\otimes\mathcal H_2$ (no invertibility assumed), with $\rho_1=\operatorname{Tr}_2\rho_{12}$, $\rho_2=\operatorname{Tr}_1\rho_{12}$ and $S_1,S_2,S_{12}$ their von Neumann entropies (natural logarithm),
--   $$S_1+S_2-S_{12}=D(\rho_{12}\|\rho_1\otimes\rho_2).$$
--   No support hypothesis is assumed: $\operatorname{supp}\rho_{12}\subseteq\operatorname{supp}(\rho_1\otimes\rho_2)$ always holds.
--
--   Differences from the source:
--   - reading: density matrices on Hilbert spaces H1, H2, … (dimension not stated) → matrices over finite index types (finite-dimensional spaces); reason: the paper works with density matrices, matrix logarithms and Golden–Thompson throughout and its Example is N-dimensional; it states no trace-class or finite-entropy hypothesis that an infinite-dimensional reading would need
--   - encoding: D(ρ‖σ) = Tr ρ(ln ρ − ln σ), possibly +∞ → real-valued Tr ρ(ln ρ − ln σ) with ln 0 := 0; reason: supp ρ12 ⊆ supp(ρ1⊗ρ2) always holds, so the real formula is the paper's finite value; no premise added
-- source:
--   E. A. Carlen, E. H. Lieb, Remainder Terms for Some Quantum Entropy Inequalities, arXiv:1402.3840v2, Equation (2.5), p. 3

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_5b.hex_e2.Def_QEntropyRemainder_MatrixFunctions
import Definitions.hex_2e.hex_0b.Def_QEntropyRemainder_PartialTrace

open scoped Matrix ComplexOrder Kronecker

namespace QEntropyRemainder

open QAlgorithms (IsDensityMatrix)

/-- **Equation (2.5)** (arXiv:1402.3840v2, p. 3). For every density matrix `ρ₁₂` on `H₁ ⊗ H₂`
(no invertibility), with `ρ₁ = Tr₂ ρ₁₂`, `ρ₂ = Tr₁ ρ₁₂`:
`S₁ + S₂ − S₁₂ = D(ρ₁₂ ‖ ρ₁ ⊗ ρ₂)`.
(`supp ρ₁₂ ⊆ supp(ρ₁ ⊗ ρ₂)` always holds, so `D` is the genuine, finite relative entropy.) -/
theorem eq_2_5 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) (hρ : IsDensityMatrix ρ) :
    vnEntropy (ptrace2 ρ) + vnEntropy (ptrace1 ρ) - vnEntropy ρ =
      relEntropy ρ (ptrace2 ρ ⊗ₖ ptrace1 ρ) := by sorry

end QEntropyRemainder
