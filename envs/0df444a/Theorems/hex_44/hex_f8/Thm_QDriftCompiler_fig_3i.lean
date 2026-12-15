-- Prove2me | Theorems.hex_44.hex_f8.Thm_QDriftCompiler_fig_3i
-- name    : QDriftCompiler.fig_3i
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:21.982912+00:00
-- url     : https://prove2.me/theorems/44f879d8-32df-5e1b-82c3-ded22df7b621
-- title:
--   Fig. 3(i) — controlled-$e^{i\tau Z}$ from two $Z$ rotations and two CNOTs
-- statement:
--   On $\mathbb C^2\otimes\mathbb C^2$ (control first), $\mathrm{CNOT}=|0\rangle\langle0|\otimes1+|1\rangle\langle1|\otimes X$. For every real $\tau$: $\mathrm{CNOT}\,(1\otimes e^{-i\tau Z/2})\,\mathrm{CNOT}\,(1\otimes e^{i\tau Z/2})=|0\rangle\langle0|\otimes1+|1\rangle\langle1|\otimes e^{i\tau Z}$, i.e. the circuit $e^{i\tau Z/2}$ (target), CNOT, $e^{-i\tau Z/2}$ (target), CNOT implements controlled-$e^{i\tau Z}$.
--
--   Differences from the source:
--   - reading: circuit diagram (gates left to right, control on the top wire) → matrix product with the first gate rightmost, control as the first tensor factor; reason: a circuit applies its gates left to right, so the operator is their product in reverse order
-- source:
--   arXiv:1811.08017v2, Fig. 3(i) (p. 8)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels

open scoped Matrix ComplexOrder Kronecker ENNReal

noncomputable section

namespace QDriftCompiler

open QAlgorithms

/-- arXiv:1811.08017v2, Fig. 3(i) (p. 8): on `ℂ² ⊗ ℂ²` (control first), the circuit
`e^{iτZ/2}` (target), CNOT, `e^{−iτZ/2}` (target), CNOT implements controlled-`e^{iτZ}`:
`CNOT · (1 ⊗ e^{−iτZ/2}) · CNOT · (1 ⊗ e^{iτZ/2}) = |0⟩⟨0| ⊗ 1 + |1⟩⟨1| ⊗ e^{iτZ}` (matrix
products, the first gate rightmost). -/
theorem fig_3i (τ : ℝ) :
    cnot * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          NormedSpace.exp ((-((τ / 2 : ℝ) : ℂ) * Complex.I) • pauliZ)) *
        cnot * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          NormedSpace.exp ((((τ / 2 : ℝ) : ℂ) * Complex.I) • pauliZ)) =
      controlled (NormedSpace.exp (((τ : ℂ) * Complex.I) • pauliZ)) := by sorry

end QDriftCompiler
