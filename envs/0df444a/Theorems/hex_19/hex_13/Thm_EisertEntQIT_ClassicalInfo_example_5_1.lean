-- Prove2me | Theorems.hex_19.hex_13.Thm_EisertEntQIT_ClassicalInfo_example_5_1
-- name    : EisertEntQIT.ClassicalInfo.example_5_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:25:39.363481+00:00
-- url     : https://prove2.me/theorems/1913ef04-41b6-5c1a-9d08-ccf730fe8b9e
-- title:
--   Example 5.1 (corrected: S(σ) = 2 − (3/4)log₂3, not (3/4)log₂3) — two Bell pairs with lost order: $D_\rightarrow=D_\leftrightarrow=\frac34\log_23$ and $\Delta D_\leftrightarrow=\Delta I$
-- statement:
--   Alice and Bob share two Bell pairs $A_1B_1$, $A_2B_2$ with state vector $|\psi\rangle$ (5.3) and lose the record of the order of the pairs, so that the state becomes
--   $$\sigma=\tfrac12\big(|\psi\rangle\langle\psi|+|\varphi\rangle\langle\varphi|\big)\quad(5.5),$$
--   with $|\varphi\rangle$ (5.4) the vector with $B_1$ and $B_2$ interchanged ($\mathcal H_A=\mathcal H_{A_1}\otimes\mathcal H_{A_2}$, $\mathcal H_B=\mathcal H_{B_1}\otimes\mathcal H_{B_2}$). Then
--   * $D_\rightarrow(\sigma)=D_\leftrightarrow(\sigma)=\frac34\log_23$ (5.16), where $D_\rightarrow$ is the distillable entanglement for one-way LOCC (Alice to Bob) and $D_\leftrightarrow$ for LOCC;
--   * $\Delta I=S(\sigma)=-\frac14\log_2\frac14-\frac34\log_2\frac34$ (5.17);
--   * $\Delta D_\leftrightarrow=\Delta I$ (5.19), where $\Delta D_\leftrightarrow=D_\leftrightarrow(|\psi\rangle\langle\psi|)-D_\leftrightarrow(\sigma)$ (5.18); stated as $D_\leftrightarrow(|\psi\rangle\langle\psi|)=D_\leftrightarrow(\sigma)+S(\sigma)$.
--
--   Differences from the source:
--   - correction: (5.17) ΔI = S(σ) = −(1/4)log₂(1/4) − (3/4)log₂(3/4) = (3/4)log₂(3) → S(σ) = −(1/4)log₂(1/4) − (3/4)log₂(3/4) (which equals 2 − (3/4)log₂3 ≈ 0.811); reason: the last equality of (5.17) is an arithmetic slip: −(1/4)log₂(1/4) − (3/4)log₂(3/4) = 1/2 + (3/4)(2 − log₂3) = 2 − (3/4)log₂3 ≈ 0.811, while (3/4)log₂3 ≈ 1.189; the eigenvalues 1/4, 3/4 of σ (5.6) confirm the first expression; with it ΔD↔ = 2 − (3/4)log₂3 = ΔI, which is the ratio 1 asserted in (5.19); Example 5.3 (5.37) uses the same value 2 − (3/4)log₂3
--   - encoding: D→: distillable entanglement "with respect to one-local operations with classical communication from Alice to Bob" (p. 101) → distillableOneWay: footnote 2 for finite-round LOCC protocols in which Alice does not act after Bob; reason: the same definition (2.6)–(2.7) for the one-way class
--   - encoding: D↔ (footnote 2, (2.6)–(2.7)): maximal rate, fidelity with "a maximally entangled state" → distillableLOCC: supremum in EReal of the rates of finite-round LOCC protocols, fidelity with d^{-1/2}∑_k|kk⟩; reason: the maximum is a supremum; every maximally entangled reference state is reached by a local unitary, which LOCC contains; same quantity
--   - encoding: ΔD↔/ΔI = 1 with ΔD↔ = D↔(initial) − D↔(σ), ΔI = S(σ) → D↔(initial) = D↔(σ) + S(σ) in EReal; reason: no division and no EReal subtraction; equivalent wherever the ratio is defined (ΔI > 0, finite D↔); also meaningful at ΔI = 0
--   - encoding: log (ebits), S(ρ) = −tr[ρ log ρ] → Real.logb 2; published vnEntropy (bits); reason: the book uses base-2 logarithms for entropies and ebits (p. 12)
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Example 5.1, p. 88

import Mathlib
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_21.hex_7d.Def_EisertEntQIT_ClassicalInfo_Basic
import Definitions.hex_61.hex_05.Def_EisertEntQIT_ClassicalInfo_Distillable
import Definitions.hex_c5.hex_99.Def_EisertEntQIT_ClassicalInfo_Example51

namespace EisertEntQIT.ClassicalInfo

open ShadowTomography.QuantumLB

/-- **Example 5.1** (Eisert, *Entanglement in Quantum Information Theory*, arXiv:quant-ph/0610253v1,
Example 5.1, pp. 88–90, PDF 98–100), corrected value of `S(σ)`.

Two Bell pairs whose order is lost: `σ = (|ψ⟩⟨ψ| + |φ⟩⟨φ|)/2` (5.5). Then
* `D→(σ) = D↔(σ) = (3/4) log₂ 3` (5.16);
* `ΔI = S(σ) = −(1/4) log₂(1/4) − (3/4) log₂(3/4)` (5.17) (the book's further simplification of this
  value to `(3/4) log₂ 3` is an arithmetic slip: the expression equals `2 − (3/4) log₂ 3`);
* `ΔD↔/ΔI = 1` (5.19), with `ΔD↔ = D↔(|ψ⟩⟨ψ|) − D↔(σ)` (5.18), stated as
  `D↔(|ψ⟩⟨ψ|) = D↔(σ) + S(σ)`. -/
theorem example_5_1 :
    let σ : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ :=
      (1 / 2 : ℂ) • (EisertEntQIT.ModifiedREE.pureState ex51Psi + EisertEntQIT.ModifiedREE.pureState ex51Phi)
    distillableOneWay σ = ((3 / 4 * Real.logb 2 3 : ℝ) : EReal) ∧
    EisertEntQIT.ModifiedREE.distillableLOCC σ = ((3 / 4 * Real.logb 2 3 : ℝ) : EReal) ∧
    vnEntropy σ = -(1 / 4) * Real.logb 2 (1 / 4) - 3 / 4 * Real.logb 2 (3 / 4) ∧
    EisertEntQIT.ModifiedREE.distillableLOCC (EisertEntQIT.ModifiedREE.pureState ex51Psi) = EisertEntQIT.ModifiedREE.distillableLOCC σ + ((vnEntropy σ : ℝ) : EReal) := by sorry

end EisertEntQIT.ClassicalInfo
