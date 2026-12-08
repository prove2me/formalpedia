-- Prove2me | Theorems.hex_44.hex_a6.Thm_DenserPlanarSC_lemma_10
-- name    : DenserPlanarSC.lemma_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:16:54.311767+00:00
-- url     : https://prove2.me/theorems/44a685c1-675c-51de-ad0e-7782b0ce122b
-- title:
--   Lemma 10 — integer multiply-add $|y\rangle|z\rangle\mapsto|Zy+z\rangle$: all three resource columns
-- statement:
--   There is one absolute constant $K$ such that for all classical integers $Y,Z\ge1$ and register sizes $n_Y,n_Z$ with $Y\le2^{n_Y}$, $Z\le2^{n_Z}$, the map $|y\rangle|z\rangle\mapsto|Zy+z\rangle$ on the $n_Y+n_Z$ qubits (correct on every $y<Y$, $z<Z$) is computed by reversible circuits with (clean ancillae, dirty ancillae, Toffoli count)
--
--   | Minimum Toffoli | Fewer ancilla | Minimum ancilla |
--   |---|---|---|
--   | $(2(n_Z+n_Y)-1,\ 0,\ \le4n_Y(n_Z+3))$ | $(n_Z+n_Y,\ 0,\ \le5n_Y(n_Z+4))$ | $(1,\ 0,\ \le24n_Yn_Z(\log_2n_Z-2)+Kn_Y)$ |
--
--   in the circuit model of Lemma 8.
--
--   Differences from the source:
--   - generalization: $y$, $z$ non-zero with $y<Y$, $z<Z$ → every $y<Y$ and $z<Z$; reason: the circuit must be correct on every admissible register value; $y,z\ne0$ is the special case
--   - generalization: $|y\rangle$, $|z\rangle$ are $n_Y$- and $n_Z$-qubit registers → any $n_Y,n_Z$ with $Y\le2^{n_Y}$, $Z\le2^{n_Z}$; reason: the registers must hold every $y<Y$, $z<Z$; this covers in particular $n_Y=\lceil\log_2Y\rceil$, $n_Z=\lceil\log_2Z\rceil$
--   - reading: "a quantum circuit ... using the following resources", exact Toffoli entries → reversible circuit over NOT, CNOT, Toffoli and measurement-based AND uncomputation with exactly the listed clean ancilla wires and no dirty ancilla; Toffoli count at most $4n_Y(n_Z+3)$, $5n_Y(n_Z+4)$; reason: the gate set of the proof (Lemmas 8 and 9); budgets are upper bounds
--   - reading: $24n_Yn_Z(\log_2n_Z-2)+O(n_Y)$ → $\le24n_Yn_Z(\log_2n_Z-2)+K\,n_Y$ with one constant $K$ chosen before $Y,Z,n_Y,n_Z$; reason: $O(n_Y)$ is at most a constant times $n_Y$
--   - encoding: output register $|Zy+z\rangle$ → the same $n_Z+n_Y$ qubits (input $2^{n_Z}y+z$, output $Zy+z$, little-endian); reason: $Zy+z<ZY\le2^{n_Y+n_Z}$, so the output fits; the proof's $|0\rangle|Zy+z\rangle$ returns the extra qubit as the clean ancilla
--   - encoding: $2(n_Z+n_Y)-1$ at $n_Z+n_Y=0$ → natural-number subtraction; reason: only the trivial empty register is affected
-- source:
--   Low, Huggins, Berry, Khattar, White, Rubin, Babbush, A Denser Planar Surface Code, arXiv:2605.30455v1, Lemma 10 and its proof, p. 89

import Mathlib
import Definitions.hex_d5.hex_7b.Def_DenserPlanarSC_ReversibleCircuit
import Definitions.hex_86.hex_15.Def_DenserPlanarSC_ArithmeticSpecs

set_option autoImplicit false

noncomputable section

namespace DenserPlanarSC

/-- **Lemma 10** (Integer multiply-add), arXiv:2605.30455v1, p. 89 (all three columns).

There is one absolute constant `K` such that for all classical `Y, Z ≥ 1` and register sizes
`nY, nZ` with `Y ≤ 2^{nY}`, `Z ≤ 2^{nZ}`, the map `|y⟩|z⟩ ↦ |Zy + z⟩` on the `nY + nZ` data qubits
(correct on every `y < Y`, `z < Z`) has circuits with (clean ancillae, dirty ancillae, Toffoli
gates) `(2(nZ + nY) − 1, 0, ≤ 4nY(nZ + 3))`, `(nZ + nY, 0, ≤ 5nY(nZ + 4))` and
`(1, 0, ≤ 24 nY nZ (log₂ nZ − 2) + K·nY)`. -/
theorem lemma_10 :
    ∃ K : ℝ, ∀ Y Z nY nZ : ℕ, 0 < Y → 0 < Z → Y ≤ 2 ^ nY → Z ≤ 2 ^ nZ →
      Realizable (nZ + nY) (2 * (nZ + nY) - 1) 0
        (fun v => mulAddY nY nZ v < Y ∧ mulAddZ nY nZ v < Z) (mulAddMap nY nZ Z)
        (fun t => t ≤ 4 * nY * (nZ + 3)) ∧
      Realizable (nZ + nY) (nZ + nY) 0
        (fun v => mulAddY nY nZ v < Y ∧ mulAddZ nY nZ v < Z) (mulAddMap nY nZ Z)
        (fun t => t ≤ 5 * nY * (nZ + 4)) ∧
      Realizable (nZ + nY) 1 0
        (fun v => mulAddY nY nZ v < Y ∧ mulAddZ nY nZ v < Z) (mulAddMap nY nZ Z)
        (fun t => (t : ℝ) ≤ 24 * nY * nZ * (Real.logb 2 nZ - 2) + K * nY) := by sorry

end DenserPlanarSC
