-- Prove2me | Theorems.hex_29.hex_1e.Thm_WitnessExpansion_observation_2
-- name    : WitnessExpansion.observation_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:52:04.76655+00:00
-- url     : https://prove2.me/theorems/291e5810-c0ee-5f00-8cca-33a27c47c83f
-- title:
--   Observation 2 — state moments cannot detect magic
-- statement:
--   A criterion depending only on the moments $\{\mathrm{Tr}(\rho^k)\}_k$ cannot detect a magic state, in both the qudit ($q$ an odd prime, $\mathrm{STAB}_{n,q}$) and the qubit ($\mathrm{STAB}_n$) stabilizer theories: if a predicate on the moment sequence holds only on non-stabilizer states, it holds on no state.
--
--   Differences from the source:
--   - encoding: n-qudit Hilbert space (C^q)^{⊗n}, q an odd prime → basis Fin n → ZMod q with [Fact q.Prime] and q ≠ 2; reason: relabelling of the computational basis
--   - reading: ‘a criterion depending only on {Tr(ρ^k)}_k cannot detect a magic state’ → every predicate Crit on k ↦ Tr(ρ^k) that is sound (Crit ⇒ ρ ∉ STAB) holds for no state; reason: a criterion is a sufficient condition for ρ ∉ STAB; ‘cannot detect’ means it never fires
-- source:
--   arXiv:2606.27105v1, Observation 2, p. 9

import Mathlib
import Definitions.hex_d3.hex_62.Def_WitnessExpansion_Qudit
import Definitions.hex_39.hex_ff.Def_WitnessExpansion_Qubit

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion

open FermiCap.Gaussian Part4


/-- **Observation 2** (state moments cannot detect magic), arXiv:2606.27105v1, p. 9. A criterion
that depends only on the state moments `{Tr(ρ^k)}_k` is a predicate `Crit` on the moment sequence
`k ↦ Tr(ρ^k)`. If it is sound (it never holds on a stabilizer state: `Crit(moments ρ) → ρ ∉ STAB`),
then it detects no magic state: `Crit(moments ρ)` fails for every state `ρ`. This holds in the
qudit theory (`STAB_{n,q}`, `q` an odd prime) and in the qubit theory (`STAB_n`). -/
theorem observation_2 :
    (∀ (n q : ℕ) [Fact (Nat.Prime q)], q ≠ 2 → ∀ Crit : (ℕ → ℂ) → Prop,
      (∀ ρ : Matrix (Qudits n q) (Qudits n q) ℂ, IsState ρ → Crit (fun k => (ρ ^ k).trace) → ρ ∉ stabQ n q) →
      ∀ ρ : Matrix (Qudits n q) (Qudits n q) ℂ, IsState ρ → ¬ Crit (fun k => (ρ ^ k).trace)) ∧
    (∀ (n : ℕ) (Crit : (ℕ → ℂ) → Prop),
      (∀ ρ : FermiCap.Gaussian.Op n, IsState ρ → Crit (fun k => (ρ ^ k).trace) → ρ ∉ stab n) →
      ∀ ρ : FermiCap.Gaussian.Op n, IsState ρ → ¬ Crit (fun k => (ρ ^ k).trace)) := by sorry

end WitnessExpansion
