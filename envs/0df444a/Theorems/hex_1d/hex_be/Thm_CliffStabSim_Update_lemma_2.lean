-- Prove2me | Theorems.hex_1d.hex_be.Thm_CliffStabSim_Update_lemma_2
-- name    : CliffStabSim.Update.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:06.83162+00:00
-- url     : https://prove2.me/theorems/1dbe06c5-e340-5f1b-af85-ed8fa0fa6e49
-- title:
--   Lemma 2 — $[M,DG]\in\pm B_{gc}$ and $M$, $DG$ effectively commute or anticommute
-- statement:
--   Assume the standing assumptions of Sec. VI B (as in Lemma 1), and let $\psi$ be the current state after any sequence of Pauli-or-hook errors and protocol measurements. Let $M=G_i$ be a protocol measurement and $\tilde G=DG_j$ a Pauli-dressed original generator, where $D$ is an accumulated Pauli dressing. Then
--   $$[M,\tilde G]\in\pm B_{gc}\qquad\text{(Eq. (98))},$$
--   and $M$ and $\tilde G$ effectively commute or effectively anticommute on the current state:
--   $$[M,\tilde G]\,\psi=\pm\psi\qquad\text{(Eq. (99))}.$$
--
--   Differences from the source:
--   - encoding: 'after any sequence of Pauli-or-hook errors and protocol measurements', 'the current generators/group/state' → a pair (ψ, G') reachable in the inductive execution `Reach F ψ₀` (any finite sequence; any pivot among the effectively anticommuting generators; any outcome of nonzero Born probability; generators unchanged when no generator effectively anticommutes); the current group is `curGroup G'`; reason: the update rules of Sec. VI B written as a transition relation; every sequence and branch of the source is one execution
--   - reading: Pauli-or-hook errors (single-qubit Pauli errors and Clifford errors each equal to a Clifford factor with the same support, p. 14) → a data-error step is `X_q^a Z_q^b` or an element of `L_C`; reason: hook errors are the Clifford factors themselves (p. 14); products of several errors are sequences of steps
--   - generalization: executions whose protocol measurements are noiseless original generators (Sec. VI B 1) → `Reach` executions whose measurement steps are any Hermitian effectively measured operators of Eq. (127) (factorwise dressings D_i ∈ D, including the (C†)² dressing of Sec. VI B 2); the measured M of the lemma is still a noiseless original generator G_i; reason: Sec. VI B 2 (pp. 18-19) extends the arguments to these operators; executions with noiseless measurements are a special case
--   - reading: 'D is an accumulated Pauli dressing' → D ∈ accDressings F: a finite product of elements of D and phases ±1, ±i; reason: the dressings a generator accumulates under errors are products of the dressings [E, U] (Eqs. (77)-(80), (92)), up to phases
-- source:
--   Takada, Bartlett, Williamson, Exact efficient simulation of noisy logical magic states using Clifford stabilizers, arXiv:2609.16929v1, Lemma 2, Eqs. (98)-(99), pp. 16-17

import Mathlib
import Definitions.hex_8c.hex_eb.Def_CliffStabSim_Update_Protocol

open Matrix

namespace CliffStabSim.Update

/-- Lemma 2 (arXiv:2609.16929v1, pp. 16-17): for a protocol measurement `M = G_i` and a
Pauli-dressed original generator `G̃ = D G_j` (`D` an accumulated Pauli dressing),
`[M, G̃] ∈ ±B_gc` (Eq. (98)), and on the current state `[M, G̃] ψ = ±ψ` (Eq. (99)). -/
theorem lemma_2 {n : ℕ} (F : FactoredGens n) (ψ₀ : Vec n) (hS : StandingSetting F ψ₀)
    {ψ : Vec n} {G : Fin n → Op n} (hR : Reach F ψ₀ ψ G) :
    ∀ i j : Fin n, ∀ D ∈ accDressings F,
      (gcomm (F.gen i) (D * F.gen j) ∈ Bgc F ∨ -gcomm (F.gen i) (D * F.gen j) ∈ Bgc F) ∧
        (EffComm (F.gen i) (D * F.gen j) ψ ∨ EffAnti (F.gen i) (D * F.gen j) ψ) := by sorry

end CliffStabSim.Update
