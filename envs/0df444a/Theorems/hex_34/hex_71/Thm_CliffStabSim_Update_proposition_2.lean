-- Prove2me | Theorems.hex_34.hex_71.Thm_CliffStabSim_Update_proposition_2
-- name    : CliffStabSim.Update.proposition_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:43.137246+00:00
-- url     : https://prove2.me/theorems/347118d8-4203-5348-89a1-a89ef0417d5f
-- title:
--   Proposition 2 — an effectively anticommuting measurement is uniformly random and the pivot update is valid
-- statement:
--   Assume the standing assumptions of Sec. VI B, and let $(\psi,G_1',\dots,G_n')$ be the current state and generators after any sequence of Pauli-or-hook errors and protocol measurements. Let $M$ be a Hermitian protocol measurement that effectively anticommutes with a current generator $G_p'$ on $\psi$. Then
--
--   1. the outcome is uniformly random: each outcome $m=\pm1$ has probability $\|\Pi_m(M)\psi\|^2=\tfrac12$;
--   2. for each outcome $(-1)^b$, the generators updated with pivot $G_p'$,
--   $$G_j'\leftarrow G_j'G_p'\ \ (j\neq p,\ G_j'\text{ effectively anticommuting with }M),\qquad G_p'\leftarrow(-1)^bM\qquad\text{(Eqs. (106)-(107))},$$
--   all stabilize the post-measurement state $\Pi_{(-1)^b}(M)\psi/\|\Pi_{(-1)^b}(M)\psi\|$.
--
--   Differences from the source:
--   - encoding: 'after any sequence of Pauli-or-hook errors and protocol measurements', 'the current generators/group/state' → a pair (ψ, G') reachable in the inductive execution `Reach F ψ₀` (any finite sequence; any pivot among the effectively anticommuting generators; any outcome of nonzero Born probability; generators unchanged when no generator effectively anticommutes); the current group is `curGroup G'`; reason: the update rules of Sec. VI B written as a transition relation; every sequence and branch of the source is one execution
--   - reading: Pauli-or-hook errors (single-qubit Pauli errors and Clifford errors each equal to a Clifford factor with the same support, p. 14) → a data-error step is `X_q^a Z_q^b` or an element of `L_C`; reason: hook errors are the Clifford factors themselves (p. 14); products of several errors are sequences of steps
--   - generalization: protocol measurement = measurement of a noiseless original generator (Sec. VI B 1) → any Hermitian effectively measured operator of Eq. (127) (factorwise dressings D_i ∈ D, including the (C†)² dressing of Sec. VI B 2); reason: Sec. VI B 2 (p. 18-19) extends the statement to these operators; taking all t_i = 0 gives the noiseless generators, so the source's claim is the special case
--   - reading: 'This ensures that the Clifford-stabilizer group can be updated in the way described in Eqs. (106) and (107)' → every pivot-updated generator stabilizes the post-measurement state; reason: that the updated group still determines the state uniquely is the separate Sec. VI B 1 milestone `uniqueness_preserved`
-- source:
--   Takada, Bartlett, Williamson, Exact efficient simulation of noisy logical magic states using Clifford stabilizers, arXiv:2609.16929v1, Proposition 2, Eqs. (106)-(107), p. 17; extension to Pauli-dressed measured operators, Sec. VI B 2, pp. 18-19

import Mathlib
import Definitions.hex_8c.hex_eb.Def_CliffStabSim_Update_Protocol

open Matrix

namespace CliffStabSim.Update

/-- Proposition 2 (arXiv:2609.16929v1, p. 17): if a protocol measurement `M` effectively
anticommutes with a current generator `G'_p`, each outcome has probability `1/2`, and after
the pivot update (Eqs. (106)-(107)) with pivot `p` every updated generator stabilizes the
post-measurement state. -/
theorem proposition_2 {n : ℕ} (F : FactoredGens n) (ψ₀ : Vec n) (hS : StandingSetting F ψ₀)
    {ψ : Vec n} {G : Fin n → Op n} (hR : Reach F ψ₀ ψ G)
    (M : Op n) (hM : M ∈ effMeasured F) (hMh : Mᴴ = M) (p : Fin n) (hp : EffAnti M (G p) ψ) :
    (∀ b : Bool, bornProb b M ψ = 1 / 2) ∧
      ∀ (b : Bool) (j : Fin n),
        pivotUpdate G M p b ψ j *ᵥ postState b M ψ = postState b M ψ := by sorry

end CliffStabSim.Update
