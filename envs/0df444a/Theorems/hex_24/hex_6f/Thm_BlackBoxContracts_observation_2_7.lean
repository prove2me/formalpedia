-- Prove2me | Theorems.hex_24.hex_6f.Thm_BlackBoxContracts_observation_2_7
-- name    : BlackBoxContracts.observation_2_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:36:02.350354+00:00
-- url     : https://prove2.me/theorems/246f7b69-a237-55e2-89bb-b9b89de72cca
-- title:
--   Observation 2.7 — every coarse-correlated equilibrium of α is dropout-stable with respect to α
-- statement:
--   Any coarse-correlated equilibrium $D$ of a share vector $\alpha$ is dropout-stable with respect to $\alpha$: for every agent $i$, $\mathbb E_{S\sim D}[\alpha_i f(S)-c(S_i)]\ge\mathbb E_{S\sim D}[\alpha_i f(S_{-i})]$. Stated in the additive-cost model for every reward $f$, every real cost vector and every real share vector.
--
--   Differences from the source:
--   - generalization: the standing assumptions (f ≥ 0 monotone normalized, c ≥ 0) and α a contract → any real f, c and any real share vector α; reason: the observation only uses the deviation T_i = ∅ and c(∅) = 0; it specializes to the paper's instances
--   - encoding: agents [n] and actions A = [m] → finite types ι, T with owner : T → ι (Fin n, Fin m in the algorithmic part); reason: relabeling; same instances
-- source:
--   arXiv:2511.19358v1, Observation 2.7, p. 11

import Mathlib
import Definitions.hex_8f.hex_de.Def_BlackBoxContracts_Model

set_option autoImplicit false

namespace BlackBoxContracts

/-- **Observation 2.7** (arXiv:2511.19358v1, p. 11). Any coarse-correlated equilibrium of `α` is also
dropout-stable with respect to `α`.

Stated for the paper's model with additive costs, for every reward function `f`, every real cost
vector `c` and every real share vector `α`. -/
theorem observation_2_7 {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T]
    (owner : T → ι) (f : Finset T → ℝ) (c : T → ℝ) (α : ι → ℝ) (D : PMF (Finset T))
    (hD : (Model.additive owner f c).IsCCE α D) :
    (Model.additive owner f c).IsDropoutStable α D := by sorry

end BlackBoxContracts
