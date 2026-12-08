-- Prove2me | Theorems.hex_23.hex_5d.Thm_LocalInfoDeficit_lemma_1
-- name    : LocalInfoDeficit.lemma_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:33.982592+00:00
-- url     : https://prove2.me/theorems/235d0724-741f-51fa-89d7-7ce9652a464e
-- title:
--   Lemma 1 — $H(\rho,B)=\inf_{\sigma\in S_B}S(\rho\|\sigma)+S(\rho)$
-- statement:
--   Let $\rho$ be a state and $B$ an orthonormal basis of a finite-dimensional space. Let $H(\rho,B)$ be the Shannon entropy of the outcome distribution when $\rho$ is measured in $B$, and $S_B$ the set of all states with eigenbasis $B$. Then
--
--   $$
--   H(\rho,B)=\inf_{\sigma\in S_B}S(\rho\|\sigma)+S(\rho).
--   $$
--
--   Differences from the source:
--   - encoding: a basis B → the columns of a unitary matrix W; reason: Lean convention; same instances
--   - encoding: relative entropy S(ρ|σ) = trρ log ρ − trρ log σ, possibly infinite → published base-2 `qRelEntropy`, +∞ when supp ρ ⊄ supp σ, values and infima in EReal; reason: Lean convention for the extended value; same instances
-- source:
--   M. Horodecki, P. Horodecki, R. Horodecki, J. Oppenheim, A. Sen(De), U. Sen, B. Synak, Local versus non-local information in quantum information theory: formalism and phenomena, arXiv:quant-ph/0410090v1, Lemma 1, p. 14

import Mathlib
import Definitions.hex_a6.hex_b9.Def_LocalInfoDeficit_BasisEntropy
import Definitions.hex_8c.hex_e3.Def_LocalInfoDeficit_Separable

open Matrix

namespace LocalInfoDeficit

/-- **Lemma 1** (arXiv:quant-ph/0410090v1, Lemma 1, p. 14). Given a state `ρ` and an orthonormal basis `B` (the columns
of the unitary `W`), `H(ρ,B) = inf_{σ∈S_B} S(ρ‖σ) + S(ρ)` (29), where `H(ρ,B)` is the Shannon
entropy (base 2) of the outcome distribution of measuring `ρ` in `B` and `S_B` is the set of states
with eigenbasis `B`. The identity is in `EReal`. -/
theorem lemma_1 {ι : Type} [Fintype ι] [DecidableEq ι] (W ρ : Matrix ι ι ℂ)
    (hW : W ∈ Matrix.unitaryGroup ι ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    ((basisEntropy W ρ : ℝ) : EReal) =
      relEntDist (diagIn W) ρ + (QAlgorithms.vnEntropy ρ : EReal) := by sorry

end LocalInfoDeficit
