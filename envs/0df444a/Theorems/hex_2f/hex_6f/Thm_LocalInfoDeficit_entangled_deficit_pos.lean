-- Prove2me | Theorems.hex_2f.hex_6f.Thm_LocalInfoDeficit_entangled_deficit_pos
-- name    : LocalInfoDeficit.entangled_deficit_pos
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:10:01.481692+00:00
-- url     : https://prove2.me/theorems/2f6f1d31-486a-573e-8a95-b88527a81ef4
-- title:
--   Eq. (47) — every entangled state has $\Delta>0$
-- statement:
--   Every entangled state is informationally nonlocal: if $\rho$ is not (fully) separable with respect to the allocation, then
--
--   $$
--   \Delta(\rho)>0.
--   $$
--
--   Differences from the source:
--   - generalization: 'for both bipartite as well as multipartite states' (Section VII), qubit examples → any finite set of parties, any elementary subsystems of any dimensions; reason: the bullet is stated for bipartite and multipartite states; every such configuration is an instance
-- source:
--   M. Horodecki, P. Horodecki, R. Horodecki, J. Oppenheim, A. Sen(De), U. Sen, B. Synak, Local versus non-local information in quantum information theory: formalism and phenomena, arXiv:quant-ph/0410090v1, Section VII, eq. (47), p. 17

import Mathlib
import Definitions.hex_b1.hex_a4.Def_LocalInfoDeficit_Deficit
import Definitions.hex_8c.hex_e3.Def_LocalInfoDeficit_Separable

open Matrix

namespace LocalInfoDeficit

/-- **Every entangled state is informationally nonlocal** (arXiv:quant-ph/0410090v1, Section VII, eq. (47), p. 17).
Any entangled state has nonzero deficit: `∆(ρ_entangled) > 0` (47).

"Entangled" means not (fully) separable w.r.t. the allocation `own`; Section VII states the
implication for bipartite and multipartite states, so any finite set of parties is allowed. -/
theorem entangled_deficit_pos {P J : Type} [Fintype P] [DecidableEq P] [Fintype J] [DecidableEq J]
    (d : J → ℕ) (own : J → P) (ρ : Matrix (Sp d) (Sp d) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (hent : ¬ IsSep own ρ) :
    0 < deficit own ρ := by sorry

end LocalInfoDeficit
