-- Prove2me | Theorems.hex_37.hex_35.Thm_StandardModelLagrangian_dirac_clifford
-- name    : StandardModelLagrangian.dirac_clifford
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T13:30:06.721901+00:00
-- url     : https://prove2.me/theorems/3735bbab-748b-5aa5-a934-d6debcd596e2
-- title:
--   Clifford relation of the chiral gamma matrices (eq. (18))
-- statement:
--   Eq. (18): the Dirac gamma matrices in the chiral representation, $\gamma^\mu = \begin{pmatrix} 0 & \sigma^\mu \\ \tilde\sigma^\mu & 0\end{pmatrix}$, satisfy the Clifford relation
--
--   $$\gamma^\mu\gamma^\nu + \gamma^\nu\gamma^\mu = 2\,\eta^{\mu\nu}\,\mathbb{1},$$
--
--   as $4\times 4$ complex matrices indexed by `Fin 2 ⊕ Fin 2`, with the Minkowski metric $\eta = \mathrm{diag}(1,-1,-1,-1)$.
-- source:
--   J. Shifflett, *Standard Model Lagrangian (including neutrino mass terms)*, http://einstein-schrodinger.com/Standard_Model.pdf (archived: https://perma.cc/QDL7-VQZZ); extract from W. N. Cottingham, D. A. Greenwood, *An Introduction to the Standard Model of Particle Physics*, 2nd ed., Cambridge University Press, 2007, with PDG 2014/2015 constants. eq. (18);

import Mathlib
import Definitions.hex_50.hex_9f.Def_StandardModelLagrangian_Weyl
import Definitions.hex_27.hex_82.Def_StandardModelLagrangian_Dirac

namespace StandardModelLagrangian

/-- Eq. (18): the chiral-representation gamma matrices satisfy the Clifford
relation `γ^μ γ^ν + γ^ν γ^μ = 2 I g^{μν}`. -/
theorem dirac_clifford (μ ν : Fin 4) :
    gammaMu μ * gammaMu ν + gammaMu ν * gammaMu μ
      = (2 * eta μ ν) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) := by
  sorry

end StandardModelLagrangian
