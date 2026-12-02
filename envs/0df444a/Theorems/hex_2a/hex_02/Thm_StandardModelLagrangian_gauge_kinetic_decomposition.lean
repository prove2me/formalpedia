-- Prove2me | Theorems.hex_2a.hex_02.Thm_StandardModelLagrangian_gauge_kinetic_decomposition
-- name    : StandardModelLagrangian.gauge_kinetic_decomposition
-- status  : Disproved
-- author  : @LG
-- created : 2026-11-28T12:55:32.331347+00:00
-- url     : https://prove2.me/theorems/2a0299bc-64dd-57b5-ac22-e9314b0a3fd2
-- title:
--   Gauge kinetic decomposition (eq. (11))
-- statement:
--   Eq. (11): the $U(1)$ and $SU(2)$ gauge kinetic terms of eq. (1) decompose into the free kinetic terms of the photon, $Z$ and charged-$W$ fields of eq. (12) plus explicit higher-order terms,
--
--   $$-\tfrac14 B_{\mu\nu}B^{\mu\nu} - \tfrac18\operatorname{tr}(W_{\mu\nu}W^{\mu\nu}) = -\tfrac14 A_{\mu\nu}A^{\mu\nu} - \tfrac14 Z_{\mu\nu}Z^{\mu\nu} - \tfrac12\,\mathcal{W}^+_{\mu\nu}\mathcal{W}^{-\mu\nu} + (\text{cubic and quartic terms}),$$
--
--   where the remainder is written out explicitly (non-degenerately) as the contraction of the commutator piece $W_\mu W_\nu - W_\nu W_\mu$ of $W_{\mu\nu}$ against the free field strengths and against itself, with the prefactors $(ig_2/2)$ and $(ig_2/2)^2$.
-- source:
--   J. Shifflett, *Standard Model Lagrangian (including neutrino mass terms)*, http://einstein-schrodinger.com/Standard_Model.pdf (archived: https://perma.cc/QDL7-VQZZ); extract from W. N. Cottingham, D. A. Greenwood, *An Introduction to the Standard Model of Particle Physics*, 2nd ed., Cambridge University Press, 2007, with PDG 2014/2015 constants. eq. (11), with the mixed fields of eqs. (7)–(8) and (12);

import Mathlib
import Definitions.hex_50.hex_9f.Def_StandardModelLagrangian_Weyl
import Definitions.hex_71.hex_0d.Def_StandardModelLagrangian_Data
import Definitions.hex_09.hex_f9.Def_StandardModelLagrangian_Gauge

namespace StandardModelLagrangian

variable (d : SMFieldData) (p : SMParameters)

/-- Eq. (11): the `U(1)` and `SU(2)` gauge kinetic terms rewrite as the free
photon, `Z` and charged-`W` kinetic terms plus higher-order terms. -/
theorem gauge_kinetic_decomposition (x : Spacetime) :
    gaugeKineticBW d p x
      = -1/4 * aTerm d p x - 1/4 * zTerm d p x - 1/2 * wpmTerm d p x
        + higherOrderGauge d p x := by
  sorry

end StandardModelLagrangian
