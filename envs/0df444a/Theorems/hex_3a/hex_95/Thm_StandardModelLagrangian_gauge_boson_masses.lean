-- Prove2me | Theorems.hex_3a.hex_95.Thm_StandardModelLagrangian_gauge_boson_masses
-- name    : StandardModelLagrangian.gauge_boson_masses
-- status  : Open
-- author  : @LG
-- created : 2026-11-28T13:47:39.805753+00:00
-- url     : https://prove2.me/theorems/3a95c318-9c21-525f-a428-2fad9083c4d1
-- title:
--   Gauge boson mass spectrum (eq. (14)) — goal
-- statement:
--   Eq. (14), the goal theorem: the quadratic boson form $\sum_{\mu\nu}\eta^{\mu\nu}\sum_A \overline{(D_\mu\langle\varphi\rangle_0)_A}(D_\nu\langle\varphi\rangle_0)_A$ read off the Higgs dynamical term $\overline{(D_\mu\varphi)}D^\mu\varphi$ at the unitary-gauge vacuum equals
--
--   $$\Big(\frac{g_2 v}{2}\Big)^{2}\sum_{\mu,\nu}\eta^{\mu\nu} W^+_\mu \overline{W^+_\nu} \;+\; \frac12\Big(\frac{g_2 v}{2\cos\theta_w}\Big)^{2}\sum_{\mu,\nu}\eta^{\mu\nu} Z_\mu Z_\nu,$$
--
--   with no $\sum\eta^{\mu\nu}A_\mu A_\nu$ term. Reading off the coefficients of $W^+_\mu W^{-\mu}$, $Z_\mu Z^\mu$ (and the absence of $A_\mu A^\mu$) gives the gauge boson masses of the Standard Model: $m_A = 0$, $m_W = g_2 v/2 = 80.425(38)\ \text{GeV}$ and $m_Z = g_2 v/(2\cos\theta_w) = 91.1876(21)\ \text{GeV}$ at the PDG values. Hypotheses: $W_\mu$ traceless Hermitian (preamble of eq. (6)) and the coupling relation $g_1\cos\theta_w = g_2\sin\theta_w$ of eq. (10).
-- source:
--   J. Shifflett, *Standard Model Lagrangian (including neutrino mass terms)*, http://einstein-schrodinger.com/Standard_Model.pdf (archived: https://perma.cc/QDL7-VQZZ); extract from W. N. Cottingham, D. A. Greenwood, *An Introduction to the Standard Model of Particle Physics*, 2nd ed., Cambridge University Press, 2007, with PDG 2014/2015 constants. eq. (14), with the standing hypotheses of the eq. (6) preamble and eq. (10);

import Mathlib
import Definitions.hex_50.hex_9f.Def_StandardModelLagrangian_Weyl
import Definitions.hex_71.hex_0d.Def_StandardModelLagrangian_Data
import Definitions.hex_09.hex_f9.Def_StandardModelLagrangian_Gauge
import Definitions.hex_4c.hex_be.Def_StandardModelLagrangian_Covariant

namespace StandardModelLagrangian

/-- The gauge boson masses read off the Higgs dynamical term at the vacuum
(eq. (14)): `m_A = 0`, `m_W = g₂ v / 2 = 80.425(38) GeV` and
`m_Z = g₂ v / (2 cos θ_w) = 91.1876(21) GeV`, in the form of the quadratic
boson terms `(D_μ⟨φ⟩₀)† (D^μ⟨φ⟩₀) = m_W² W⁺_μ W⁻^μ + ½ m_Z² Z_μ Z^μ`, for
traceless Hermitian `W_μ` (eq. (6) preamble) and the coupling relation
`e = g₂ sin θ_w = g₁ cos θ_w` of eq. (10). -/
theorem gauge_boson_masses (d : SMFieldData) (p : SMParameters)
    (htrace : ∀ x : Spacetime, ∀ μ : Fin 4, (d.W x μ).trace = 0)
    (hherm : ∀ x : Spacetime, ∀ μ : Fin 4, Matrix.IsHermitian (d.W x μ))
    (hg : p.g1 * Real.cos p.thetaW = p.g2 * Real.sin p.thetaW)
    (x : Spacetime) :
    massQuadraticHiggs d p x
      = (p.g2 * p.v / 2) ^ 2
          * (∑ μ : Fin 4, ∑ ν : Fin 4, eta μ ν * Wplus d p μ x * star (Wplus d p ν x))
        + (p.g2 * p.v / (2 * Real.cos p.thetaW)) ^ 2 / 2
          * (∑ μ : Fin 4, ∑ ν : Fin 4, eta μ ν * (Zmu d p μ x : ℂ) * (Zmu d p ν x : ℂ)) := by
  sorry

end StandardModelLagrangian
