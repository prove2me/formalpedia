-- Prove2me | Theorems.hex_35.hex_06.Thm_NullConeJT_jt_symplectic_potential
-- name    : NullConeJT.jt_symplectic_potential
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T06:29:58.533117+00:00
-- url     : https://prove2.me/theorems/35066d3f-71bc-5041-a320-3df63486d111
-- title:
--   JT gravity §2.1 — The bulk symplectic potential from the first-order action
-- statement:
--   In an oriented two-dimensional chart, vary the coframe, spin connection, multipliers, and matter scalar independently by an affine path in field space. At a nondegenerate coframe and with the indicated differentiability, the star in the formula is characterized by the Lorentzian wedge pairing. The derivative of the exact bulk density in Eq. (2.2) equals the bulk field-equation terms plus the exterior derivative of $Y_0\delta e^0+Y_1\delta e^1+\Phi\delta\omega^{01}-(\star\mathrm d\varphi)\delta\varphi$. The calculation is off shell and gives the local one-form in Eq. (2.6).
-- source:
--   Chandrasekaran, arXiv:2611.34924v1, §2.1, Eqs. (2.2) and (2.6). https://arxiv.org/html/2611.34924v1#S2.E6

import Definitions.hex_f5.hex_a5.Def_NullConeJTCoordinateAction
import Definitions.hex_36.hex_cc.Def_NullConeJTSymplecticPotential
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul

open NullConeJT

theorem NullConeJT.jt_symplectic_potential (L : ℝ) (f v : JTChartFields) (p : Point)
    (nondegenerate : wedge (f.e0 p) (f.e1 p) ≠ 0)
    (he0 : DifferentiableAt ℝ f.e0 p) (he1 : DifferentiableAt ℝ f.e1 p)
    (hspin : DifferentiableAt ℝ f.spin p) (hscalar : DifferentiableAt ℝ f.scalar p)
    (hm : ∀ i, DifferentiableAt ℝ (f.multipliers i) p)
    (hv0 : DifferentiableAt ℝ v.e0 p) (hv1 : DifferentiableAt ℝ v.e1 p)
    (hvspin : DifferentiableAt ℝ v.spin p) (hvScalar : DifferentiableAt ℝ v.scalar p)
    (hcurrent : DifferentiableAt ℝ (jtScalarCurrent f) p) :
    (∀ a b : Point,
      let J := wedge (f.e0 p) (f.e1 p)
      wedge a (jtHodgeCovector (f.e0 p) (f.e1 p) b) =
        J * (-(wedge a (f.e1 p) / J * (wedge b (f.e1 p) / J)) +
             wedge (f.e0 p) a / J * (wedge (f.e0 p) b / J))) ∧
    HasDerivAt (fun t => jtBulkDensity L (shiftJTFields f v t) p)
      (jtEulerVariation L f v p + exterior (jtSymplecticPotential f v) p) 0 := by sorry
