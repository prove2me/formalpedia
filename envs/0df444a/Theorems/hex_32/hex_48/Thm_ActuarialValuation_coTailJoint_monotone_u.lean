-- Prove2me | Theorems.hex_32.hex_48.Thm_ActuarialValuation_coTailJoint_monotone_u
-- name    : ActuarialValuation.coTailJoint_monotone_u
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T18:07:51.765559+00:00
-- url     : https://prove2.me/theorems/324876f2-74ee-4255-b6fc-1e239ff45742
-- title:
--   Independent and dependent upper-tail co-exceedance: coTailJoint_monotone_u
-- statement:
--   Joint loss exceedance falls with a higher first capital threshold. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   \Pr(U>u,V>v)=1-u-v+C(u,v)
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 4. Sklar (1959), Fonctions de répartition à n dimensions et leurs marges, Publications de l'Institut de Statistique de l'Université de Paris; actuarial copula dependence in risk, https://www.mdpi.com/1911-8074/12/2/65; dependent insurance exposures, https://doi.org/10.1007/s13385-022-00326-0. Parent topic: Bivariate copula margins, rectangle 2-increasing criterion, Fréchet-Hoeffding bounds, FGM mixtures and insurance tail co-exceedance. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.mdpi.com/1911-8074/12/2/65

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_d9.hex_9e.Def_actuarial_coIsCopula
import Definitions.hex_16.hex_99.Def_actuarial_coTailJoint

namespace ActuarialValuation

theorem coTailJoint_monotone_u (C : ℝ → ℝ → ℝ) (hc : coIsCopula C) (u1 u2 v : ℝ) (hu1 : 0≤u1) (hu : u1≤u2) (hu2 : u2≤1) (hv : 0≤v) (hV : v≤1) : coTailJoint C u2 v≤coTailJoint C u1 v := by sorry

end ActuarialValuation
