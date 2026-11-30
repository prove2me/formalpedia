-- Prove2me | Theorems.hex_35.hex_f1.Thm_ActuarialValuation_coLower_is_copula
-- name    : ActuarialValuation.coLower_is_copula
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T18:04:33.397399+00:00
-- url     : https://prove2.me/theorems/35f16212-dd3b-4fdb-a679-29d0914afd7b
-- title:
--   Rectangle probability, Fréchet bounds and copula construction: coLower_is_copula
-- statement:
--   Countermonotonic Fréchet lower dependence is a genuine copula. This original derived actuarial relation uses the parameter restrictions, endpoints and units stated in the separate formal theorem or definition.
--
--   Mathematical relation:
--
--   $$
--   \max(0,u+v-1)\le C(u,v)\le\min(u,v)
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 4. Sklar (1959), Fonctions de répartition à n dimensions et leurs marges, Publications de l'Institut de Statistique de l'Université de Paris; actuarial copula dependence in risk, https://www.mdpi.com/1911-8074/12/2/65; dependent insurance exposures, https://doi.org/10.1007/s13385-022-00326-0. Parent topic: Bivariate copula margins, rectangle 2-increasing criterion, Fréchet-Hoeffding bounds, FGM mixtures and insurance tail co-exceedance. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://www.mdpi.com/1911-8074/12/2/65

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_61.hex_b3.Def_actuarial_coLower
import Definitions.hex_d9.hex_9e.Def_actuarial_coIsCopula

namespace ActuarialValuation

theorem coLower_is_copula  : coIsCopula coLower := by sorry

end ActuarialValuation
