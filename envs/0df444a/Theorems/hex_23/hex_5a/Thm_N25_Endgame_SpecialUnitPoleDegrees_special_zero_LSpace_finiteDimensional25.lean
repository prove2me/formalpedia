-- Prove2me | Theorems.hex_23.hex_5a.Thm_N25_Endgame_SpecialUnitPoleDegrees_special_zero_LSpace_finiteDimensional25
-- name    : N25.Endgame.SpecialUnitPoleDegrees.special_zero_LSpace_finiteDimensional25
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-16T18:55:44.14695+00:00
-- url     : https://prove2.me/theorems/235aab77-482a-4274-a9da-3b8cdbe9cdf5
-- title:
--   The zero-divisor Riemann–Roch space is finite-dimensional
-- statement:
--   Let $p$ be prime, let $R$ be a level-$25$ reduction datum at $p$, let $κ=κ(R.A)$ be its residue field, let $F=F_{special}(R.A)$ be the special function field, and let $L_F(0)$ be the Riemann–Roch space of functions without poles. Then
--
--   $$dim_κ L_F(0)<∞.$$
--
--   This provides the constant-space finiteness required by the pole-degree formula.
-- source:
--   B. Mazur, Modular curves and the Eisenstein ideal, Publ. IHES 47 (1977); Lean formalization of the order-25 case for this mission. Modules in the MazurProof/Keystone/Tate families are adapted from anthropics/fermats-last-theorem (Apache-2.0) via the xiangyazi24/FLT fork.

import Mathlib
import Definitions.hex_b9.hex_a1.Def_N25_Units
import Definitions.hex_11.hex_d6.Def_N25_SelectedCusps
import Definitions.hex_5f.hex_b5.Def_N25_UnitOrders
import Definitions.hex_e1.hex_84.Def_N25_Endgame
import Theorems.hex_ea.hex_2c.Thm_ModularCurve_transcendental_jqModC
import Definitions.hex_8d.hex_52.Def_ModularCurve_X0ModL
import Theorems.hex_17.hex_78.Thm_ModularCurve_exists_transcendental_finiteDimensional_qExpFunctionFieldC_of_isAlgClosed
import Theorems.hex_79.hex_b9.Thm_ModularCurve_finiteDimensional_and_finrank_adjoin_le_of_eq_coeffMap
import Theorems.hex_e7.hex_ba.Thm_AlgebraicCurve_isCurveOver_of_transcendental_of_perfectField
import Theorems.hex_da.hex_7d.Thm_AlgebraicCurve_essFiniteType_of_transcendental_of_finiteDimensional
import Theorems.hex_51.hex_f0.Thm_AlgebraicCurve_constantsAreBase_of_deg_eq_one
import Theorems.hex_db.hex_ab.Thm_ModularCurve_deg_qInftyPlaceBar
import Theorems.hex_3b.hex_f7.Thm_ModularCurve_order_jqModC
import Theorems.hex_5d.hex_81.Thm_AlgebraicCurve_Place_transcendental_of_ord_ne_zero
import Theorems.hex_57.hex_d2.Thm_AlgebraicCurve_Divisor_degree_eq_finrank_adjoin_of_eq_max_neg_ord
import Theorems.hex_dd.hex_a9.Thm_AlgebraicCurve_IsCurveOver_finiteDimensional_adjoin_simple_of_transcendental_of_essFiniteType

set_option autoImplicit false
open AlgebraicCurve N25.Endgame
open N25
open N25.Endgame
open N25
variable {p : ℕ} [Fact p.Prime] (hp : p = 2 ∨ p = 3) (R : RedDatum25 p)
include hp
omit hp

theorem N25.Endgame.SpecialUnitPoleDegrees.special_zero_LSpace_finiteDimensional25 :
    FiniteDimensional (κ R.A) (LSpace (0 : Divisor (κ R.A) (FSpecial R.A))) := by sorry
