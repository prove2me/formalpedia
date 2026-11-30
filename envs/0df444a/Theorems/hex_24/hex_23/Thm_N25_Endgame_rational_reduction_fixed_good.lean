-- Prove2me | Theorems.hex_24.hex_23.Thm_N25_Endgame_rational_reduction_fixed_good
-- name    : N25.Endgame.rational_reduction_fixed_good
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-16T18:57:29.867194+00:00
-- url     : https://prove2.me/theorems/242364b2-2a0a-49e4-8bc3-32fd188fd084
-- title:
--   Rational geometric places reduce to Frobenius-fixed places at $2$ and $3$
-- statement:
--   Let $p$ be prime with $p=2$ or $p=3$, let $D$ be a level-$25$ reduction datum at $p$, and let $P$ be a degree-one geometric place fixed by arithmetic Galois. If $Fr_D$ denotes Frobenius on special-fiber places, then
--
--   $$Fr_D(red_D(P))=red_D(P).$$
--
--   This gives the uniform rational-to-Frobenius-fixed compatibility at both good primes used in the endgame.
-- source:
--   B. Mazur, Modular curves and the Eisenstein ideal, Publ. IHES 47 (1977); Lean formalization of the order-25 case for this mission. Modules in the MazurProof/Keystone/Tate families are adapted from anthropics/fermats-last-theorem (Apache-2.0) via the xiangyazi24/FLT fork.

import Mathlib
import Definitions.hex_b3.hex_34.Def_N25_PointDifference
import Definitions.hex_d8.hex_2d.Def_N25_CuspReduction
import Definitions.hex_11.hex_d6.Def_N25_SelectedCusps
import Definitions.hex_b9.hex_a1.Def_N25_Units
import Definitions.hex_5f.hex_b5.Def_N25_UnitOrders
import Definitions.hex_9f.hex_2a.Def_N25_UnitSeries
import Definitions.hex_e1.hex_84.Def_N25_Endgame
import Theorems.hex_dc.hex_48.Thm_ValuationSubring_exists_isFrobeniusAt_of_liesOverPrime
import Theorems.hex_b7.hex_6d.Thm_ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt
import Theorems.hex_ea.hex_2c.Thm_ModularCurve_transcendental_jqModC
import Definitions.hex_8d.hex_52.Def_ModularCurve_X0ModL
import Theorems.hex_17.hex_78.Thm_ModularCurve_exists_transcendental_finiteDimensional_qExpFunctionFieldC_of_isAlgClosed
import Theorems.hex_79.hex_b9.Thm_ModularCurve_finiteDimensional_and_finrank_adjoin_le_of_eq_coeffMap
import Theorems.hex_e1.hex_ff.Thm_ModularCurve_qExpFrobeniusInputsModL_and_finrankAlong_of_transcendental
import Theorems.hex_e7.hex_ba.Thm_AlgebraicCurve_isCurveOver_of_transcendental_of_perfectField
import Theorems.hex_da.hex_7d.Thm_AlgebraicCurve_essFiniteType_of_transcendental_of_finiteDimensional
import Theorems.hex_51.hex_f0.Thm_AlgebraicCurve_constantsAreBase_of_deg_eq_one
import Theorems.hex_db.hex_ab.Thm_ModularCurve_deg_qInftyPlaceBar
import Theorems.hex_3b.hex_f7.Thm_ModularCurve_order_jqModC
import Definitions.hex_c1.hex_33.Def_N25
import Definitions.hex_21.hex_e2.Def_ModularCurve_JqCoeff
import Theorems.hex_ba.hex_43.Thm_ModularCurve_jqModC_mem_intFormRatiosC
import Theorems.hex_d1.hex_03.Thm_ModularCurve_finrank_adjoin_jqModC_laurentBaseChange_qExpFunctionFieldC_gammaH_eq_index
import Theorems.hex_10.hex_14.Thm_ModularCurve_natCard_fibres_jqModC_eq_natCard_doubleCoset_of_finrank_eq_index
import Theorems.hex_f1.hex_65.Thm_ModularCurve_two_mul_genusFF_add_card_fibres_eq_finrank_add_two_of_gamma1_le
import Theorems.hex_bd.hex_d3.Thm_ModularCurve_genusFF_gammaH_residueField_eq_of_not_dvd
import Theorems.hex_7d.hex_93.Thm_AlgebraicCurve_genus_eq_zero_of_isPrincipal_single_sub_single
import Theorems.hex_84.hex_37.Thm_AlgebraicCurve_hasCanonicalDivisor_of_isCurveOver
import Theorems.hex_2e.hex_b1.Thm_AlgebraicCurve_dCoordGenerates_of_isCurveOver
import Theorems.hex_e4.hex_50.Thm_AlgebraicCurve_functionFieldRiemannRoch_of_isAlgClosed_of_transcendental
import Theorems.hex_35.hex_ea.Thm_AlgebraicCurve_genus_eq_genusFF
import Theorems.hex_78.hex_65.Thm_AlgebraicCurve_stichtenothGenusExists_of_isCurveOver
import Theorems.hex_d4.hex_f0.Thm_AlgebraicCurve_weilDualityAdelic_of_functionFieldRiemannRoch_of_stichtenothGenusExists

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicCurve
open N25
open N25.Endgame

theorem N25.Endgame.rational_reduction_fixed_good
    (p : ℕ) [Fact p.Prime] (hp : p = 2 ∨ p = 3) (D : RedDatum25 p)
    (P : GPlace) (hP : IsRationalGeomPlace P) :
    frobPlace25 D (redPlace25 D P) = redPlace25 D P := by sorry
