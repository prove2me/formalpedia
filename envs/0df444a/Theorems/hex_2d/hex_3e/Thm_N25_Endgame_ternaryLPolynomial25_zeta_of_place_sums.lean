-- Prove2me | Theorems.hex_2d.hex_3e.Thm_N25_Endgame_ternaryLPolynomial25_zeta_of_place_sums
-- name    : N25.Endgame.ternaryLPolynomial25_zeta_of_place_sums
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-16T18:45:29.224627+00:00
-- url     : https://prove2.me/theorems/2d3e23e1-5c15-4a74-b662-d596d3bb67b0
-- title:
--   The first four place sums determine the characteristic-three zeta identity
-- statement:
--   Let $F/𝔽_3$ be the level-$25$ function field, let $N_d$ count degree-$d$ places, and let $A_n$ count effective divisors of degree $n$. If $∑_{d∣m}dN_d=(5,5,20,89)_m$ for $m=1,…,4$, then $$(1-T)(1-3T)∑_{n≥0}A_nT^n=1+T-2T^2-5T^3+T^4-15T^5-18T^6+27T^7+81T^8.$$ This yields the zeta numerator from the place counts.
-- source:
--   B. Mazur, Modular curves and the Eisenstein ideal, Publ. IHES 47 (1977); Lean formalization of the order-25 case for this mission. Modules in the MazurProof/Keystone/Tate families are adapted from anthropics/fermats-last-theorem (Apache-2.0) via the xiangyazi24/FLT fork.

import Mathlib
import Definitions.hex_e2.hex_72.Def_N25_GenusFourNumerator
import Definitions.hex_85.hex_90.Def_N25_CoefficientMap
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
import Theorems.hex_61.hex_46.Thm_ModularCurve_qExpFunctionFieldC_eq_adjoin_image_coeffMap_qExpFunctionFieldC
import Theorems.hex_00.hex_c1.Thm_AlgebraicCurve_genusFF_eq_of_constantFieldExtension_of_finite_of_isAlgClosed
import Theorems.hex_2b.hex_88.Thm_ModularCurve_genusFF_xHFunctionFieldC_eq_genusFF_xHFunctionFieldBar_of_not_dvd
import Definitions.hex_c1.hex_33.Def_N25
import Definitions.hex_21.hex_e2.Def_ModularCurve_JqCoeff
import Theorems.hex_ba.hex_43.Thm_ModularCurve_jqModC_mem_intFormRatiosC
import Theorems.hex_d1.hex_03.Thm_ModularCurve_finrank_adjoin_jqModC_laurentBaseChange_qExpFunctionFieldC_gammaH_eq_index
import Theorems.hex_10.hex_14.Thm_ModularCurve_natCard_fibres_jqModC_eq_natCard_doubleCoset_of_finrank_eq_index
import Theorems.hex_f1.hex_65.Thm_ModularCurve_two_mul_genusFF_add_card_fibres_eq_finrank_add_two_of_gamma1_le
import Theorems.hex_f0.hex_7b.Thm_AlgebraicCurve_card_effectiveDivisors_mul_eq_sum
import Theorems.hex_e7.hex_c0.Thm_AlgebraicCurve_exists_LPolynomial_of_finite

open N25
open N25.Endgame

theorem N25.Endgame.ternaryLPolynomial25_zeta_of_place_sums
    (hN : ∀ n : Fin 4,
      (∑ d ∈ Nat.divisors (n.val + 1), d *
        Nat.card {v : AlgebraicCurve.Place (ZMod 3) (FBase (ZMod 3)) | v.deg = d}) =
          (![5, 5, 20, 89] : Fin 4 → ℕ) n) :
    (1 - PowerSeries.X) * (1 - PowerSeries.C (3 : ℤ) * PowerSeries.X) *
      PowerSeries.mk (fun n : ℕ =>
        (Nat.card {D : AlgebraicCurve.Divisor (ZMod 3) (FBase (ZMod 3)) //
          0 ≤ D ∧ AlgebraicCurve.Divisor.degree D = (n : ℤ)} : ℤ)) =
        (ternaryLPolynomial25 : PowerSeries ℤ) := by sorry
