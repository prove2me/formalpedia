-- Prove2me | Theorems.hex_35.hex_08.Thm_N25_cuspArithmeticCensus_of_degree_bounds
-- name    : N25.cuspArithmeticCensus_of_degree_bounds
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-16T18:56:26.048615+00:00
-- url     : https://prove2.me/theorems/35088fef-d0f5-433b-a7ef-9379bfbce2b2
-- title:
--   Degree bounds determine the complete cusp census
-- statement:
--   Let $Q_4,Q_5$ be rational cusps of the level-$25$ curve with $\operatorname{ord}_{Q_4}(j_{25})=-5$ and $\operatorname{ord}_{Q_5}(j_{25})=-25$, and assume $\deg Q_4\ge4$ and $\deg Q_5\ge5$. Then there are exactly fourteen geometric cusps; the seven rational cusps can be enumerated with degree sequence $(1,1,1,1,1,4,5)$; moreover $\deg Q_4=4$, $\deg Q_5=5$, and every rational cusp is one of the five selected cusps or is $Q_4$ or $Q_5$:
--
--   $$\operatorname{Cusps}_{\mathbb Q}=\{p_0^{\mathbb Q},\ldots,p_4^{\mathbb Q},Q_4,Q_5\},\qquad(\deg Q_4,\deg Q_5)=(4,5).$$
--
--   This turns the two lower bounds into the exact closed-cusp decomposition.
-- source:
--   B. Mazur, Modular curves and the Eisenstein ideal, Publ. IHES 47 (1977); Lean formalization of the order-25 case for this mission. Modules in the MazurProof/Keystone/Tate families are adapted from anthropics/fermats-last-theorem (Apache-2.0) via the xiangyazi24/FLT fork.

import Mathlib
import Definitions.hex_11.hex_d6.Def_N25_SelectedCusps
import Definitions.hex_e1.hex_84.Def_N25_Endgame
import Definitions.hex_ec.hex_76.Def_AlgebraicCurve_ConstantFieldPullback
import Definitions.hex_16.hex_da.Def_FieldTheory_RatAlgClosureGalois
import Definitions.hex_74.hex_45.Def_ModularCurve_GeometricBaseChange
import Theorems.hex_9f.hex_bf.Thm_ModularCurve_ord_qInftyPlaceBar
import Theorems.hex_f0.hex_dd.Thm_AlgebraicCurve_Place_ord_eq_zero_of_isAlgebraic
import Theorems.hex_0f.hex_6e.Thm_AlgebraicCurve_Place_exists_forgetConstants_restrict_eq_of_isConstantFieldExtension
import Definitions.hex_c1.hex_33.Def_N25
import Definitions.hex_21.hex_e2.Def_ModularCurve_JqCoeff
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_07.hex_39.Def_AlgebraicCurve_RatFuncPlaces
import Theorems.hex_09.hex_6b.Thm_ModularCurve_isCurveOver_and_essFiniteType_laurentBaseChange_xHFunctionField
import Theorems.hex_2a.hex_4e.Thm_ModularCurve_JOneES_exists_transcendental_finiteDimensional_laurentBaseChange
import Theorems.hex_35.hex_92.Thm_AlgebraicCurve_Place_exists_comap_algebraMap_eq_of_constantFieldExtension
import Theorems.hex_ba.hex_43.Thm_ModularCurve_jqModC_mem_intFormRatiosC
import Theorems.hex_08.hex_a0.Thm_ModularCurve_transcendental_and_finiteDimensional_adjoin_laurentBaseChange_qExpFunctionFieldC_of_coe_eq_jqModC
import Theorems.hex_d1.hex_03.Thm_ModularCurve_finrank_adjoin_jqModC_laurentBaseChange_qExpFunctionFieldC_gammaH_eq_index
import Theorems.hex_10.hex_14.Thm_ModularCurve_natCard_fibres_jqModC_eq_natCard_doubleCoset_of_finrank_eq_index
import Theorems.hex_a9.hex_3a.Thm_AlgebraicCurve_finrank_le_and_natCard_places_le_of_constantFieldExtension_adjoin
import Definitions.hex_83.hex_3e.Def_N25_UnitAnalytic
import Theorems.hex_e1.hex_e4.Thm_ModularCurve_JOneES_exists_transcendental_finiteDimensional_qExpFunctionFieldC
import Theorems.hex_e7.hex_ba.Thm_AlgebraicCurve_isCurveOver_of_transcendental_of_perfectField
import Theorems.hex_da.hex_7d.Thm_AlgebraicCurve_essFiniteType_of_transcendental_of_finiteDimensional
import Theorems.hex_70.hex_42.Thm_AlgebraicCurve_Place_sum_deg_fiberConstants_eq_deg_of_isCurveOver
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup

set_option autoImplicit false
open AlgebraicCurve ModularCurve
open scoped MatrixGroups
open N25
open N25.Endgame

theorem N25.cuspArithmeticCensus_of_degree_bounds
    (Q₄ Q₅ : QPlace) (hc₄ : IsCusp j25 Q₄) (hc₅ : IsCusp j25 Q₅)
    (ho₄ : Q₄.ord j25 = -5) (ho₅ : Q₅.ord j25 = -25)
    (hd₄ : 4 ≤ Q₄.deg) (hd₅ : 5 ≤ Q₅.deg) :
    Nat.card {P : GPlace // IsCusp (emb25 j25) P} = 14 ∧
      (∃ e : Fin 7 ≃ {Q : QPlace // IsCusp j25 Q},
        ∀ i, (e i).1.deg = (![1,1,1,1,1,4,5] i : ℕ)) ∧
      Q₄.deg = 4 ∧ Q₅.deg = 5 ∧
      ∀ Q : QPlace, IsCusp j25 Q ↔
        (∃ i : Fin 5, Q = pQ25 i) ∨ Q = Q₄ ∨ Q = Q₅ := by sorry
