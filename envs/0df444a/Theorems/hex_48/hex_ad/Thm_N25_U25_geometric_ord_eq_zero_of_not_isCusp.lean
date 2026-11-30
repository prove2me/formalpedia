-- Prove2me | Theorems.hex_48.hex_ad.Thm_N25_U25_geometric_ord_eq_zero_of_not_isCusp
-- name    : N25.U25_geometric_ord_eq_zero_of_not_isCusp
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-16T18:52:16.131742+00:00
-- url     : https://prove2.me/theorems/48ad0bf8-ad43-409c-af88-2e41ca7663f2
-- title:
--   Each modular unit has order zero at every geometric noncusp
-- statement:
--   Let $P$ be a geometric place and let $U_i^{geom}$ be the geometric image of the $i$th modular unit. If $P$ is not a cusp for the embedded $j$-map, then $$ord_P(U_i^{geom})=0.$$ Thus the geometric divisor is cuspidal.
-- source:
--   B. Mazur, Modular curves and the Eisenstein ideal, Publ. IHES 47 (1977); Lean formalization of the order-25 case for this mission. Modules in the MazurProof/Keystone/Tate families are adapted from anthropics/fermats-last-theorem (Apache-2.0) via the xiangyazi24/FLT fork.

import Mathlib
import Definitions.hex_b9.hex_a1.Def_N25_Units
import Definitions.hex_e1.hex_84.Def_N25_Endgame
import Definitions.hex_21.hex_e2.Def_ModularCurve_JqCoeff
import Definitions.hex_c1.hex_33.Def_N25
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Theorems.hex_09.hex_6b.Thm_ModularCurve_isCurveOver_and_essFiniteType_laurentBaseChange_xHFunctionField
import Theorems.hex_2a.hex_4e.Thm_ModularCurve_JOneES_exists_transcendental_finiteDimensional_laurentBaseChange
import Theorems.hex_35.hex_92.Thm_AlgebraicCurve_Place_exists_comap_algebraMap_eq_of_constantFieldExtension
import Definitions.hex_9f.hex_2a.Def_N25_UnitSeries
import Definitions.hex_df.hex_67.Def_ModularCurve_LaurentCoeff
import Definitions.hex_24.hex_b0.Def_ModularCurve_ComplexPlaceDictionaryOf
import Definitions.hex_83.hex_3e.Def_N25_UnitAnalytic
import Theorems.hex_08.hex_8c.Thm_ModularCurve_qExpansion_discriminant_eq_map_X_mul_dedekindEtaUnit
import Theorems.hex_18.hex_9c.Thm_ModularCurve_realizeOf_eq_div
import Theorems.hex_8e.hex_86.Thm_ModularCurve_exists_complexPlaceDictionaryOf
import Theorems.hex_fe.hex_bd.Thm_ModularCurve_ComplexPlaceDictionaryOf_exists_pt_eq_of_mem

set_option autoImplicit false
open ModularCurve AlgebraicCurve N25.Endgame
open N25

theorem N25.U25_geometric_ord_eq_zero_of_not_isCusp (i : Fin 5) (P : GPlace)
    (hP : ¬ ModularCurve.IsCusp (emb25 j25) P) :
    P.ord (emb25 (U25 i)) = 0 := by sorry
