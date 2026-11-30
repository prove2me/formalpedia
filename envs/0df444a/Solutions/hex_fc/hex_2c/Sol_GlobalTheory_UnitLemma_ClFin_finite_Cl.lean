-- Prove2me | solution 1 for GlobalTheory.UnitLemma.ClFin.finite_Cl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:37:46.084151+00:00
-- url     : https://prove2.me/submissions/4039d150-45be-4047-9f88-b971ab5548d4

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_ad.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteUnitsModSquaresOfUnramifiedQuadraticStatement
import Definitions.hex_e6.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitsModSqFiniteOfFieldsStatement
import Definitions.hex_34.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteSqEqOneOfFiniteAlgebraStatement
import Definitions.hex_2d.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteClassesOfSeparableCharPoly
import Theorems.hex_75.hex_0b.Thm_GlobalTheory_UnitLemma_ClFin_finite_quot
import Theorems.hex_70.hex_21.Thm_GlobalTheory_UnitLemma_ClFin_toCl_surjective
import Theorems.hex_8f.hex_21.Thm_GlobalTheory_T_finite_setOf_sq_eq_one_of_finite_charZero
import Theorems.hex_e6.hex_c0.Thm_GlobalTheory_T_finite_units_mod_sq_of_finite_for_fields
import Theorems.hex_aa.hex_c9.Thm_GlobalTheory_T_finite_units_mod_squares_of_unramifiedQuadratic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.UnitLemma Polynomial
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.ClFin
variable {K : UQ} (B : InvAlg K)
namespace GlobalTheory.UnitLemma.ClFin
theorem _root_.solution (K : UQ) (B : InvAlg K) : Finite B.Cl := by
  have hsq := GlobalTheory.T.finite_units_mod_sq_of_finite_for_fields K.E (GlobalTheory.T.finite_units_mod_squares_of_unramifiedQuadratic K) B.A
  have hmu := GlobalTheory.T.finite_setOf_sq_eq_one_of_finite_charZero K.E B.A
  haveI := finite_quot B hsq hmu
  exact Finite.of_surjective _ (toCl_surjective B)
end GlobalTheory.UnitLemma.ClFin
