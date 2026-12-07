-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelberg.Trilinear.chF_unit_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T12:01:34.323117+00:00
-- url     : https://prove2.me/submissions/3b0c33b7-48df-4c8e-b53c-d725f8a4d08a

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_4a.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergSixthOfEarlier
import Theorems.hex_6b.hex_99.Thm_GroundTheory_Automorphic_GodementSectionLocal_isClopen_box
import Theorems.hex_1b.hex_07.Thm_GroundTheory_Automorphic_GodementSectionLocal_isCompact_box
import Theorems.hex_bc.hex_cb.Thm_GroundTheory_Automorphic_GodementSectionLocal_localZeta_mul_right
import Theorems.hex_43.hex_2e.Thm_GroundTheory_Automorphic_GodementSectionLocal_mem_box
import Theorems.hex_e5.hex_da.Thm_GroundTheory_Automorphic_GodementSectionLocal_modPow_add
import Theorems.hex_cd.hex_a8.Thm_GroundTheory_Automorphic_GodementSectionLocal_modPow_mul
import Theorems.hex_f9.hex_06.Thm_GroundTheory_Automorphic_GodementSectionLocal_vecMul_zero_cons
import Theorems.hex_65.hex_5c.Thm_GroundTheory_Automorphic_Measures_isCompact_box
import Theorems.hex_54.hex_e2.Thm_GroundTheory_Automorphic_Measures_mem_box

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL mem_integralGL_iff)
open GroundTheory.Automorphic.GodementSectionLocal (box mem_box isCompact_box isClopen_box modPow modPow_mul modPow_add schwartzBruhat2 slice localSection localZeta_mul_right vecMul_zero_cons)
open scoped ValuativeRel ENNReal ComplexConjugate
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg GlobalTheory.CompanionTheory.RankinSelberg.Trilinear
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
theorem solution (c : Fˣ →* ℂˣ) (s : ℂ) (u : Fˣ) (x : F) :
    chF c s ((u : F) * x) = ((c u : ℂˣ) : ℂ) * mp u s * chF c s x := by 
  by_cases hx : x = 0
  · simp [chF, hx]
  · have hux : (u : F) * x ≠ 0 := mul_ne_zero u.ne_zero hx
    have hu : Units.mk0 ((u : F) * x) hux = u * Units.mk0 x hx := by ext; simp
    simp only [chF, hx, hux, dif_neg, not_false_eq_true, hu, map_mul, Units.val_mul, mp,
      Units.val_mk0, modulus_mul, NNReal.coe_mul, Complex.ofReal_mul]
    rw [Complex.mul_cpow_ofReal_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)]
    ring
