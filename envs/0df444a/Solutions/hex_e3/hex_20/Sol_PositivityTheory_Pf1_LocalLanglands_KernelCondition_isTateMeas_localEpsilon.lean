-- Prove2me | solution 1 for PositivityTheory.Pf1.LocalLanglands.KernelCondition.isTateMeas_localEpsilon
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:09:56.899477+00:00
-- url     : https://prove2.me/submissions/2f847fb3-dfe8-4fc5-b759-8d2dcb6b0098

import Definitions.hex_b4.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DeligneLocalConstants_6164282d955fb84b
import Definitions.hex_02.hex_94.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PowFamIsDeligneMeas_ee55ad628f123fc7
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_b5.hex_6e.Def_GroundTheory_LocalFields_LocalZetaEpsilon
import Definitions.hex_47.hex_0e.Def_GroundTheory_LocalFields_LocalZetaGauss
import Definitions.hex_6f.hex_46.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalLanglandsExistence_ContinuousOfIsSmoothChar
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cd.hex_fc.Thm_GlobalTheory_LocLanglands_MeasModel_isTateMeas_of_isUnram
import Theorems.hex_f1.hex_db.Thm_GroundTheory_LocalField_localEpsilon_eq_gaussSum
import Theorems.hex_fa.hex_39.Thm_GroundTheory_LocalField_localEpsilon_of_isUnramified
import Theorems.hex_ec.hex_53.Thm_GroundTheory_LocalField_quasiCharConductor_pos
import Theorems.hex_d1.hex_7c.Thm_GroundTheory_LocalField_selfDualMeasure_real_valBall_zero
import Theorems.hex_97.hex_8c.Thm_PositivityTheory_Pf1_LocalLanglands_KernelCondition_G7_continuous_of_isSmoothChar
import Theorems.hex_f7.hex_9f.Thm_PositivityTheory_Pf1_LocalLanglands_KernelCondition_G7_hasConductor
import Theorems.hex_ec.hex_a5.Thm_PositivityTheory_Pf1_LocalLanglands_KernelCondition_G7_hasExponent
import Theorems.hex_e5.hex_34.Thm_PositivityTheory_Pf1_LocalLanglands_KernelCondition_G7_isShellReps
import Theorems.hex_20.hex_6e.Thm_PositivityTheory_Pf1_LocalLanglands_KernelCondition_G7_isUnram_of
import Theorems.hex_cb.hex_36.Thm_PositivityTheory_Pf1_LocalLanglands_KernelCondition_G7_nabs_unif
import Theorems.hex_8c.hex_8f.Thm_PositivityTheory_Pf1_LocalLanglands_KernelCondition_G7_real_factor
import Theorems.hex_13.hex_26.Thm_PositivityTheory_Pf1_LocalLanglands_KernelCondition_G7_shellPt_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.LocalLanglands PositivityTheory.Pf1.LocalLanglands.KernelCondition
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable [MeasurableSpace k] [BorelSpace k]
open ValuativeRel GroundTheory.LocalField PositivityTheory.Pf1.LocalLanglands.KernelCondition.G7

theorem solution (ψ : AddChar k Circle) (hψ : Continuous ψ) (h1 : ψ ≠ 1) (χ : kˣ →* ℂˣ)
    (hχ : IsSmoothChar χ) (t : ℝ) (ht : 0 < t) :
    IsTateMeas ψ t χ (((t / (GroundTheory.LocalField.selfDualMeasure ψ (GroundTheory.LocalField.valBall k 0 : Set k)).toReal : ℝ) : ℂ) *
      GroundTheory.LocalField.localEpsilon χ ψ 0) := by
  classical
  have hχc := continuous_of_isSmoothChar χ hχ
  have hvol : (selfDualMeasure ψ (valBall k 0 : Set k)).toReal =
      (residueCard k : ℝ) ^ ((addCharConductor ψ : ℝ) / 2) := selfDualMeasure_real_valBall_zero ψ
  rw [hvol]
  have hc := hasConductor ψ hψ h1
  by_cases hu : IsUnramifiedChar χ
  · have := GlobalTheory.LocLanglands.MeasModel.isTateMeas_of_isUnram hc (isUnram_of χ hu) t
    convert this using 1
    rw [localEpsilon_of_isUnramified hu, nabs_unif, map_zpow, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val,
      ← zpow_neg]
    have e : (residueCard k : ℂ) ^ ((addCharConductor ψ : ℂ) * (0 - 1 / 2)) =
        (residueCard k : ℂ) ^ (-(addCharConductor ψ : ℂ) / 2) := by congr 1; ring
    rw [e, ← real_factor]
    ring
  · have ha := hasExponent χ hχc
    have ha1 := quasiCharConductor_pos hχc hu
    refine ⟨_, _, _, hc, ha, isShellReps (n := addCharConductor ψ) ha1, ?_⟩
    rw [Finset.sum_image (fun x _ y _ h => shellPt_injective _ _ h), localEpsilon_eq_gaussSum hψ h1 hχc hu 0,
      nabs_unif]
    have e : (residueCard k : ℂ) ^ (((addCharConductor ψ - quasiCharConductor χ : ℤ) : ℂ) * 0 -
        (addCharConductor ψ : ℂ) / 2) = (residueCard k : ℂ) ^ (-(addCharConductor ψ : ℂ) / 2) := by
      congr 1; ring
    rw [e, ← mul_assoc, real_factor, GroundTheory.LocalField.gaussSum]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Units.val_inv_eq_inv_val]
    rfl
