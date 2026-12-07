-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.quasiCharConductor_localChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:57.927308+00:00
-- url     : https://prove2.me/submissions/904326d1-e377-4bee-a356-3e863ea95e27

import Mathlib
import Definitions.hex_14.hex_31.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierFinite
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_ea.hex_02.Def_GroundTheory_GlobalFields_Artin_ConductorOneDim
import Definitions.hex_1c.hex_02.Def_GroundTheory_AutomorphicForms_GL2_FiniteAdeleDecomp
import Definitions.hex_1e.hex_f6.Def_GroundTheory_LocalFields_LocalZeta
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Theorems.hex_40.hex_2c.Thm_GroundTheory_Global_HeckeCharacter_unitFiltrationUnits_le_ker_localChar_iff
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
import Theorems.hex_c7.hex_a7.Thm_GroundTheory_Automorphic_GodementSection_continuous_localChar
import Theorems.hex_ee.hex_42.Thm_GroundTheory_LocalField_unitFiltrationUnits_quasiCharConductor_le_ker
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GodementSection.coe_localChar



set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory WithZero
  GroundTheory.LocalField IdeleGroup
open GroundTheory.Automorphic.GodementSection (localChar coe_localChar continuous_localChar)
open scoped NumberField.AdeleRing ENNReal NNReal
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K))
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution :
    quasiCharConductor (localChar χ v) = multiplicity v.asIdeal χ.conductor := by
  apply le_antisymm
  · exact Nat.sInf_le ((χ.unitFiltrationUnits_le_ker_localChar_iff v _).2 le_rfl)
  · exact (χ.unitFiltrationUnits_le_ker_localChar_iff v _).1
      (unitFiltrationUnits_quasiCharConductor_le_ker (continuous_localChar χ v))
end GroundTheory.Global.HeckeCharacter
