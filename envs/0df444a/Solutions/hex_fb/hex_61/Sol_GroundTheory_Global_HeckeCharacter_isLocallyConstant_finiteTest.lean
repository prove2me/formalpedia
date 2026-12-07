-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.isLocallyConstant_finiteTest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:03:08.737245+00:00
-- url     : https://prove2.me/submissions/53c16d4a-0635-449f-9cd9-d7e162e1b368

import Mathlib
import Definitions.hex_14.hex_31.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsFourierFinite
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_ea.hex_02.Def_GroundTheory_GlobalFields_Artin_ConductorOneDim
import Definitions.hex_1c.hex_02.Def_GroundTheory_AutomorphicForms_GL2_FiniteAdeleDecomp
import Definitions.hex_1e.hex_f6.Def_GroundTheory_LocalFields_LocalZeta
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Theorems.hex_ea.hex_81.Thm_GroundTheory_Global_mem_valBall_iff_valued
import Theorems.hex_a5.hex_7c.Thm_GroundTheory_Automorphic_GodementSection_coe_localChar
import Theorems.hex_c7.hex_a7.Thm_GroundTheory_Automorphic_GodementSection_continuous_localChar
import Theorems.hex_95.hex_9b.Thm_GroundTheory_Global_HeckeCharacter_finiteTest_add
import Theorems.hex_01.hex_30.Thm_GroundTheory_LocalField_isOpen_valBall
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
theorem _root_.solution : IsLocallyConstant (χ.finiteTest v) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x₀ ↦ ?_
  set m : ℤ := (multiplicity v.asIdeal χ.conductor : ℤ)
  have hW : {x : v.adicCompletion K | x - x₀ ∈ valBall (v.adicCompletion K) m} ∈ nhds x₀ :=
    ((isOpen_valBall m).preimage (continuous_id.sub continuous_const)).mem_nhds
      (show x₀ - x₀ ∈ valBall (v.adicCompletion K) m by rw [sub_self]; exact zero_mem _)
  filter_upwards [hW] with x hx
  have := χ.finiteTest_add x₀ (h := x - x₀) ((mem_valBall_iff_valued).1 hx)
  rwa [add_sub_cancel] at this
end GroundTheory.Global.HeckeCharacter
