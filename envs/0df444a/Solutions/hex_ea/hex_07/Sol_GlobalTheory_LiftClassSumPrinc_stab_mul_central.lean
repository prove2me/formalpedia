-- Prove2me | solution 1 for GlobalTheory.LiftClassSumPrinc.stab_mul_central
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:40:11.63586+00:00
-- url     : https://prove2.me/submissions/b684dc3d-190e-4ab9-af64-bf7ec5539ee5

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaTranslateRangeGap
import Definitions.hex_49.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThFEqIntegral
import Definitions.hex_c5.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelLiftIsLiftPrincipalLevelDatumRealisation
import Definitions.hex_47.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftEqClassSumThetaKernelsLowestKType
import Definitions.hex_6c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlatVectorEqUnitMulCentralTranslateLiftVectorStatement
import Definitions.hex_c5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlatVecExistsUnique
import Definitions.hex_f7.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsClassSystem
import Definitions.hex_0c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompAtMtOfMemGfC
import Definitions.hex_9e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaVectorTorusAction
import Definitions.hex_87.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaLiftEqMultiplePrincipalLevelClassSum
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_af.hex_e4.Thm_Formalism_L2_SG_PoincareSeriesSquareIntegrable_mem_stab
import Theorems.hex_e6.hex_14.Thm_Formalism_LT_LTL_stab
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_5e.hex_c7.Thm_GlobalTheory_ParabVirt_mem_stab
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw GlobalTheory.LiftLeaf
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx V0 Fm0 FullRk SgJ BasisOf)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1600000
noncomputable section
open GlobalTheory GlobalTheory.LiftClassSumPrinc
namespace GlobalTheory.LiftClassSumPrinc
theorem _root_.solution {G Γ : Type} [Group G] [Group Γ] (ι : Γ →* G) (J : Subgroup G) (y : G) {z : G}
    (hz : z ∈ Subgroup.center G) : Bridge.stab ι J (y * z) = Bridge.stab ι J y := by
  have hc : ∀ a : G, a * z = z * a := fun a => ((Subgroup.mem_center_iff.1 hz) a)
  ext γ
  rw [Bridge.mem_stab, Bridge.mem_stab]
  have e : (y * z)⁻¹ * ι γ * (y * z) = y⁻¹ * ι γ * y :=
    calc (y * z)⁻¹ * ι γ * (y * z) = z⁻¹ * ((y⁻¹ * ι γ * y) * z) := by group
      _ = z⁻¹ * (z * (y⁻¹ * ι γ * y)) := by rw [hc (y⁻¹ * ι γ * y)]
      _ = y⁻¹ * ι γ * y := by group
  rw [e]
end GlobalTheory.LiftClassSumPrinc
