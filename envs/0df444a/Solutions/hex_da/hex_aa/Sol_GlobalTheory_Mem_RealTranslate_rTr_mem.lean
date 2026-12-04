-- Prove2me | solution 1 for GlobalTheory.Mem.RealTranslate.rTr_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:48:42.274583+00:00
-- url     : https://prove2.me/submissions/5fffcbf5-fc8f-48ed-b0ed-2722a6ba6891

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_2a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOneP
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Definitions.hex_ac.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommuteGelfandInvariantMatrixUnitsOfGlRel
import Definitions.hex_b4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GelfandInvariantCommRightTranslation
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Theorems.hex_4f.hex_9e.Thm_GlobalTheory_Mem_RealTranslate_adAt_mem
import Theorems.hex_bf.hex_c3.Thm_GlobalTheory_Mem_RealTranslate_oneP_mul
import Theorems.hex_37.hex_ea.Thm_GlobalTheory_Mem_RealTranslate_prod_mul_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.RealTranslate
open GlobalTheory.Mem.AutSpace GlobalTheory.PointAtPlaceHom
variable {D : D7} {θ : InfF D} {V : HSp D}
variable {h : GA D V}
namespace GlobalTheory.Mem.RealTranslate
theorem _root_.solution (hθ : IsInfFam θ) (hh : IsRealPt θ h) {φ : GA D V → ℂ} (hφ : φ ∈ SmFun θ V) :
    rTr V h φ ∈ SmFun θ V := by
  intro k τs Xs hX g
  have := hφ k τs (fun i => adAt θ h (τs i) (Xs i)) (fun i => adAt_mem hh (hX i)) (g * h)
  convert this using 2 with t
  unfold rTr
  rw [mul_assoc, mul_assoc, prod_mul_eq h k _ _ fun i => oneP_mul hθ hh (hX i) (t i)]
end GlobalTheory.Mem.RealTranslate
