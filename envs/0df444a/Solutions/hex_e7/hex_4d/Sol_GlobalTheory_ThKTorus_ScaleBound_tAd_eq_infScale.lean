-- Prove2me | solution 1 for GlobalTheory.ThKTorus.ScaleBound.tAd_eq_infScale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:37:02.595912+00:00
-- url     : https://prove2.me/submissions/a29f00b7-c704-4858-88f6-854cfe40afeb

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_ed.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingTrRep
import Definitions.hex_b2.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIntertwinerUniqueScalarStatement
import Definitions.hex_4f.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEigenExtendsContinuousStatement
import Definitions.hex_18.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEigenContinuousInverseStatement
import Definitions.hex_65.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedTensorSchwartzStatement
import Definitions.hex_f3.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerIntertwinerL2ConstantStatement
import Definitions.hex_de.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralInfiniteScalingStatement
import Definitions.hex_e7.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerTransitive
import Definitions.hex_33.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzMemL2
import Definitions.hex_c8.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairFrameBlocksEvaluation
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_56.hex_58.Thm_GlobalTheory_ThetaUnfold_unfold
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
noncomputable section
open GlobalTheory GlobalTheory.ThKTorus GlobalTheory.ThKTorus.ScaleBound
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.ThKTorus.ScaleBound
theorem _root_.solution (s : ℝ) : tAd F s = GlobalTheory.TorusTheta.infScale F s := by
  unfold tAd GlobalTheory.TorusTheta.infScale realAd
  refine Prod.ext ?_ ?_
  · show (1 : InfiniteAdeleRing F) + (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (algebraMap ℝ _ (s - 1)) =
      (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (algebraMap ℝ _ s)
    rw [map_sub, map_sub, map_one, map_one, add_sub_cancel]
  · show (1 : FiniteAdeleRing (𝓞 F) F) + 0 = 1
    exact add_zero 1
end GlobalTheory.ThKTorus.ScaleBound
