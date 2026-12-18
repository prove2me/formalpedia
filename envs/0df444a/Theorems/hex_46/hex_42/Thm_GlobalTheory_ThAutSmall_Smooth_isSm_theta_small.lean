-- Prove2me | Theorems.hex_46.hex_42.Thm_GlobalTheory_ThAutSmall_Smooth_isSm_theta_small
-- name    : GlobalTheory.ThAutSmall.Smooth.isSm_theta_small
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:35:34.246683+00:00
-- url     : https://prove2.me/theorems/4642b540-a277-5ca7-9d12-d7419b3ec7cf
-- title:
--   Smooth: is Sm theta small
-- statement:
--   The Smooth construction uses the is Sm theta small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialThetaKernelSmooth.lean#L43-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialThetaKernelSmooth.lean#L43-L171

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_c7.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialThetaKernelContinuousStatement
import Definitions.hex_8f.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotIsConstTerm
import Definitions.hex_b4.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeApproximationUpwardIdeleStatement
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchEmbeddingConjByAdelicStatement
import Definitions.hex_26.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineContinuousStatement
import Definitions.hex_4e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOfPartialDerivativeClosureStatement
import Definitions.hex_fb.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ListProdUpdateConjugateStatement
import Definitions.hex_56.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftRealLineDerivative
import Definitions.hex_dc.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolMatchIff
import Definitions.hex_a4.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelDecay
import Definitions.hex_3c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDifferentialOperatorInfinitePlaceStatement
import Definitions.hex_37.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialThetaKernelSmooth
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.ThAutSmall GlobalTheory.ThAutSmall.Smooth
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem GlobalTheory.ThAutSmall.Smooth.isSm_theta_small : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (hσ : ∀ x, σ (σ x) = x) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), GlobalTheory.ThK.KP → IsTriple B G X om om' →
    ∀ (c : E) (hc : c ≠ 0), σ c = -c → ∀ Φ ∈ GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁,
      IsSm σ (c • G.W.J.map σ) (fun x => G.M'.I om' Φ ((toGAd hσ G.W.J hc).symm x)) := by sorry
