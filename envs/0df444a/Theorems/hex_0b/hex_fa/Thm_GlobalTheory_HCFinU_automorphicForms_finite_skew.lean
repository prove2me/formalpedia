-- Prove2me | Theorems.hex_0b.hex_fa.Thm_GlobalTheory_HCFinU_automorphicForms_finite_skew
-- name    : GlobalTheory.HCFinU.automorphicForms_finite_skew
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:08:30.216015+00:00
-- url     : https://prove2.me/theorems/0bfa66dc-746f-5ccd-8dd3-07ac23f30e6c
-- title:
--   HCFin U: automorphic Forms finite skew
-- statement:
--   The HCFin U construction uses the automorphic Forms finite skew property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimKStableContinuousInvariant.lean#L26-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimKStableContinuousInvariant.lean#L26-L109

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Definitions.hex_25.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_AdelicIsomorphismStatement
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_e6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BridgeSIsBridge
import Definitions.hex_65.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmDataFromUnramifiedInvolutionStatement
import Definitions.hex_82.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianFormIntegralLatticeExistsStatement
import Definitions.hex_91.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianRealPlaceSignatureNormalStatement
import Definitions.hex_0f.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmLatticeSelfDualHermitianExistsStatement
import Definitions.hex_61.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteLevelMatrixEntryIntegralityStatement
import Definitions.hex_1c.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimTranslationRepUnitaryModelStatement
import Definitions.hex_83.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanMaximalCompactIsCompactStatement
import Definitions.hex_f9.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothModerateGrowthArchimedeanRestriction
import Definitions.hex_92.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CenterActionIterateMatchesDifferentialStatement
import Definitions.hex_16.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimKStableContinuousInvariant
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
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
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThetaCplV
open Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HCFinU

theorem GlobalTheory.HCFinU.automorphicForms_finite_skew : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (hσ : ∀ x, σ (σ x) = x) (B : Base F E) (d r s : ℕ) (W : Spc F E d), B.IsGood σ → W.IsSkew σ B r s → Even d → ∀ (c : E) (hc : c ≠ 0), σ c = -c → ∀ T : Submodule ℂ (UA σ W.J → ℂ), FiniteDimensional ℂ T → (∀ t ∈ T, Continuous t) → (∀ k, ∀ t ∈ T, rt (Subgroup.closure (KInf σ W B.emb)) k t ∈ T) → ∀ U : Subgroup (UA σ W.J), IsOpen (U : Set (UA σ W.J)) → ∀ A : Set (UA σ W.J → ℂ), A ⊆ typeSet (rt (Subgroup.closure (KInf σ W B.emb))) ⊤ T → (∀ φ ∈ A, IsSmoothModerate σ (c • W.J.map σ) (fun x => φ ((toGAd hσ W.J hc).symm x))) → (∀ φ ∈ A, ∀ k ∈ U, k ∈ finU σ W.J → ∀ x, φ (x * k) = φ x) → (∀ z, IsCentral σ (c • W.J.map σ) z → ∃ (N : ℕ) (b : Fin N → ℂ), ∀ φ ∈ A, (dop z)^[N] (fun x => φ ((toGAd hσ W.J hc).symm x)) = ∑ i : Fin N, b i • (dop z)^[i.val] (fun x => φ ((toGAd hσ W.J hc).symm x))) → FiniteDimensional ℂ (Submodule.span ℂ A) := by sorry
