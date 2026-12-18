-- Prove2me | Theorems.hex_0c.hex_d4.Thm_GlobalTheory_BdDim_trLe_boundary
-- name    : GlobalTheory.BdDim.trLe_boundary
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:14:08.523337+00:00
-- url     : https://prove2.me/theorems/0cd4cee9-faa5-57b0-acfe-60402012722e
-- title:
--   Bd Dim: tr Le boundary
-- statement:
--   The Bd Dim construction uses the tr Le boundary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamBaseGoodEmbedding.lean#L176-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DeRhamBaseGoodEmbedding.lean#L176-L208

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfRingHom
import Definitions.hex_0f.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHtFunGenericIff
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_11.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOddLevelCover
import Definitions.hex_6f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalizationAwayModel
import Definitions.hex_49.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelFamilyBoundaryPullback
import Definitions.hex_cf.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAbelianLocus
import Definitions.hex_ff.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMulCardPsi
import Definitions.hex_26.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpMapClosedPointOfSurjective
import Definitions.hex_4e.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FinrankHostDivTwo
import Definitions.hex_f6.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPointPrimitiveBundleEqTranslatePpav
import Definitions.hex_8c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeBundleGeneratedOfModelIsoStatement
import Definitions.hex_28.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleOfLocallyAmpleOnAffineCoverStatement
import Definitions.hex_1b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimClosedLeOfTranscendenceBoundStatement
import Definitions.hex_ab.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrDegenerationUniformizationStatement
import Definitions.hex_7b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPelReductionLieMultiplicityStatement
import Definitions.hex_2f.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarizedFibresOfSignatureStatement
import Definitions.hex_58.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgClosedDescentFibreStatement
import Definitions.hex_eb.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianFibreDescendsAlgClosedStatement
import Definitions.hex_01.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianHodgeBundleIsoStatement
import Definitions.hex_7c.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProperSemiabelianModelStatement
import Definitions.hex_89.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteTypeModelSameFibreStatement
import Definitions.hex_f3.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalProperCompactificationStatement
import Definitions.hex_60.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPointOfTrivialO1PullbackStatement
import Definitions.hex_80.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamBaseGoodEmbedding
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_1b.hex_c4.Thm_GlobalTheory_SimilUnit_IsVal_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.BdDim GlobalTheory.SiegelTor GlobalTheory.ZM GlobalTheory.CM GlobalTheory.Models
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.BdDim
open GlobalTheory.CechPic GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.SiegLoc

theorem GlobalTheory.BdDim.trLe_boundary (hE : GlobalTheory.Published.SemiAbelianHomExtension) (hS : GlobalTheory.Published.SiegelToroidalIntegral)
    {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {D : Datum H} {l : Level H}
    {Xo : Moduli D l} {c : Coeff l} (Y : Model Xo c (algebraMap (𝓞 c.F) c.F)) (hr : 1 ≤ D.p + D.q) {g a n : ℕ}
    (hg : IsVB (omega Y.t.G) g) (f : Y.X ⟶ PSpace (𝓞 c.F) n) (hf : f ≫ PSpace.str _ n = Y.s)
    (e : LBIso ((ProjSpace.O1 _ n).pull f) (lbPow (hodge Y.t.G g) a)) (x : Y.X) (hx : x ∉ abLocus Y.t.G) :
    TrLe ((PSpace (𝓞 c.F) n).residueField (f x)) (Module.finrank ℚ E / 2 * (D.p - 1) * (D.q - 1)) := by sorry
