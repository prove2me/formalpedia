-- Prove2me | Theorems.hex_31.hex_21.Thm_GlobalTheory_LevCmp_pack_pow
-- name    : GlobalTheory.LevCmp.pack_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T18:52:44.415265+00:00
-- url     : https://prove2.me/theorems/3121511a-f936-532e-a2f5-794742120d61
-- title:
--   Lev Cmp: pack pow
-- statement:
--   The Lev Cmp construction uses the pack pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StatementCOfCasselmanWallach.lean#L182-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StatementCOfCasselmanWallach.lean#L182-L196

import Mathlib
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_6b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsHecke
import Definitions.hex_27.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChoiceSideOfTwistedStatement
import Definitions.hex_60.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceHeckeOperatorScalarOnSpherical
import Definitions.hex_6e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupTiedOfMuIsW
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_b8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemParahoricOfScalarActionOnRamifiedParahoricForStatement
import Definitions.hex_90.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceEqOfAutomorphismMapsParahoricStatement
import Definitions.hex_af.hex_45.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdditiveCharacterEqOfCommonUnipotentLevelEigenveStatement
import Definitions.hex_56.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterSplitPlaceComponentUniqueStatement
import Definitions.hex_1e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProductLevelEqOfLocalAgreementStatement
import Definitions.hex_be.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpperParahoricLowerDetUnitAndSuperdiagIntegralStatement
import Definitions.hex_96.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsClassTrivialStabiliserAtTypePlaceStatement
import Definitions.hex_88.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAlgebraicModularFormOfTrivialStabiliStatement
import Definitions.hex_c7.hex_80.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpectedShapeLevelIntegralAndUnipotentAtTypePlacStatement
import Definitions.hex_00.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypePlacesUnionRamifiedPlacesFiniteStatement
import Definitions.hex_ca.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalUnitCharacterNontrivialStatement
import Definitions.hex_c6.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankAlgebraicModularFormsComplexificationStatement
import Definitions.hex_4f.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProductLevelDefiniteFormsRealisationAtTwistStatement
import Definitions.hex_0a.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodPlacesAllStatesStatement
import Definitions.hex_1c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BadPlacesSubOfAdmissibleTwistStatement
import Definitions.hex_1f.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SideReadHeckeOfAdmissibleTwistStatement
import Definitions.hex_77.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceOfAdmissibleTwistStatement
import Definitions.hex_ea.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JointEtaOfAdmissibleTwistStatement
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellWeightOfAdmissibleTwistStatement
import Definitions.hex_76.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistConductorsAvoidExcludedPrimesStatement
import Definitions.hex_13.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGaloisCharacterOfFiniteOrderHeckeCharacterStatement
import Definitions.hex_4f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisCharacterAntiRamifiedExactlyStatement
import Definitions.hex_6c.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRingClassGroupDescentOfCoeffFieldTwistStatement
import Definitions.hex_ec.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingClassGroupDescentsDifferByPowerPrimeToLStatement
import Definitions.hex_c4.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistReadingInducesSideEmbeddingFixedFieldStatement
import Definitions.hex_bd.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsComplexEmbeddingReadingFractionRingOverCoeStatement
import Definitions.hex_a2.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StatementCOfCasselmanWallach
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_0a.hex_59.Thm_GlobalTheory_LevelPlaces_places
import Theorems.hex_3a.hex_7a.Thm_GlobalTheory_PartDims_places
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
open Formalism.AUTREP (GAf)
open Neutral.B1 (Ideles)
open GlobalTheory.HeckeGal (Gab IsGlobalArtin)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open GlobalTheory.LevCmp
open GlobalTheory.TwistChoice (Reading ReadsAt)
noncomputable section
open GlobalTheory GlobalTheory.LevCmp
variable {D : D7}

theorem GlobalTheory.LevCmp.pack_pow {i i' : D.ntw.Tw} {k k' : ℕ} {b b' : Bool} {v v' : D.what₂.places.Pl} (ρ : Reading i k b v) (ρ' : Reading i' k' b' v')
    {Q Q' : Finset (PlE D.host)} {ψ : D.ntw.RCG i Q →* (D.ntw.Ok i k)ˣ} {ψ' : D.ntw.RCG i' Q' →* (D.ntw.Ok i' k')ˣ}
    {ψ₀ ψ₀' : G D.host.E D.nd.Om →* (D.what₂.LL)ˣ} (h1 : i' = i) (h2 : Q' = Q) (h3 : k' = k) (h4 : ψ₀' = ψ₀)
    (hz : ∃ z : D.what₂.LL, IsPrimitiveRoot z (D.ntw.l i ^ k)) (ho : ∀ g, ψ₀ g ^ (D.ntw.l i ^ k) = 1) (hp : ρ.Pulls ψ ψ₀)
    (hp' : ρ'.Pulls ψ' ψ₀') :
    ∃ a : ℤ, Nat.Coprime a.natAbs (D.ntw.l i) ∧ twPack D i' b' Q' k' ψ' = GlobalTheory.HeightCounting.twPackPow D a (twPack D i b Q k ψ) := by sorry
