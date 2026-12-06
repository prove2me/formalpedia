-- Prove2me | Theorems.hex_04.hex_c9.Thm_UpperTheory_ConvolutionTheory_D_muEx
-- name    : UpperTheory.ConvolutionTheory.D.muEx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T23:43:30.619848+00:00
-- url     : https://prove2.me/theorems/04c9b0e9-0743-5349-b8e6-c13ee835a522
-- title:
--   D: mu Ex
-- statement:
--   The D construction uses the mu Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/HermitianDescent/OffUnitsLeUnitIdl.lean#L357-L401
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/HermitianDescent/OffUnitsLeUnitIdl.lean#L357-L401

import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_05.hex_b3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousAdeleNorm_803c53859f43b0b6
import Definitions.hex_ce.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_AdelicCMFields_UnitaryHeckeCharacterIdele
import Definitions.hex_ca.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BorelCasselman
import Definitions.hex_02.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommGroupDivEqMulDivMulInvDiv
import Definitions.hex_e5.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjQuotNsUnitsEqOneStatement
import Definitions.hex_ec.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmExtensionIdeleConjIdeleMapMaxRealSubfieldStatement
import Definitions.hex_d0.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmExtensionIdeleConjMemFiniteUnitIdelesStatement
import Definitions.hex_32.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOneOfPrincipalUnitIdeleNormOneStatement
import Definitions.hex_05.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsOpenSubgroupAdicUnitsNoRootsOfUnityStatement
import Definitions.hex_21.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemFiniteUnitIdelesOfMapMaxRealSubfieldStatement
import Definitions.hex_ec.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticHeckeCharCMEqIdeleInfiniteSignFiniteTriStatement
import Definitions.hex_64.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharCMEtaLocalEqNegOnePowValInertStatement
import Definitions.hex_d6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOtherSplitPlaceWithDistinctRealPlace
import Definitions.hex_2a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryCharOfOpenSubgroupAndHom
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_42.hex_da.Def_Development_AutomorphicArithmetic_Foundations_Convolution_HermitianDescent_OffUnitsLeUnitIdl
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC Formalism.L2.Host
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory.ConvolutionTheory.D.MultiplierQuotient

theorem UpperTheory.ConvolutionTheory.D.muEx :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E],
    (∀ w : HeightOneSpectrum (𝓞 E), Algebra.IsUnramifiedAt (𝓞 (maximalRealSubfield E)) w.asIdeal) →
    ∀ (S : Set (HeightOneSpectrum (𝓞 E))), S.Finite → ∀ e : InfinitePlace E → ℤ, (∀ v, Odd (e v)) →
    ∃ μ : HChar E, (μ.IsUnitary ∧ (∀ x, μ.1 (GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele.ideleMap (maximalRealSubfield E) E x) = (GlobalTheory.GalOfCusp.quadChar E).1 x) ∧
      (∀ w : HeightOneSpectrum (𝓞 E), ¬ IsSplitAt w → μ.loc w = GlobalTheory.SmGL.unrChar (w.adicCompletion E) (-1)) ∧ (∀ v, Odd (e v)) ∧
      ∀ z : (Cinf E)ˣ, (chiInf μ z : ℂ) = ∏ v, (z.1 v / (‖z.1 v‖ : ℂ)) ^ e v) ∧ ∀ w ∈ S, μ.UnrAt w := by sorry
