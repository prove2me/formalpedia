-- Prove2me | Theorems.hex_06.hex_95.Thm_GlobalTheory_RatWeilOp_pure_smul
-- name    : GlobalTheory.RatWeilOp.pure_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T00:07:36.009653+00:00
-- url     : https://prove2.me/theorems/06951bcf-a448-5a73-b7e4-ca7de2cb3520
-- title:
--   Rat Weil Op: pure smul
-- statement:
--   The Rat Weil Op construction uses the pure smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticChangeOfGoodModelsIntertwines.lean#L71-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticChangeOfGoodModelsIntertwines.lean#L71-L82

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActFromBlocks
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_b4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasCompactSupportFinprodSchwartzBruhatFiniteAdel
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_11.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzNeZeroAtOrigin
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNonzeroComplementaryAdelicSchwartzFunction
import Definitions.hex_79.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergEigenLatticePointAtPlaceLocalIdentity
import Definitions.hex_d6.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLocalImageLatticeSupportedAtPlace
import Definitions.hex_fe.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorLatticeLocalDarbouxCoordsBounded
import Definitions.hex_3c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergEigenProportionalLocalField
import Definitions.hex_da.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatFiniteAdelesMemSpanRestrictedProduStatement
import Definitions.hex_2c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticGroupGeneratedLeviLowerUnipotentWeylStatement
import Definitions.hex_50.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasRationalWeilOperatorLeviBlockStatement
import Definitions.hex_49.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfSchroedingerTranslatesThetaSumZeroStatement
import Definitions.hex_16.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergLatticeSelfDualEveryFinitePlaceStatement
import Definitions.hex_14.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeInvariantVectorStatement
import Definitions.hex_e2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumEigenvalueThetaIndependentStatement
import Definitions.hex_36.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowerUnipotentHasRationalWeilOperatorQuadraticChStatement
import Definitions.hex_10.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylElementHasRationalWeilOperatorAdelicFourierStatement
import Definitions.hex_d9.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticChangeOfGoodModelsIntertwines
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RatWeilOp
open scoped Matrix GlobalTheory.VacAny
open NumberField IsDedekindDomain Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F : Type} [Field F] [NumberField F]
variable {κ : Type} [Fintype κ]

theorem GlobalTheory.RatWeilOp.pure_smul (f : SInf F κ) {φ : ∀ v : Pl F, (κ → Fv F v) → ℂ} (hφ : IsFam φ) (m : Pl F → ℂ) (h0 : ∀ v, m v ≠ 0)
    (h1 : ∀ᶠ v in cofinite, m v = 1) :
    GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure ((∏ᶠ v, m v) • f) (fun v => (m v)⁻¹ • φ v) = GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f φ := by sorry
