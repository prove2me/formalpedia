-- Prove2me | Theorems.hex_33.hex_12.Thm_GlobalTheory_DownLift_GenSplit_shape_of_forms
-- name    : GlobalTheory.DownLift.GenSplit.shape_of_forms
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:24:07.823232+00:00
-- url     : https://prove2.me/theorems/3312643e-4077-59cf-bf10-06e64ce0e618
-- title:
--   Gen Split: shape of forms
-- statement:
--   The Gen Split construction uses the shape of forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalGenerationThetaFunAtTypePrime.lean#L246-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalGenerationThetaFunAtTypePrime.lean#L246-L262

import Mathlib
import Definitions.hex_2a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankWeightComponentEq
import Definitions.hex_39.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParahoricSchwartzVanishOffTranslates
import Definitions.hex_b0.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteClassesModUniformizerPowMatricesStatement
import Definitions.hex_6a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CongruenceInvariantConstOnFrameTranslateStatement
import Definitions.hex_77.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameTranslateLatticeCosetSubsetStatement
import Definitions.hex_36.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCosetTranslateMemOfCoverStatement
import Definitions.hex_d7.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceAdjointMatrixIsCoordinateEquivariant
import Definitions.hex_d8.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitIdempotentPrimeProjectionCorrespondence
import Definitions.hex_7a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DegreeOnePrimeReductionSplitPlaceDictionary
import Definitions.hex_e1.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceWeilRepLatticeVacuumCharacter
import Definitions.hex_df.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameAtOfUnrAt
import Definitions.hex_12.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrameStatement
import Definitions.hex_a4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelCharactersRamificationLevelPlaces
import Definitions.hex_0b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaFunctionZeroOfInvariantFunctionals
import Definitions.hex_52.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PostOnGaLMemGoodPart
import Definitions.hex_ce.hex_b6.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_GlintPrincRelIndexNeZero
import Definitions.hex_37.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaFunctionLevelAndSchrodingerBoundedSupportStatement
import Definitions.hex_63.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSeparatingCharacterConjugateHalfSplitStatement
import Definitions.hex_77.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteFourierExpansionConjugateHalfSplitPlaceStatement
import Definitions.hex_52.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSupportedAtSplitPlaceUnitaryMatrixEqStatement
import Definitions.hex_ce.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceUnitaryIntegralMatrixKeepsLatticeStatement
import Definitions.hex_10.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchrodingerFunctionInvariantTypePrimeStatement
import Definitions.hex_ce.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchrodingerHyperplaneAveragesVanishStatement
import Definitions.hex_15.hex_97.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CmPlaceOperatorPreservesTypeAveragesShapeStatement
import Definitions.hex_1b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeisenbergRelationsExtendToPlaceCommonEigenStatement
import Definitions.hex_73.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TypePrimeFixedThetaVectorSchrodingerIndicatorStatement
import Definitions.hex_31.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGenerationThetaFunAtTypePrime
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
open GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting (FinPl idem SplitProj IsIdemOf IsProjAt adjCo grpCo frCo)
open GlobalTheory.DownLift.GenSplit
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.GenSplit
open GlobalTheory.SplitScalar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
variable {ψ : AddChar (AF D.host.F) ℂ} {S T' : HSp D} {e : Formalism.L2.Theta.AE D}

theorem GlobalTheory.DownLift.GenSplit.shape_of_forms (hψ : IsStdChar D ψ (-1)) (he : IsSplitIdem D e) {A : Set (WO S T')}
    (hA : ∀ z ∈ A, IsHalf (cA D e) z) {x₀ : WO S T'} {f : WO S T' → ℂ} (hf : IsThetaFunO ψ S T' f)
    (h1 : ∀ ℓ, InvForm ψ S T' e ℓ → ∀ x, IsHalf (cA D e) x → ∀ z ∈ A,
      ℓ (heisO ψ S T' (x + z) f) = ℓ (heisO ψ S T' x f))
    (h2 : ∀ ℓ, InvForm ψ S T' e ℓ → ∀ x, IsHalf (cA D e) x → ℓ (heisO ψ S T' x f) ≠ 0 → x - x₀ ∈ A) :
    Shape ψ S T' e A x₀ f := by sorry
