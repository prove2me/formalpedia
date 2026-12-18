-- Prove2me | Theorems.hex_47.hex_00.Thm_GlobalTheory_HeckeField_exists_finset_eig
-- name    : GlobalTheory.HeckeField.exists_finset_eig
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T09:34:17.766173+00:00
-- url     : https://prove2.me/theorems/47002cab-c6cd-5f59-975f-66068752adca
-- title:
--   Hecke Field: exists finset eig
-- statement:
--   The Hecke Field construction uses the exists finset eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ParabolicAtStandardWeylElement.lean#L39-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ParabolicAtStandardWeylElement.lean#L39-L101

import Mathlib
import Definitions.hex_4f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowSetFinite
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitOffDetection
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_HkSupSizedOfHkSup
import Definitions.hex_aa.hex_d7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckeValueIntegrality
import Definitions.hex_3b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGoodRowHeckeOfOcc
import Definitions.hex_33.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EigenCompatibleOfBadSet
import Definitions.hex_46.hex_53.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesHermitianUniqueOfClassification
import Definitions.hex_e1.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ComplexConjugationMapsMultiplicitySpace
import Definitions.hex_67.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesModelOfDualParameter
import Definitions.hex_0f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsFundamentalDomainOfHaar
import Definitions.hex_ea.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceModelImp
import Definitions.hex_4d.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ParabolicAtStandardWeylElement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeckeField
open Polynomial
variable {k : Type} [Field k] [NumberField k] (σ : k →+* ℂ) {W X : Type} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
  [AddCommGroup X] [Module ℂ X] (ι : W →ₛₗ[σ] X)

theorem GlobalTheory.HeckeField.exists_finset_eig {κ : Type} (φ : κ → Module.End k W) (T : κ → Module.End ℂ X) (h : ∀ t x, T t (ι x) = ι (φ t x)) :
    ∃ S : Finset ℂ, (∀ z ∈ S, IsAlgebraic ℚ z) ∧ ∀ L : IntermediateField ℚ ℂ, (∀ z ∈ S, z ∈ L) →
      ∀ U ∈ Submodule.span ℂ (Set.range ι), U ≠ 0 → ∀ c : κ → ℂ, (∀ t, T t U = c t • U) → ∀ t, c t ∈ L := by sorry
