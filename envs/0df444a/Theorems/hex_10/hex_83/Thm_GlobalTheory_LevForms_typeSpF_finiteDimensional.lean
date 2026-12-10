-- Prove2me | Theorems.hex_10.hex_83.Thm_GlobalTheory_LevForms_typeSpF_finiteDimensional
-- name    : GlobalTheory.LevForms.typeSpF_finiteDimensional
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T08:24:21.57327+00:00
-- url     : https://prove2.me/theorems/10839621-2fb1-5850-9b27-a0118557a182
-- title:
--   Lev Forms: type Sp F finite Dimensional
-- statement:
--   The Lev Forms construction uses the type Sp F finite Dimensional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PlacesOverRealSubfieldSplit.lean#L22-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PlacesOverRealSubfieldSplit.lean#L22-L44

import Mathlib
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevelStatement
import Definitions.hex_12.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfNotIsConjPl
import Definitions.hex_b1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameValuesGaloisCharFormResidueUnitCharacterStatement
import Definitions.hex_5e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSplitPlaceOfIsSplitPlaceCmFieldStatement
import Definitions.hex_fe.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComapRealSubfieldEqIffEqOrIsConjPlaceStatement
import Definitions.hex_47.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsResidueHomZmodAtTypePlaceStatement
import Definitions.hex_2f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChosenHalfSplitPlacesMeetsConjugatePairOnceStatement
import Definitions.hex_10.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlacesAvoidAuxiliaryStatement
import Definitions.hex_38.hex_91.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FifteenNotMemAndDeltaInertiaOrderDividesFifteenPStatement
import Definitions.hex_0c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AuxiliaryPrimePlacesNonemptyStatement
import Definitions.hex_49.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelGroupWithCharacterAtTypePlacesStatement
import Definitions.hex_a4.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlacesOverRealSubfieldSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LevForms

theorem GlobalTheory.LevForms.typeSpF_finiteDimensional : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (K : Type) [Field K] {W : Type} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (ρ : Representation K (GQ L n) W) (J : Subgroup (GAf L n)) (χ : J →* Kˣ),
    (∃ N : ℕ, 0 < N ∧ ∀ κ, NG.Cong L n N κ → ∃ h : κ ∈ J, χ ⟨κ, h⟩ = 1) →
    FiniteDimensional K ↥(NX.TypeSpF L n K ρ J χ) := by sorry
