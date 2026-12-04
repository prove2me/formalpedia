-- Prove2me | Theorems.hex_30.hex_4f.Thm_GlobalTheory_Cusp_KinfCompact_isCompact_Kinf_and_conj
-- name    : GlobalTheory.Cusp.KinfCompact.isCompact_Kinf_and_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:28:16.77331+00:00
-- url     : https://prove2.me/theorems/304fba29-d2c2-577a-9eb0-5388e01736f4
-- title:
--   Kinf Compact: is Compact Kinf and conj
-- statement:
--   The Kinf Compact construction uses the is Compact Kinf and conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsCompactKinfAndConj.lean#L86-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsCompactKinfAndConj.lean#L86-L127

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCompactLatticeStabilizerBoundedReal
import Definitions.hex_b9.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompMemGinfC
import Definitions.hex_ff.hex_80.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlaces
import Definitions.hex_1b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LatHatOpenAndContinuous
import Definitions.hex_a2.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RealAdelesCmFieldEquivComplexCmType
import Definitions.hex_48.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ArchimedeanMatrixUnitaryContinuousMultiplicative
import Definitions.hex_ec.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsCompactKinfAndConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.Mem.Th GlobalTheory.Cusp
open Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Cusp GlobalTheory.Cusp.KinfCompact
variable {D : D7}

theorem GlobalTheory.Cusp.KinfCompact.isCompact_Kinf_and_conj : ∀ (D : D7) (θ : InfF D), IsInfFam θ → ∀ (V : HSp D), V.SigOK → ∀ A : CptF V, IsCartanFrame V A → IsCompact (Kinf θ V A : Set (GA D V)) ∧ ∀ A' : CptF V, IsCartanFrame V A' → ∃ g ∈ GinfC V, ∀ k, k ∈ Kinf θ V A' ↔ g * k * g⁻¹ ∈ Kinf θ V A := by sorry
