-- Prove2me | Theorems.hex_1a.hex_eb.Thm_GlobalTheory_exists_finite_subset_le_of_basis
-- name    : GlobalTheory.exists_finite_subset_le_of_basis
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:58:04.461532+00:00
-- url     : https://prove2.me/theorems/1aeb20b6-62d6-4b8b-a3a5-97d1d212ba76
-- title:
--   Global Theory: exists finite subset le of basis
-- statement:
--   The Global Theory construction uses the exists finite subset le of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/IsGloballyGeneratedIffGeneratingSections.lean#L22-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/IsGloballyGeneratedIffGeneratingSections.lean#L22-L54

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_7b.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_PreservesFiniteColimitsTwistFunctor
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_d4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqMulSecOfEqZpowSec
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM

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
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.LB (resG_resG resG_self homOfLinear toMod)
open GlobalTheory.Twist (resM resM_resM resM_smul app_resM germ_resM)
open GlobalTheory

theorem GlobalTheory.exists_finite_subset_le_of_basis {T : Type*} [TopologicalSpace T] [T0Space T]
    (P : Opens T → Prop) (h0 : P ⊥) (hb : ∀ (x : T) (U : Opens T), x ∈ U → ∃ A, P A ∧ x ∈ A ∧ A ≤ U)
    (hadd : ∀ A B, P A → P B → ∃ C, P C ∧ C ≤ A ⊔ B ∧ (∀ x ∈ A, x ∈ C ∨ x ∈ B) ∧
      ∀ x ∈ B, x ∈ C ∨ x ∈ A)
    {S : Set T} (hS : S.Finite) {U : Opens T} (hU : S ⊆ U) : ∃ A, P A ∧ S ⊆ A ∧ A ≤ U := by sorry
