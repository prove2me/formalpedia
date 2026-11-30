-- Prove2me | Theorems.hex_43.hex_ee.Thm_GlobalTheory_FamAlg_map_part_baseChange
-- name    : GlobalTheory.FamAlg.map_part_baseChange
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:11:48.653624+00:00
-- url     : https://prove2.me/theorems/43eed195-b57c-5e2b-9af9-364462b2f5ef
-- title:
--   Fam Alg: map part base Change
-- statement:
--   The Fam Alg construction uses the map part base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/HomogeneousComponentMemVanIdeal.lean#L151-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/HomogeneousComponentMemVanIdeal.lean#L151-L175

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_d4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HomogeneousComponentMemVanIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.FamAlg
open Module MvPolynomial GlobalTheory.Semicont

theorem GlobalTheory.FamAlg.map_part_baseChange {σ R : Type} (K : Type) [CommRing R] [CommRing K] [Algebra R K]
    (J : Ideal (MvPolynomial σ R)) (e : ℕ) (hJ : ∀ F ∈ J, homogeneousComponent e F ∈ J)
    (θ : K ⊗[R] homogeneousSubmodule σ R e ≃ₗ[K] homogeneousSubmodule σ K e)
    (hθ : ∀ F, (θ (1 ⊗ₜ F)).1 = map (algebraMap R K) F.1) :
    ((part J e).baseChange K).map θ.toLinearMap = part (J.map (map (algebraMap R K))) e := by sorry
