-- Prove2me | Theorems.hex_14.hex_7f.Thm_GlobalTheory_isCMField_of_sq_eq_totallyPositive
-- name    : GlobalTheory.isCMField_of_sq_eq_totallyPositive
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:36:12.10234+00:00
-- url     : https://prove2.me/theorems/147ff360-d726-5f0d-8c6b-e1bb6b6fda1c
-- title:
--   Global Theory: is CMField of sq eq totally Positive
-- statement:
--   The Global Theory construction uses the is CMField of sq eq totally Positive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AlgebraMapMemMaximalRealSubfieldIff.lean#L22-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/AlgebraMapMemMaximalRealSubfieldIff.lean#L22-L106

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_97.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraMapMemMaximalRealSubfieldIff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.UnitaryBC
open GlobalTheory

theorem GlobalTheory.isCMField_of_sq_eq_totallyPositive :
    ∀ (K L : Type) [Field K] [NumberField K] [IsCMField K] [Field L] [NumberField L] [Algebra K L], Module.finrank K L = 2 → ∀ (d : maximalRealSubfield K) (t : L), t ^ 2 = algebraMap K L d → t ∉ Set.range (algebraMap K L) → (∀ φ : maximalRealSubfield K →+* ℝ, 0 < φ d) → IsCMField L ∧ t ∈ maximalRealSubfield L ∧ ∀ x : K, algebraMap K L x ∈ maximalRealSubfield L ↔ x ∈ maximalRealSubfield K := by sorry
