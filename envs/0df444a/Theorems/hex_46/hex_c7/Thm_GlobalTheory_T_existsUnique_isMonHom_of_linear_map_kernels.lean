-- Prove2me | Theorems.hex_46.hex_c7.Thm_GlobalTheory_T_existsUnique_isMonHom_of_linear_map_kernels
-- name    : GlobalTheory.T.existsUnique_isMonHom_of_linear_map_kernels
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:37:40.403879+00:00
-- url     : https://prove2.me/theorems/46c7890f-cf1b-5c19-8bfc-a5bccefd9e07
-- title:
--   T: exists Unique is Mon Hom of linear map kernels
-- statement:
--   The T construction uses the exists Unique is Mon Hom of linear map kernels property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueIsMonHomOfLinearMapKernelsStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueIsMonHomOfLinearMapKernelsStatement.lean#L9-L10

import Mathlib
import Definitions.hex_13.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsMonHomOfLinearMapKernels
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_81.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsMonHomOfLinearMapKernelsStatement
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.existsUnique_isMonHom_of_linear_map_kernels : ∀ (A A' : Over (Sp ℂ)) [GrpObj A] [IsCommMonObj A] [GrpObj A'] [IsCommMonObj A'] (g g' : ℕ), IsAbelianScheme A → IsAbelianScheme A' → SmoothOfRelativeDimension g A.hom → SmoothOfRelativeDimension g' A'.hom → ∀ (e : (Fin g → ℂ) → (Over.mk (𝟙 (Sp ℂ)) ⟶ A)) (e' : (Fin g' → ℂ) → (Over.mk (𝟙 (Sp ℂ)) ⟶ A')) (M : (Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ)), IsExp (𝟙 (Sp ℂ)) e → IsExp (𝟙 (Sp ℂ)) e' → (∀ z, e z = 1 → e' (M z) = 1) → ∃! f : A ⟶ A', IsMonHom f ∧ ∀ z, e' (M z) = e z ≫ f := by sorry
