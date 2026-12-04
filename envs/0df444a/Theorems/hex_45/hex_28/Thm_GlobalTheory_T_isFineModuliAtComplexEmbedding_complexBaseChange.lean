-- Prove2me | Theorems.hex_45.hex_28.Thm_GlobalTheory_T_isFineModuliAtComplexEmbedding_complexBaseChange
-- name    : GlobalTheory.T.isFineModuliAtComplexEmbedding_complexBaseChange
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:40:47.486588+00:00
-- url     : https://prove2.me/theorems/45285f4c-8f80-50c9-9e8b-e93aaa71020e
-- title:
--   T: is Fine Moduli At Complex Embedding complex Base Change
-- statement:
--   The T construction uses the is Fine Moduli At Complex Embedding complex Base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFineModuliAtComplexEmbeddingComplexBaseChangeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFineModuliAtComplexEmbeddingComplexBaseChangeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_63.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFineModuliAtComplexEmbeddingComplexBaseChange
import Definitions.hex_4e.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHolPeriods
import Definitions.hex_50.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFineModuliAtComplexEmbeddingComplexBaseChangeStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isFineModuliAtComplexEmbedding_complexBaseChange : ∀ (O : Type) [Ring O] (bar : O → O) (g : ℕ) (ρ : O →+* Matrix (Fin g) (Fin g) ℂ) (R : Type) [CommRing R] (σ : R →+* ℂ) (Λ : Type) (F : Fam R O Λ g) (N : ℕ) (C : ∀ D' : PLat O bar, (Λ → D'.La) → Prop) (F' : Fam ℂ O Λ g), IsBC F' F σ → FineAt F σ ρ N C → FineAt F' (RingHom.id ℂ) ρ N C := by sorry
