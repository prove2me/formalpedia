-- Prove2me | Theorems.hex_32.hex_2e.Thm_GlobalTheory_T_injective_of_surjective_projective_constRank
-- name    : GlobalTheory.T.injective_of_surjective_projective_constRank
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:24:44.112394+00:00
-- url     : https://prove2.me/theorems/322e4c04-5457-4849-908d-88b3a4629278
-- title:
--   T: injective of surjective projective const Rank
-- statement:
--   The T construction uses the injective of surjective projective const Rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveOfSurjectiveProjectiveConstRankStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveOfSurjectiveProjectiveConstRankStatement.lean#L8-L9

import Mathlib
import Definitions.hex_17.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfSurjectiveProjectiveConstRank
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_eb.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfSurjectiveProjectiveConstRankStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.injective_of_surjective_projective_constRank : ∀ (B M : Type) [CommRing B] [AddCommGroup M] [Module B M] (g : ℕ) (f : M →ₗ[B] (Fin g → B)), Module.Finite B M → Module.Projective B M → (∀ p : PrimeSpectrum B, Module.rankAtStalk M p = g) → Function.Surjective f → Function.Injective f := by sorry
