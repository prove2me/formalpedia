-- Prove2me | Theorems.hex_29.hex_d7.Thm_GlobalTheory_RedQuot_semi_mulBy
-- name    : GlobalTheory.RedQuot.semi_mulBy
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T03:14:42.318122+00:00
-- url     : https://prove2.me/theorems/29d7c00a-6679-591d-afbc-3e514cce4dd7
-- title:
--   Red Quot: semi mul By
-- statement:
--   The Red Quot construction uses the semi mul By property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmulPowApp.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmulPowApp.lean#L16-L26

import Mathlib
import Definitions.hex_f7.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TowerRedToBaseIff
import Definitions.hex_02.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulPowApp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB mulN)
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.SerreTate
open GlobalTheory.DeRham (spOver)
attribute [local instance] Over.cartesianMonoidalCategory
open scoped TensorProduct
open GlobalTheory GlobalTheory.RedQuot
open WithConv Coalgebra Bialgebra

theorem GlobalTheory.RedQuot.semi_mulBy {R R₀ A A' : Type} [CommRing R] [CommRing R₀] [CommRing A] [CommRing A'] [Bialgebra R A]
    [Bialgebra R₀ A'] [IsCocomm R A] [IsCocomm R₀ A'] {σ : R →+* R₀} (f : SemiBialgHom σ A A') (k : ℕ) (a : A) :
    f (mulBy R A k a) = mulBy R₀ A' k (f a) := by sorry
