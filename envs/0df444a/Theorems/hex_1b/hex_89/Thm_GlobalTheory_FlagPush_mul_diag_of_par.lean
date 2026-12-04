-- Prove2me | Theorems.hex_1b.hex_89.Thm_GlobalTheory_FlagPush_mul_diag_of_par
-- name    : GlobalTheory.FlagPush.mul_diag_of_par
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:57:34.852328+00:00
-- url     : https://prove2.me/theorems/1b894a90-7309-5fda-8a73-26c574020600
-- title:
--   Flag Push: mul diag of par
-- statement:
--   The Flag Push construction uses the mul diag of par property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicMatrixFamilyDiagIsUnit.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ParabolicMatrixFamilyDiagIsUnit.lean#L12-L19

import Mathlib
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_b2.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicMatrixFamilyDiagIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
set_option autoImplicit false
open GlobalTheory GlobalTheory.FlagPush

theorem GlobalTheory.FlagPush.mul_diag_of_par {ι : Type} {m : ι → ℕ} {K : Type} [Field K] {O O' : Subring K} {S T : Mat m K}
    (hS : Par m O S) (hT : Par m O' T) (τ : ι) (i : Fin (m τ)) :
    (S * T) τ i i = S τ i i * T τ i i := by sorry
