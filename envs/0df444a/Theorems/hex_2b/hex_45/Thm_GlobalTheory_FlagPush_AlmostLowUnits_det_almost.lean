-- Prove2me | Theorems.hex_2b.hex_45.Thm_GlobalTheory_FlagPush_AlmostLowUnits_det_almost
-- name    : GlobalTheory.FlagPush.AlmostLowUnits.det_almost
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:58:11.052304+00:00
-- url     : https://prove2.me/theorems/2b455ab7-5f4e-541f-b0ca-419c911474a3
-- title:
--   Almost Low Units: det almost
-- statement:
--   The Almost Low Units construction uses the det almost property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlmostLowerTriangularDiagMinorIsUnit.lean#L9-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlmostLowerTriangularDiagMinorIsUnit.lean#L9-L60

import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_32.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlmostLowerTriangularDiagMinorIsUnit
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
open GlobalTheory GlobalTheory.FlagPush GlobalTheory.FlagPush.AlmostLowUnits

theorem GlobalTheory.FlagPush.AlmostLowUnits.det_almost {K : Type} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (a b : Fin n)
    (hb : (b : ℕ) = a + 1) (hab : A a b ≠ 0)
    (hl : ∀ i j : Fin n, i < j → ¬ (i = a ∧ j = b) → A i j = 0) :
    A.det = (A a a * A b b - A a b * A b a) * ∏ i ∈ (Finset.univ.erase a).erase b, A i i := by sorry
