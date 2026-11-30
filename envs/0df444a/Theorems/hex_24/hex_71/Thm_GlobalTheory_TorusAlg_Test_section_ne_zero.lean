-- Prove2me | Theorems.hex_24.hex_71.Thm_GlobalTheory_TorusAlg_Test_section_ne_zero
-- name    : GlobalTheory.TorusAlg.Test.section_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:19:45.171385+00:00
-- url     : https://prove2.me/theorems/2471c2ab-c570-4b9c-8b6c-f37914cde39e
-- title:
--   Test: section ne zero
-- statement:
--   The Test construction uses the section ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/ThetaLevelCharacters/NoUnifOfZeroMatrix.lean#L46-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/ThetaLevelCharacters/NoUnifOfZeroMatrix.lean#L46-L53

import Mathlib
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_8f.hex_9c.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_NoUnifOfZeroMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.PTheta
open GlobalTheory GlobalTheory.TorusAlg GlobalTheory.TorusAlg.Test
variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {a b : Fin g → ℂ}
  {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left}

theorem GlobalTheory.TorusAlg.Test.section_ne_zero (hL : L.IsLB) (u : HolUnif A L g) (th : L.Sec)
    (hs : τ.IsSymm) (hp : (τ.map Complex.im).PosDef)
    (ha : ∀ i, a i = 0 ∨ a i = 1 / 2) (hb : ∀ i, b i = 0 ∨ b i = 1 / 2)
    (hth : u.IsFn th (thetaChar τ a b)) :
    ∃ i z, valAt' (u.ex z).left (L.U i) (th.f i) ≠ 0 := by sorry
