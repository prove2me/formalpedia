-- Prove2me | Theorems.hex_24.hex_c9.Thm_GlobalTheory_Ex_Trait_LevelFour_labels_of_four_le
-- name    : GlobalTheory.Ex.Trait.LevelFour.labels_of_four_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T09:45:03.82007+00:00
-- url     : https://prove2.me/theorems/24c9a41c-aa37-530a-98c1-4c6fb65ccbb7
-- title:
--   Level Four: labels of four le
-- statement:
--   The Level Four construction uses the labels of four le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TwistedLabelsMatchOfLevelGeFour.lean#L35-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/TwistedLabelsMatchOfLevelGeFour.lean#L35-L67

import Mathlib
import Definitions.hex_6d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_RatTors
import Definitions.hex_2d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsCoordPtFibre
import Definitions.hex_a8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaCoordinatesExistUniqueSeparatePoints
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_f6.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TwistedLabelsMatchOfLevelGeFour
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Trait
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.Trait GlobalTheory.Ex.Trait.LevelFour

theorem GlobalTheory.Ex.Trait.LevelFour.labels_of_four_le : GlobalTheory.UT.LL → EVSt → BrGtSt → AllS fun {_} _ _ _ {_} {_} {_} {_} {_} _ {_} {_} _ _ {_} _ {_} _ _ A u r {o} M _ {_} ν' J => M.P.TorsionIso → Realises o A.arc A.be u r → ∀ n : ℕ, Odd n → 3 ≤ n → Labels A u r M ν' J (n ^ 2) → ∀ k, 4 ≤ k → Labels A u r M ν' J k := by sorry
