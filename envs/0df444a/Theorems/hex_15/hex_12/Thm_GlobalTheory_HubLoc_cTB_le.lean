-- Prove2me | Theorems.hex_15.hex_12.Thm_GlobalTheory_HubLoc_cTB_le
-- name    : GlobalTheory.HubLoc.cTB_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:03:55.627134+00:00
-- url     : https://prove2.me/theorems/151269ed-64bc-5b2d-8dea-4a63f298246c
-- title:
--   Hub Loc: c TB le
-- statement:
--   The Hub Loc construction uses the c TB le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/FinrankMaxUnramifiedSubfieldPadicFinExtPos.lean#L379-L426
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/FinrankMaxUnramifiedSubfieldPadicFinExtPos.lean#L379-L426

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_3f.hex_68.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_CycImage
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HubLoc
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module NumberField IsDedekindDomain Formalism.MainNotions

theorem GlobalTheory.HubLoc.cTB_le (l h t N e : ℕ) (hl : l.Prime) (U : Finset ℤ) (U' : Set ℤ) (hU : U' ⊆ U) (hN : U.card ≤ N)
    (hb : ∀ u ∈ U, -(h : ℤ) ≤ u ∧ u + 1 ≤ h) (he : e < t) (hth : t ≤ h) :
    LocalSituation.cTB l 1 e 0 (LocalSituation.cLL l (LocalSituation.mN l 1 (h + h)) (LocalSituation.mN l 1 (h + h) - 1) U' 0 ((e : ℤ) + 1)) ≤ cBnum l h t N := by sorry
