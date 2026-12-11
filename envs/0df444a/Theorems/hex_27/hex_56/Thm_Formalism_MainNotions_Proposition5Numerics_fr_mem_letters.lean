-- Prove2me | Theorems.hex_27.hex_56.Thm_Formalism_MainNotions_Proposition5Numerics_fr_mem_letters
-- name    : Formalism.MainNotions.Proposition5Numerics.fr_mem_letters
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-11T05:06:01.840753+00:00
-- url     : https://prove2.me/theorems/275627b7-a7eb-5ee4-abee-4a962c131a04
-- title:
--   Proposition5 Numerics: fr mem letters
-- statement:
--   The Proposition5 Numerics construction uses the fr mem letters property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/FrMemLetters.lean#L95-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/FrMemLetters.lean#L95-L103

import Definitions.hex_c3.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_RestValBdG
import Definitions.hex_20.hex_1f.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LeCubeMul
import Definitions.hex_ff.hex_fb.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ImportsAlt
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_23.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_FrMemLetters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
variable {n' r : ℕ} [NeZero n'] {Fr : Frames n' r} {L₁ N₁ : ℕ}

theorem Formalism.MainNotions.Proposition5Numerics.fr_mem_letters (hV : Fr.Valid L₁ N₁) (hr : 1 ≤ r) (j : ℤ) (i : ℕ) (hi : i < r) : Fr.fr j i ∈ Fr.letters j := by sorry
