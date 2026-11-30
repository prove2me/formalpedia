-- Prove2me | Theorems.hex_27.hex_85.Thm_Formalism_MainNotions_EmbeddingTypeJumps_sqrt_mem_Ks
-- name    : Formalism.MainNotions.EmbeddingTypeJumps.sqrt_mem_Ks
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:22:37.088811+00:00
-- url     : https://prove2.me/theorems/27856f8f-384e-5671-a05b-fcebff5e50ae
-- title:
--   Embedding Type Jumps: sqrt mem Ks
-- statement:
--   The Embedding Type Jumps construction uses the sqrt mem Ks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/StatementOfDegreeAndBound.lean#L47-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/StatementOfDegreeAndBound.lean#L47-L54

import Definitions.hex_b6.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypeJumps
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_1e.hex_f6.Def_Formalism_PadicSubsetSums_StableGradedCounts_ARCReuse
import Definitions.hex_4e.hex_66.Def_Formalism_PadicSubsetSums_StableGradedCounts_FrobeniusDifferenceDividedPower
import Definitions.hex_82.hex_48.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ImageMemOfGens
import Definitions.hex_b5.hex_d9.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementOfDegreeAndBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypeJumps
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.FrobeniusOrbits
open scoped Pointwise
variable (D : D7)
open Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]

theorem Formalism.MainNotions.EmbeddingTypeJumps.sqrt_mem_Ks (hl4 : l % 4 = 3) (K : FinExt l) (y : Om l) (hy : y ^ 2 = -(l : Om l)) :
    y ∈ Ks K 1 := by sorry
