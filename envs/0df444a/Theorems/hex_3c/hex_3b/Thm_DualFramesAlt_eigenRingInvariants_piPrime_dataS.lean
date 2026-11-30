-- Prove2me | Theorems.hex_3c.hex_3b.Thm_DualFramesAlt_eigenRingInvariants_piPrime_dataS
-- name    : DualFramesAlt.eigenRingInvariants.piPrime_dataS
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:24:44.12413+00:00
-- url     : https://prove2.me/theorems/3c3b464c-19f3-5c7b-8e9e-37323596c7b6
-- title:
--   eigen Ring Invariants: pi Prime data S
-- statement:
--   The eigen Ring Invariants construction uses the pi Prime data S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L446-L454
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L446-L454

import Mathlib
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Definitions.hex_04.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenRingInvariants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.eigenRingInvariants
open PowerSeries Formalism.IrreducibleCountingLemmas.WindowSums Classical
variable {l : ℕ} [hl : Fact l.Prime]
variable {O : Type*} [CommRing O] [Algebra ℤ_[l] O]
local notation "toO" => PowerSeries.map (algebraMap ℤ_[l] O)
variable [IsDomain O]

theorem DualFramesAlt.eigenRingInvariants.piPrime_dataS (s : ℕ) [NeZero s] (hs : 0 < s) (hinj : Function.Injective (algebraMap ℤ_[l] O)) :
    EigenUniformiser.piPrime (dataS s hinj) = toO (piP l s) := by sorry
