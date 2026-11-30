-- Prove2me | Theorems.hex_47.hex_ce.Thm_DualFramesAlt_eigenRingInvariants_s_bounds
-- name    : DualFramesAlt.eigenRingInvariants.s_bounds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T07:37:25.062072+00:00
-- url     : https://prove2.me/theorems/47ce584a-5e71-4d36-a8f4-30f6b2a432db
-- title:
--   eigen Ring Invariants: s bounds
-- statement:
--   The eigen Ring Invariants construction uses the s bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L486-L497
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L486-L497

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

theorem DualFramesAlt.eigenRingInvariants.s_bounds {s e : ℕ} (hes : e * s = l - 1) : 0 < s ∧ s < l := by sorry
