-- Prove2me | Theorems.hex_21.hex_fb.Thm_DualFramesAlt_eigenRingInvariants_card_roots_finset
-- name    : DualFramesAlt.eigenRingInvariants.card_roots_finset
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:22:51.483959+00:00
-- url     : https://prove2.me/theorems/21fba97d-9954-5124-bc56-98bb7410e914
-- title:
--   eigen Ring Invariants: card roots finset
-- statement:
--   The eigen Ring Invariants construction uses the card roots finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L499-L502
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L499-L502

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

theorem DualFramesAlt.eigenRingInvariants.card_roots_finset {s e : ℕ} (hes : e * s = l - 1) :
    (Polynomial.nthRootsFinset s (1 : ℤ_[l])).card = s := by sorry
