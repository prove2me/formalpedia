-- Prove2me | Theorems.hex_1b.hex_b0.Thm_DualFramesAlt_eigenRingInvariants_toZMod_injOn
-- name    : DualFramesAlt.eigenRingInvariants.toZMod_injOn
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:18:37.283722+00:00
-- url     : https://prove2.me/theorems/1bb03399-0f75-56c0-808b-ca68c8803566
-- title:
--   eigen Ring Invariants: to ZMod inj On
-- statement:
--   The eigen Ring Invariants construction uses the to ZMod inj On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L288-L304
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L288-L304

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

theorem DualFramesAlt.eigenRingInvariants.toZMod_injOn {s : ℕ} (hs : 0 < s) (hsl : s < l) {δ ε : ℤ_[l]} (hδ : δ ^ s = 1)
    (hε : ε ^ s = 1) (h : PadicInt.toZMod δ = PadicInt.toZMod ε) : δ = ε := by sorry
