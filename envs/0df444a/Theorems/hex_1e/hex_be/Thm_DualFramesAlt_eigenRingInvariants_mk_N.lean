-- Prove2me | Theorems.hex_1e.hex_be.Thm_DualFramesAlt_eigenRingInvariants_mk_N
-- name    : DualFramesAlt.eigenRingInvariants.mk_N
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:22:58.676921+00:00
-- url     : https://prove2.me/theorems/1ebedfcd-5209-5eaf-8aab-fb43c92c87e5
-- title:
--   eigen Ring Invariants: mk N
-- statement:
--   The eigen Ring Invariants construction uses the mk N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L222-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L222-L225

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
open PowerSeries Formalism.IrreducibleCountingLemmas.WindowSums
variable {l : ℕ} [hl : Fact l.Prime]
variable {O : Type*} [CommRing O] [Algebra ℤ_[l] O] {a ζ : O}
local notation "toO" => PowerSeries.map (algebraMap ℤ_[l] O)

theorem DualFramesAlt.eigenRingInvariants.mk_N (haζ : 1 + a = ζ) (hζ : IsPrimitiveRoot ζ l) :
    Ideal.Quotient.mk (Ia a) (toO (brk l (l : ℤ_[l]))) = 0 := by sorry
