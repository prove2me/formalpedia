-- Prove2me | Theorems.hex_2c.hex_11.Thm_DualFramesAlt_eigenRingInvariants_vp_pow
-- name    : DualFramesAlt.eigenRingInvariants.vp_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T16:24:33.651447+00:00
-- url     : https://prove2.me/theorems/2c11ee01-e9ba-5433-869d-28b2b5b7501f
-- title:
--   eigen Ring Invariants: vp pow
-- statement:
--   The eigen Ring Invariants construction uses the vp pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L533-L553
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L533-L553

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
variable {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] [Algebra ℤ_[l] O]
local notation "toO" => PowerSeries.map (algebraMap ℤ_[l] O)

theorem DualFramesAlt.eigenRingInvariants.vp_pow {s : ℕ} (hs : 0 < s) {ζ : O} (hζ : IsPrimitiveRoot ζ l) {δ : ℤ_[l]} (hδ : δ ^ s = 1) :
    vp l s (ζ ^ (PadicInt.toZMod δ).val) = vp l s ζ := by sorry
