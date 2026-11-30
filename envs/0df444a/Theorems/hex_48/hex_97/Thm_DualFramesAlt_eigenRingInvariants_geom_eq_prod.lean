-- Prove2me | Theorems.hex_48.hex_97.Thm_DualFramesAlt_eigenRingInvariants_geom_eq_prod
-- name    : DualFramesAlt.eigenRingInvariants.geom_eq_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:23:37.431063+00:00
-- url     : https://prove2.me/theorems/4897dd26-562a-40da-a008-73da20357a09
-- title:
--   eigen Ring Invariants: geom eq prod
-- statement:
--   The eigen Ring Invariants construction uses the geom eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L627-L642
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L627-L642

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
variable [IsAdicComplete (IsLocalRing.maximalIdeal O) O]

theorem DualFramesAlt.eigenRingInvariants.geom_eq_prod {ζ0 : O} (hζ0 : IsPrimitiveRoot ζ0 l) :
    toO (∑ j ∈ Finset.range l, (1 + X : PowerSeries ℤ_[l]) ^ j) = ∏ ζ ∈ PRt l O, (X - C (ζ - 1)) := by sorry
