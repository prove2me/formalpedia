-- Prove2me | Theorems.hex_42.hex_b4.Thm_DualFramesAlt_eigenRingInvariants_exists_isUnit_map_residue_eq_X_pow_mul
-- name    : DualFramesAlt.eigenRingInvariants.exists_isUnit_map_residue_eq_X_pow_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:23:01.056051+00:00
-- url     : https://prove2.me/theorems/42b4e156-d503-5abf-a523-c7ebe3113943
-- title:
--   eigen Ring Invariants: exists is Unit map residue eq X pow mul
-- statement:
--   The eigen Ring Invariants construction uses the exists is Unit map residue eq X pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L607-L613
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/DvrLatticeRank/EigenRingInvariants.lean#L607-L613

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

theorem DualFramesAlt.eigenRingInvariants.exists_isUnit_map_residue_eq_X_pow_mul {s e : ℕ} (hes : e * s = l - 1) {b : O} (hb : b ∈ IsLocalRing.maximalIdeal O) :
    ∃ v : PowerSeries O, IsUnit v ∧ (toO (piP l s) - C b).map (IsLocalRing.residue O) =
      (X ^ s * v).map (IsLocalRing.residue O) := by sorry
