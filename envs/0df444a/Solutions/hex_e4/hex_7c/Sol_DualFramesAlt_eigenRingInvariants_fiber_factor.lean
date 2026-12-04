-- Prove2me | solution 1 for DualFramesAlt.eigenRingInvariants.fiber_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:55:01.246528+00:00
-- url     : https://prove2.me/submissions/343012be-b41a-4cdc-81fb-030f6d46b351

import Mathlib
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Definitions.hex_04.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenRingInvariants
import Theorems.hex_7d.hex_88.Thm_DualFramesAlt_eigenRingInvariants_prod_dvd
import Theorems.hex_91.hex_43.Thm_DualFramesAlt_eigenRingInvariants_card_le_of_dvd
import Theorems.hex_42.hex_b4.Thm_DualFramesAlt_eigenRingInvariants_exists_isUnit_map_residue_eq_X_pow_mul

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
namespace DualFramesAlt.eigenRingInvariants
theorem _root_.solution {s e : ℕ} (hes : e * s = l - 1) {r : O} (hr : r ∈ IsLocalRing.maximalIdeal O)
    (U : Finset O) (hU : ∀ t ∈ U, t ∈ IsLocalRing.maximalIdeal O)
    (hUr : ∀ t ∈ U, Ideal.Quotient.mk (Ia t) (toO (piP l s) - C r) = 0) (hcard : s ≤ U.card) :
    U.card = s ∧ ∃ k, IsUnit k ∧ toO (piP l s) - C r = (∏ t ∈ U, (X - C t)) * k := by
  obtain ⟨k, hk⟩ := prod_dvd U hU _ hUr
  obtain ⟨v, hv, hf⟩ := exists_isUnit_map_residue_eq_X_pow_mul hes hr
  have h := card_le_of_dvd U hU hv hf hk
  have hc : U.card = s := le_antisymm h.1 hcard
  exact ⟨hc, k, h.2 hc, hk⟩
end DualFramesAlt.eigenRingInvariants
