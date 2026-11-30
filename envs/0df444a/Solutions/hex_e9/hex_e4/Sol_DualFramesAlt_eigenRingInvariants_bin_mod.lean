-- Prove2me | solution 1 for DualFramesAlt.eigenRingInvariants.bin_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:24:10.507375+00:00
-- url     : https://prove2.me/submissions/93e81e27-63b2-49b0-a98b-458de803dab1

import Mathlib
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Definitions.hex_04.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenRingInvariants
import Theorems.hex_f9.hex_12.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_ConcreteDictionaryLemmas_bin_comp
import Theorems.hex_f1.hex_14.Thm_Formalism_IrreducibleCountingLemmas_WindowSums_ConcreteDictionaryLemmas_brk_hasSubst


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
namespace DualFramesAlt.eigenRingInvariants
theorem _root_.solution (ω : ℤ_[l]) : ∃ k : PowerSeries ℤ_[l],
    binomialSeries ℤ_[l] ω = (1 + X) ^ (PadicInt.toZMod ω).val + brk l (l : ℤ_[l]) * k := by
  set n := (PadicInt.toZMod ω).val
  have h1 : ω - (n : ℤ_[l]) ∈ RingHom.ker (PadicInt.toZMod (p := l)) := by
    rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton'] at h1
  obtain ⟨t, ht⟩ := h1
  have hω : ω = (n : ℤ_[l]) + t * l := by rw [ht]; ring
  obtain ⟨m, hm⟩ : X ∣ binomialSeries ℤ_[l] t - 1 := by
    rw [X_dvd_iff, map_sub, binomialSeries_constantCoeff, map_one, sub_self]
  have hs := ConcreteDictionaryLemmas.brk_hasSubst (l := l) (l : ℤ_[l])
  refine ⟨(1 + X) ^ n * subst (brk l (l : ℤ_[l])) m, ?_⟩
  rw [hω, binomialSeries_add, binomialSeries_nat, ← ConcreteDictionaryLemmas.bin_comp t (l : ℤ_[l])]
  have e1 : binomialSeries ℤ_[l] t = 1 + X * m := by rw [← hm]; ring
  have e2 : subst (brk l (l : ℤ_[l])) (1 + X * m : PowerSeries ℤ_[l]) =
      1 + brk l (l : ℤ_[l]) * subst (brk l (l : ℤ_[l])) m := by
    rw [← coe_substAlgHom hs, map_add, map_one, map_mul, coe_substAlgHom, subst_X hs]
  rw [e1, e2]; ring
end DualFramesAlt.eigenRingInvariants
