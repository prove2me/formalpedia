-- Prove2me | solution 1 for DualFramesAlt.eigenRingInvariants.E_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:32:14.926478+00:00
-- url     : https://prove2.me/submissions/9a5773d6-e586-4848-be7c-4a42a35b93d0

import Mathlib
import Definitions.hex_e5.hex_d4.Def_Formalism_PadicSubsetSums_StableGradedCounts_ConcreteDictionaryHolds
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Definitions.hex_04.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenRingInvariants
import Theorems.hex_25.hex_4a.Thm_DualFramesAlt_eigenRingInvariants_sub_one_mem
import Theorems.hex_81.hex_a3.Thm_DualFramesAlt_eigenRingInvariants_mem_PRt
import Theorems.hex_7a.hex_42.Thm_DualFramesAlt_eigenRingInvariants_mk_P
import Theorems.hex_09.hex_fb.Thm_DualFramesAlt_eigenRingInvariants_vp_mem
import Theorems.hex_2c.hex_3a.Thm_DualFramesAlt_eigenRingInvariants_card_Tp
import Theorems.hex_7c.hex_0b.Thm_DualFramesAlt_eigenRingInvariants_Tp_sub_PRt
import Theorems.hex_e4.hex_7c.Thm_DualFramesAlt_eigenRingInvariants_fiber_factor
import Theorems.hex_48.hex_97.Thm_DualFramesAlt_eigenRingInvariants_geom_eq_prod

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
theorem _root_.solution {s e : ℕ} (hes : e * s = l - 1) {ζ0 : O} (hζ0 : IsPrimitiveRoot ζ0 l)
    (hmax : (algebraMap ℤ_[l] O) l ∈ IsLocalRing.maximalIdeal O) :
    ∃ w, IsUnit w ∧ ∏ r ∈ (PRt l O).image (vp l s), (toO (piP l s) - C r) =
      toO (∑ j ∈ Finset.range l, (1 + X : PowerSeries ℤ_[l]) ^ j) * w := by
  set R := (PRt l O).image (vp l s)
  have H : ∀ r ∈ R, ∃ k, IsUnit k ∧ toO (piP l s) - C r =
      (∏ ζ ∈ (PRt l O).filter (fun z => vp l s z = r), (X - C (ζ - 1))) * k := by
    intro r hr
    obtain ⟨ζ1, hζ1, rfl⟩ := Finset.mem_image.mp hr
    have hp1 := mem_PRt.mp hζ1
    set U := ((PRt l O).filter fun z => vp l s z = vp l s ζ1).image (fun z => z - 1)
    have hU : ∀ t ∈ U, t ∈ IsLocalRing.maximalIdeal O := by
      intro t ht
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
      exact sub_one_mem (mem_PRt.mp (Finset.mem_filter.mp hz).1) hmax
    have hUr : ∀ t ∈ U, Ideal.Quotient.mk (Ia t) (toO (piP l s) - C (vp l s ζ1)) = 0 := by
      intro t ht
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
      rw [map_sub, mk_P (mem_PRt.mp hz1), hz2, sub_self]
    have hcard : s ≤ U.card := by
      rw [← card_Tp hes hp1]; exact Finset.card_le_card (Tp_sub_PRt hes hp1)
    obtain ⟨-, k, hk, hk'⟩ := fiber_factor hes (vp_mem hes hp1 hmax) U hU hUr hcard
    refine ⟨k, hk, ?_⟩
    rw [hk', Finset.prod_image (fun x _ y _ h => sub_left_injective h)]
  choose! k hk hk' using H
  refine ⟨∏ r ∈ R, k r, Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one
    (fun r hr => hk r hr), ?_⟩
  rw [Finset.prod_congr rfl hk', Finset.prod_mul_distrib, geom_eq_prod hζ0]
  congr 1
  exact Finset.prod_fiberwise_of_maps_to (fun z hz => Finset.mem_image_of_mem _ hz) _
end DualFramesAlt.eigenRingInvariants
