-- Prove2me | solution 1 for KStar.IdealValuations.mem_locInertia_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:40:47.301129+00:00
-- url     : https://prove2.me/submissions/684f9385-c398-4610-9837-a003dce127a4

import Definitions.hex_dd.hex_3e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_LocDefY
import Definitions.hex_7c.hex_0d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsRootCongruence
import Definitions.hex_e1.hex_11.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_IdealValuations_LocRootsY
import Theorems.hex_28.hex_d8.Thm_KStar_IdealValuations_norm_aut_and_roots
import Theorems.hex_61.hex_26.Thm_KStar_IdealValuations_exists_root_congr
import Theorems.hex_0b.hex_7e.Thm_UpperTheory_Reformulated_B_ExistsRootCongruence_exists_root_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open KStar.TotallyRealRoots
namespace KStar.IdealValuations
variable {l : ℕ} [Fact l.Prime]
private theorem lr_aut (g : Gal(PadicAlgCl l/ℚ_[l])) (x : PadicAlgCl l) : ‖g x‖ = ‖x‖ :=
  (spectralNorm_eq_of_equiv g x).symm
private theorem lr_norm_root {m : ℕ} {ζ : PadicAlgCl l} (hm : ¬ l ∣ m) (h : ζ ^ m = 1) :
    ‖ζ‖ = 1 := by
  have hm0 : m ≠ 0 := by rintro rfl; exact hm (dvd_zero _)
  have h1 : ‖ζ‖ ^ m = 1 := by rw [← norm_pow, h, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm0).mp h1
end KStar.IdealValuations
end

set_option autoImplicit false
open KStar.TotallyRealRoots
open KStar KStar.IdealValuations
variable {l : ℕ} [Fact l.Prime]
namespace KStar.IdealValuations
theorem _root_.solution (g : Gal(PadicAlgCl l/ℚ_[l])) :
    g ∈ locInertia l ↔ IsResTrivial l g := by
  constructor
  · intro hg x hx
    rcases hx.lt_or_eq with hx | hx
    · rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
      · rwa [lr_aut]
      · rwa [norm_neg]
    · obtain ⟨m, ζ, hm, h, hlt⟩ := exists_root_congr hx
      have h1 : g x - x = g (x - ζ) + -(x - ζ) := by
        rw [map_sub, hg m ζ hm h]; ring
      rw [h1]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
      · rwa [lr_aut]
      · rwa [norm_neg]
  · intro hg m ζ hm h
    exact norm_aut_and_roots.2 m _ _ hm (by rw [← map_pow, h, map_one]) h
      (hg ζ (lr_norm_root hm h).le)
end KStar.IdealValuations
