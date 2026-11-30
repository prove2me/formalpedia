-- Prove2me | solution 1 for KStar.Ram.sum_rootWeight_eq_avgCondExp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:44:58.750929+00:00
-- url     : https://prove2.me/submissions/c52104e7-74ea-491a-be46-cf981ae05a85

import Definitions.hex_aa.hex_ae.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_BridgeDefs
import Definitions.hex_0b.hex_89.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Duality
import Definitions.hex_da.hex_cb.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_Filtration
import Theorems.hex_9b.hex_b0.Thm_KStar_Ram_avgCondExp_annihilator
import Theorems.hex_71.hex_b6.Thm_KStar_Ram_rootWeight_eq_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Ram
open DirichletCharacter
variable {N : ℕ} [NeZero N] (l : ℕ) [Fact l.Prime]
open Classical
namespace KStar.Ram
theorem _root_.solution (H : Subgroup (ZMod N)ˣ) :
    ∑ g ∈ Finset.univ.filter (fun g : (ZMod N)ˣ => g ∉ H),
        rootWeight l (addOrderOf ((g : ZMod N) - 1)) =
      avgCondExp l (annihilator ℂ (H : Set (ZMod N)ˣ)) := by
  rw [avgCondExp_annihilator, Finset.sum_congr rfl (fun g hg => rootWeight_eq_sum l g
    (by rintro rfl; exact (Finset.mem_filter.mp hg).2 H.one_mem)), Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  generalize higherUnits N l t = U
  have h4 : (Nat.card U : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  simp only [Set.indicator_apply, SetLike.mem_coe]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_comm]
  have h1 := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun g : (ZMod N)ˣ => g ∈ U)) (fun g => g ∈ H)
  have h2 : (Finset.univ.filter (fun g : (ZMod N)ˣ => g ∈ U)).card = Nat.card U := by
    rw [← Fintype.card_subtype, Nat.card_eq_fintype_card]
  have h3 : ((Finset.univ.filter (fun g : (ZMod N)ˣ => g ∈ U)).filter (fun g => g ∈ H)).card =
      Nat.card ↥(U ⊓ H) := by
    rw [Finset.filter_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    rfl
  rw [h2, h3] at h1
  have h5 := congrArg (Nat.cast : ℕ → ℚ) h1
  push_cast at h5
  field_simp
  linarith
end KStar.Ram
