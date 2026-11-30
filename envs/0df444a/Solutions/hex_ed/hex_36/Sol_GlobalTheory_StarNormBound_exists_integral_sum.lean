-- Prove2me | solution 1 for GlobalTheory.StarNormBound.exists_integral_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:33:38.772409+00:00
-- url     : https://prove2.me/submissions/48228926-4373-44e3-a719-9daeabae92ee

import Mathlib
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_d3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsStarNormLEOfIsCMField
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField
open GlobalTheory
open GlobalTheory.StarNormBound
variable {E : Type} [Field E] [NumberField E] (σ : E ≃ₐ[ℚ] E)
namespace GlobalTheory.StarNormBound
theorem _root_.solution {s : E} (hs : s ∈ normSums σ) :
    ∃ (m r : ℕ) (b : Fin r → 𝓞 E), 1 ≤ m ∧ (m : E) ^ 2 * s = ∑ i, σ (b i : E) * (b i : E) := by
  induction hs using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    obtain ⟨y, hy0, hy⟩ := exists_integral_multiples ℤ ℚ (L := E) {b}
    have hint : IsIntegral ℤ (y • b) := hy b (Finset.mem_singleton_self b)
    refine ⟨y.natAbs, 1, fun _ => ⟨y • b, hint⟩, Int.natAbs_pos.mpr hy0, ?_⟩
    rw [Fin.sum_univ_one]
    show _ = σ (y • b) * (y • b)
    rw [zsmul_eq_mul, map_mul, map_intCast]
    have h : ((y.natAbs : ℕ) : E) ^ 2 = (y : E) ^ 2 := by
      rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
    rw [h]
    ring
  | zero => exact ⟨1, 0, Fin.elim0, le_rfl, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, r, b, hm, hb⟩ := hx
    obtain ⟨n, r', b', hn, hb'⟩ := hy
    refine ⟨m * n, r + r', Fin.append (fun i => (n : 𝓞 E) * b i) (fun j => (m : 𝓞 E) * b' j),
      Nat.mul_pos hm hn, ?_⟩
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    push_cast
    simp only [map_mul, map_natCast]
    calc ((m : E) * n) ^ 2 * (x + y) = (n : E) ^ 2 * ((m : E) ^ 2 * x) + (m : E) ^ 2 * ((n : E) ^ 2 * y) := by
          ring
      _ = _ := by
        rw [hb, hb', Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> ring
end GlobalTheory.StarNormBound
