-- Prove2me | solution 1 for GlobalTheory.order_conductor_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:29:23.234416+00:00
-- url     : https://prove2.me/submissions/f7d5e99c-376c-43ff-b4ef-5038f4826c8a

import Mathlib
import Definitions.hex_6b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitPowerInOrder

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (K F : Type) [CommRing K] [IsDomain K] [Module.Finite ℤ K]
    [Field F] [NumberField F] [Algebra K F] [IsFractionRing K F] :
    ∃ d : K, d ≠ 0 ∧ ∀ x : 𝓞 F, ∃ y : K, algebraMap K F y = algebraMap K F d * (x : F) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := 𝓞 F)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors K)
    (s.image (fun x : 𝓞 F => (x : F)))
  refine ⟨(b : K), nonZeroDivisors.ne_zero b.2, fun x => ?_⟩
  have hx : x ∈ Submodule.span ℤ (s : Set (𝓞 F)) := hs ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y, hy⟩ := hb (z : F) (Finset.mem_image_of_mem _ hz)
    exact ⟨y, by rw [hy, Algebra.smul_def]⟩
  | zero => exact ⟨0, by simp⟩
  | add z w _ _ hz hw =>
    obtain ⟨y1, h1⟩ := hz
    obtain ⟨y2, h2⟩ := hw
    exact ⟨y1 + y2, by rw [map_add, h1, h2]; push_cast; ring⟩
  | smul n z _ hz =>
    obtain ⟨y, h⟩ := hz
    exact ⟨n • y, by rw [zsmul_eq_mul, map_mul, map_intCast, h]; push_cast; ring⟩
end GlobalTheory
