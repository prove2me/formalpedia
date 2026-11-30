-- Prove2me | solution 1 for GlobalTheory.norm_intCast_eq_one_of_prime_not_dvd_ultrametric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:29:01.165854+00:00
-- url     : https://prove2.me/submissions/c35746df-4f38-42d8-9796-526b666f9bf7

import Mathlib
import Definitions.hex_cd.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedEmbeddingsSeparatingCombination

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
theorem _root_.solution {C : Type*} [NormedField C] [IsUltrametricDist C] {p : ℕ} (hp : p.Prime) (h : ‖(p : C)‖ < 1) {d : ℤ} (hd : ¬ p ∣ d.natAbs) : ‖(d : C)‖ = 1 := by
  have hc : IsCoprime (p : ℤ) d := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs, Int.natAbs_natCast]
    exact (Nat.Prime.coprime_iff_not_dvd hp).2 hd
  obtain ⟨u, v, huv⟩ := hc
  refine le_antisymm (IsUltrametricDist.norm_intCast_le_one C d) ?_
  by_contra hlt
  push_neg at hlt
  have h1 : (1 : C) = (u : C) * p + (v : C) * d := by exact_mod_cast congrArg (Int.cast : ℤ → C) huv.symm
  have h2 := IsUltrametricDist.norm_add_le_max ((u : C) * p) ((v : C) * d)
  rw [← h1, norm_one, norm_mul, norm_mul] at h2
  have hu := IsUltrametricDist.norm_intCast_le_one C u
  have hv := IsUltrametricDist.norm_intCast_le_one C v
  have a1 : ‖(u : C)‖ * ‖(p : C)‖ < 1 := mul_lt_one_of_nonneg_of_lt_one_right hu (norm_nonneg _) h
  have a2 : ‖(v : C)‖ * ‖(d : C)‖ < 1 := mul_lt_one_of_nonneg_of_lt_one_right hv (norm_nonneg _) hlt
  exact absurd h2 (not_le.2 (max_lt a1 a2))
end GlobalTheory
