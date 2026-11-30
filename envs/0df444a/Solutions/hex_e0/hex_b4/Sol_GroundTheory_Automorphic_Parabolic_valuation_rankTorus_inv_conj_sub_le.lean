-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.valuation_rankTorus_inv_conj_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T11:36:01.404139+00:00
-- url     : https://prove2.me/submissions/513d0251-fada-4dbb-ab8b-0bc6fa1cebbb

import Mathlib
import Definitions.hex_b8.hex_72.Def_GroundTheory_AutomorphicForms_InductionParabolic
import Definitions.hex_14.hex_6f.Def_GroundTheory_AutomorphicForms_AffineBruhat
import Definitions.hex_f3.hex_b1.Def_GroundTheory_AutomorphicForms_IwahoriFactorization
import Theorems.hex_0a.hex_78.Thm_GroundTheory_Automorphic_Parabolic_valuation_zpow_mul_le_pow_mul
import Theorems.hex_97.hex_82.Thm_GroundTheory_Automorphic_Parabolic_blockRank_eq
import Theorems.hex_d5.hex_fa.Thm_GroundTheory_Automorphic_Parabolic_blockRank_lt
import Theorems.hex_6a.hex_3c.Thm_GroundTheory_Automorphic_Parabolic_mem_oppositeUnipotentRadical
import Theorems.hex_7c.hex_32.Thm_GroundTheory_Automorphic_Parabolic_rankTorus_inv_conj_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Filter Set
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
local notation "ϖ" => ((GLnLocal.uniformizer F : 𝒪[F]) : F)
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution {e : ℕ} {z : GL (Fin n) F}
    (hz : z ∈ oppositeUnipotentRadical F n β) (i j : Fin n) :
    valuation F (((rankTorus F n β e)⁻¹ * z * rankTorus F n β e : GL (Fin n) F) i j -
      (1 : Matrix (Fin n) (Fin n) F) i j) ≤
        valuation F ϖ ^ e * valuation F (z i j - (1 : Matrix (Fin n) (Fin n) F) i j) := by
  obtain ⟨hlow, h1⟩ := mem_oppositeUnipotentRadical.1 hz
  rw [rankTorus_inv_conj_apply]
  rcases lt_trichotomy (β i) (β j) with h | h | h
  · rw [hlow i j h, mul_zero, one_apply_ne (fun hh => h.ne (by rw [hh])), sub_zero, map_zero]
    exact zero_le
  · rw [h1 i j h, blockRank_eq h, sub_self, zpow_zero, one_mul, sub_self, map_zero]
    exact zero_le
  · have hij : i ≠ j := fun hh => h.ne' (by rw [hh])
    rw [one_apply_ne hij, sub_zero, sub_zero]
    refine valuation_zpow_mul_le_pow_mul ?_
    have := blockRank_lt h
    have : e * blockRank β j + e ≤ e * blockRank β i := by nlinarith
    push_cast
    omega
end GroundTheory.Automorphic.Parabolic
