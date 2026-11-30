-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.finiteDiagonal_mem_heckeSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:36:14.27667+00:00
-- url     : https://prove2.me/submissions/354d2925-a166-4a8d-af8f-5c1f6f828367

import Mathlib
import Definitions.hex_1b.hex_13.Def_GroundTheory_AutomorphicForms_GL2Classical_Adelic
import Definitions.hex_c1.hex_d4.Def_GroundTheory_AutomorphicForms_GL2Classical_ConstantTerm
import Definitions.hex_44.hex_9d.Def_GroundTheory_AutomorphicForms_GL2Classical_HeckeCosets
import Theorems.hex_c2.hex_4b.Thm_GroundTheory_Automorphic_GL2Classical_finiteDiagonal_unip_mem
import Theorems.hex_1d.hex_46.Thm_GroundTheory_Automorphic_GL2Classical_upperHecke_eq_mul
import Theorems.hex_1c.hex_15.Thm_GroundTheory_Automorphic_GL2Classical_mem_heckeReps
import Theorems.hex_85.hex_9b.Thm_GroundTheory_Automorphic_GL2Classical_exists_lowerHecke_mul_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open GroundTheory.Global
open scoped Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn
set_option linter.unusedSectionVars false
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
variable (N : ℕ) [NeZero N]
variable (p : ℕ) [NeZero p]
variable [Fact p.Prime]
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution {ξ : GL (Fin 2) ℚ} (hξ : ξ ∈ heckeReps N p) :
    finiteDiagonal ℚ 2 ξ ∈ heckeSet N p := by
  rcases (mem_heckeReps N p).1 hξ with ⟨j, rfl⟩ | ⟨hpN, rfl⟩
  · refine ⟨_, finiteDiagonal_unip_mem N (-((j : ℕ) : ℤ)), 1, one_mem _, ?_⟩
    rw [mul_one, ← map_mul, ← upperHecke_eq_mul]
  · have hcop : Nat.Coprime p N := by
      rcases Nat.coprime_or_dvd_of_prime (Fact.out : p.Prime) N with h | h
      · exact h
      · exact absurd h hpN
    obtain ⟨γ, δ, hγ, hδ, he⟩ := exists_lowerHecke_mul_eq N p hcop
    refine ⟨_, hγ, _, inv_mem hδ, ?_⟩
    rw [← map_mul, ← he, ← map_inv, ← map_mul, mul_inv_cancel_right]
end GroundTheory.Automorphic.GL2Classical
