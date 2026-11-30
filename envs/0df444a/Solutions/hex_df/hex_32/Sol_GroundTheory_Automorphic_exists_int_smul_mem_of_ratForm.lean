-- Prove2me | solution 1 for GroundTheory.Automorphic.exists_int_smul_mem_of_ratForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:34:59.968074+00:00
-- url     : https://prove2.me/submissions/d1cf7237-5e2a-4d0c-a391-df9dcaf051b7

import Mathlib
import Definitions.hex_83.hex_75.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Reconstruction
import Definitions.hex_64.hex_fc.Def_GroundTheory_AutomorphicForms_DefiniteClassNumber_Finiteness
import Theorems.hex_a3.hex_ed.Thm_GroundTheory_Automorphic_exists_int_isIntegral_of_trace
import Theorems.hex_3f.hex_a3.Thm_GroundTheory_Automorphic_intBasis_smul_mem_adelicLattice
import Theorems.hex_be.hex_2d.Thm_GroundTheory_Automorphic_exists_int_smul_mem_of_forall_isIntegral
import Theorems.hex_f1.hex_b1.Thm_GroundTheory_Automorphic_ratForm_smul_right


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
open Module Matrix TensorProduct NumberField NumberField.InfinitePlace
variable {K : Type*} [Field K] [NumberField K]
variable {E : Type*} [CommRing E] [Algebra K E] [Algebra.IsQuadraticExtension K E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι E}
variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Basis κ K E)
namespace GroundTheory.Automorphic
theorem _root_.solution
    (hM : IsUnit (traceGram H b).det) {θ : K} (hθ0 : θ ≠ 0) :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ (g : unitaryPoints K E H (FinAdele K)) (v : ι → K ⊗[K] E),
      (∀ x ∈ adelicLattice b H g, ∃ n : ℤ, ratForm H θ v x = n) →
        (m : K) • v ∈ adelicLattice b H g := by
  obtain ⟨D, hD0, hD⟩ := exists_int_isIntegral_of_trace (K := K)
  obtain ⟨m, hm0, hm⟩ := exists_int_smul_mem_of_forall_isIntegral b H hM ((D : K) * θ)
    (mul_ne_zero (by exact_mod_cast hD0) hθ0)
  refine ⟨m, hm0, fun g v hv => hm g v fun x hx => ?_⟩
  have := hD (θ * hermTrace K H K v x) fun s => by
    obtain ⟨n, hn⟩ := hv _ (intBasis_smul_mem_adelicLattice hx s)
    refine ⟨n, ?_⟩
    rw [← hn, ratForm_smul_right]
    ring_nf
  rwa [← mul_assoc] at this
end GroundTheory.Automorphic
