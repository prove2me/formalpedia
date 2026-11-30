-- Prove2me | solution 1 for Nikodym.LowerBound.coeffProj_mem_of_mem_map
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:02:28.085811+00:00
-- url     : https://prove2.me/submissions/4c863c2e-6904-46cd-abf2-dae87a3dca7a

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
import Theorems.hex_13.hex_4e.Thm_Nikodym_LowerBound_coeffProj_mul_map

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K K') :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K')
namespace Nikodym.LowerBound
theorem _root_.solution (π : K' →ₗ[K] K) (I : Ideal (MvPolynomial (Fin d) K))
    {g' : MvPolynomial (Fin d) K'} (hg' : g' ∈ I.map ι) : coeffProj π g' ∈ I := by
  have hspan : g' ∈ Submodule.span (MvPolynomial (Fin d) K')
      ((ι : MvPolynomial (Fin d) K → MvPolynomial (Fin d) K') '' (I : Set _)) := hg'
  have key : ∀ c : MvPolynomial (Fin d) K', coeffProj π (c * g') ∈ I := by
    refine Submodule.span_induction (p := fun y _ ↦ ∀ c : MvPolynomial (Fin d) K',
      coeffProj π (c * y) ∈ I) ?_ ?_ ?_ ?_ hspan
    · rintro y ⟨f, hf, rfl⟩ c
      rw [coeffProj_mul_map]
      exact I.mul_mem_left _ hf
    · intro c
      rw [mul_zero, map_zero]
      exact I.zero_mem
    · intro y z _ _ hy hz c
      rw [mul_add, map_add]
      exact I.add_mem (hy c) (hz c)
    · intro a y _ hy c
      rw [smul_eq_mul, ← mul_assoc]
      exact hy (c * a)
  have h1 := key 1
  rwa [one_mul] at h1
end Nikodym.LowerBound
