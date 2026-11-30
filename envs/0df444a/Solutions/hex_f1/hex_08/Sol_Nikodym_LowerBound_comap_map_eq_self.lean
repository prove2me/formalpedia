-- Prove2me | solution 1 for Nikodym.LowerBound.comap_map_eq_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:10:33.605652+00:00
-- url     : https://prove2.me/submissions/84c37f4b-c1d7-4a21-8bf2-f816d561bd84

import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
import Theorems.hex_80.hex_bb.Thm_Nikodym_LowerBound_coeffProj_map
import Theorems.hex_e6.hex_8a.Thm_Nikodym_LowerBound_coeffProj_mem_of_mem_map

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K K') :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) K')
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) : (I.map ι).comap ι = I := by
  obtain ⟨π, hπ⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : K') ≠ 0)
  refine le_antisymm (fun f hf ↦ ?_) Ideal.le_comap_map
  rw [Ideal.mem_comap] at hf
  have h := coeffProj_mem_of_mem_map π I hf
  rwa [coeffProj_map hπ] at h
end Nikodym.LowerBound
