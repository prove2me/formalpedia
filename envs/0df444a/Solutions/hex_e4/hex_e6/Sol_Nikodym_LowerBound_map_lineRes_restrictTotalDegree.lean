-- Prove2me | solution 1 for Nikodym.LowerBound.map_lineRes_restrictTotalDegree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:31:26.260142+00:00
-- url     : https://prove2.me/submissions/c8ac7302-64e9-4824-bf8b-39bf9fee7af3

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Theorems.hex_e8.hex_af.Thm_Nikodym_LowerBound_totalDegree_lineParam_le
import Theorems.hex_26.hex_87.Thm_Nikodym_LowerBound_lineRes_restrictTotalDegree_le
import Theorems.hex_2b.hex_fa.Thm_Nikodym_LowerBound_mem_restrictTotalDegree_iff


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (b v : Fin d → K)
namespace Nikodym.LowerBound
theorem _root_.solution {v : Fin d → K} (hv : v ≠ 0) (t : ℕ) :
    (restrictTotalDegree (Fin d) K t).map (lineRes b v).toLinearMap =
      Polynomial.degreeLT K (t + 1) := by
  classical
  refine le_antisymm (lineRes_restrictTotalDegree_le b v t) ?_
  obtain ⟨i, hi⟩ := exists_ne_zero_of_ne_zero hv
  rw [Polynomial.degreeLT_eq_span_X_pow, Submodule.span_le]
  intro p hp
  rw [Finset.coe_image, Set.mem_image] at hp
  obtain ⟨j, hj, rfl⟩ := hp
  rw [Finset.mem_coe, Finset.mem_range] at hj
  refine Submodule.mem_map.mpr ⟨lineParam b v i ^ j, ?_, ?_⟩
  · rw [mem_restrictTotalDegree_iff]
    refine (totalDegree_pow _ _).trans ?_
    calc j * (lineParam b v i).totalDegree ≤ j * 1 :=
          Nat.mul_le_mul_left _ (totalDegree_lineParam_le b v i)
      _ ≤ t := by omega
  · rw [AlgHom.toLinearMap_apply, map_pow, lineRes_lineParam b v hi]
end Nikodym.LowerBound
