-- Prove2me | solution 1 for Gleason.rankOne_equator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:09:03.94097+00:00
-- url     : https://prove2.me/submissions/5036637e-08ca-4215-b936-73006fb8def5

module
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Definitions.hex_0f.hex_20.Def_GleasonFinite_Gleason_FrameFunction
public import Theorems.hex_8e.hex_e2.Thm_Gleason_invSqrtTwo_re
public import Theorems.hex_f7.hex_06.Thm_Gleason_invSqrtTwo_im
public import Theorems.hex_a2.hex_dc.Thm_Gleason_conj_invSqrtTwo
public import Theorems.hex_7a.hex_a7.Thm_Gleason_rankOne_add_add_rankOne_sub
public import Theorems.hex_43.hex_63.Thm_Gleason_rankOne_real_smul
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
public import Theorems.hex_b3.hex_42.Thm_Gleason_rankOne_smul_of_norm_one
attribute [local simp] Gleason.colMatrix_apply


attribute [local simp] Gleason.invSqrtTwo_re
attribute [local simp] Gleason.invSqrtTwo_im
attribute [local simp] Gleason.conj_invSqrtTwo

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
namespace Gleason
theorem _root_.solution (x y : EuclideanSpace ℂ (Fin N)) :
    rankOne (invSqrtTwo • (x + y))
        + rankOne (invSqrtTwo • (Complex.I • (x - y)))
      = rankOne x + rankOne y := by
  have hI : rankOne (invSqrtTwo • (Complex.I • (x - y)))
      = rankOne (invSqrtTwo • (x - y)) := by
    rw [smul_comm, rankOne_smul_of_norm_one (by simp)]
  have hs : ((((Real.sqrt 2)⁻¹ : ℝ) ^ 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    push_cast
    ring
  rw [hI, invSqrtTwo, rankOne_real_smul, rankOne_real_smul, ← smul_add,
    rankOne_add_add_rankOne_sub, hs, smul_add, smul_smul, smul_smul]
  norm_num
end Gleason
