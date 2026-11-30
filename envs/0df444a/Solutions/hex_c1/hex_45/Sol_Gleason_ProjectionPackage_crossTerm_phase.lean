-- Prove2me | solution 1 for Gleason.ProjectionPackage.crossTerm_phase
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:25:46.164264+00:00
-- url     : https://prove2.me/submissions/c01f0625-43cd-4afd-9459-29fff88b7930

module
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Definitions.hex_0f.hex_20.Def_GleasonFinite_Gleason_FrameFunction
public import Theorems.hex_8e.hex_e2.Thm_Gleason_invSqrtTwo_re
public import Theorems.hex_f7.hex_06.Thm_Gleason_invSqrtTwo_im
public import Theorems.hex_a2.hex_dc.Thm_Gleason_conj_invSqrtTwo
public import Theorems.hex_7f.hex_7b.Thm_Gleason_orthonormal_equator
public import Theorems.hex_e1.hex_bc.Thm_Gleason_rankOne_equator
public import Theorems.hex_fd.hex_19.Thm_Gleason_ProjectionPackage_frame_add_frame_eq
public import Theorems.hex_44.hex_4b.Thm_Gleason_ProjectionPackage_exists_sq_eq_of_norm_one
public import Theorems.hex_89.hex_e4.Thm_Gleason_ProjectionPackage_equator_combination
public import Theorems.hex_c2.hex_73.Thm_Gleason_ProjectionPackage_frame_smul
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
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
open Gleason.ProjectionPackage
variable (OP : ProjectionPackage N)
namespace Gleason.ProjectionPackage
theorem _root_.solution (hreg : IsRealPlaneRegular OP.frame) {x y : EuclideanSpace ℂ (Fin N)}
    (hxy : Orthonormal ℂ ![x, y]) {e : ℂ} (he : ‖e‖ = 1) :
    crossTerm OP.frame x (e • y)
      = (OP.frame (invSqrtTwo • (x + y))
          - OP.frame (invSqrtTwo • (Complex.I • (x - y)))) / 2 * e.re
        - crossTerm OP.frame (invSqrtTwo • (x + y))
          (invSqrtTwo • (Complex.I • (x - y))) * e.im := by
  set w := invSqrtTwo • (x + y) with hw
  set w' := invSqrtTwo • (Complex.I • (x - y)) with hw'
  obtain ⟨z, hz, hz2⟩ := exists_sq_eq_of_norm_one (e := conj e) (by simpa using he)
  have hzconj : conj z ^ 2 = e := by
    rw [← Complex.conj_conj e, ← hz2, map_pow]
  have hzz : z.re ^ 2 + z.im ^ 2 = 1 := by
    have := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at this
    nlinarith
  have hcomb := equator_combination x y hz
  rw [hzconj] at hcomb
  have hval : OP.frame (invSqrtTwo • (x + e • y))
      = OP.frame w * z.re ^ 2 + OP.frame w' * z.im ^ 2
        + 2 * z.re * z.im * crossTerm OP.frame w w' := by
    rw [← OP.frame_smul hz, ← hcomb]
    exact hreg w w' (orthonormal_equator hxy) z.re z.im hzz
  have hweight := OP.frame_add_frame_eq hxy (orthonormal_equator hxy) (rankOne_equator x y)
  have hey : OP.frame (e • y) = OP.frame y := OP.frame_smul he y
  -- `e = conj z ^ 2`: `Re e = re² − im²`, `Im e = −2 re im`
  have hre : e.re = z.re ^ 2 - z.im ^ 2 := by
    rw [← hzconj]; simp [sq, Complex.mul_re]
  have him : e.im = -(2 * z.re * z.im) := by
    rw [← hzconj]; simp [sq, Complex.mul_im]; ring
  rw [crossTerm, hval, hey, hre, him]
  have hw2 : OP.frame w' = OP.frame x + OP.frame y - OP.frame w := by linarith
  rw [hw2]
  linear_combination (OP.frame x + OP.frame y) / 2 * hzz
end Gleason.ProjectionPackage
