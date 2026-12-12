-- Prove2me | solution 1 for OV99.n6_three_basis_E2_E4_E6_from_vectors
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:58:37.996485+00:00
-- url     : https://prove2.me/submissions/df3c54ec-2401-4695-b28d-db05d395a48c

import Definitions.hex_30.hex_75.Def_OV99MajoranaBlochSICMUBFock_98Y83V
import Theorems.hex_d0.hex_56.Thm_OV99_dot3_neg_left
import Theorems.hex_6d.hex_71.Thm_OV99_dot3_neg_right
import Theorems.hex_30.hex_2b.Thm_OV99_ring_eq_of_norm

open OV99 OV99.RExpr OV99.GaussInt OV99.Vec3

theorem solution (u1 u2 u3 : Vec3) (L2 : Int)
    (h1 : dot3 u1 u1 = L2) (h2 : dot3 u2 u2 = L2) (h3 : dot3 u3 u3 = L2) :
    let b0 := u1; let b1 := Vec3.neg u1
    let b2 := u2; let b3 := Vec3.neg u2
    let b4 := u3; let b5 := Vec3.neg u3
    let x := dot3 u1 u2; let y := dot3 u1 u3; let z := dot3 u2 u3
    let s2 := x * x + y * y + z * z
    let e2 := E2_list [b0, b1, b2, b3, b4, b5]
    let e4 := E4_6 b0 b1 b2 b3 b4 b5
    let e6 := E6_6 b0 b1 b2 b3 b4 b5
    let P4 := 315 * L2 * L2 * L2 + 105 * L2 * L2 * e2 + 21 * L2 * e4 + 3 * e6
    let S1 := 135 * L2 * L2 * L2 + 30 * L2 * L2 * e2 + 3 * L2 * e4
    e2 = -3 * L2 ∧
    e4 = 3 * L2 * L2 + 2 * s2 ∧
    e6 = -(L2 * L2 * L2) - 2 * L2 * s2 - 8 * (x * y * z) ∧
    18 * P4 - 20 * S1 = 48 * (11 * L2 * s2 - 9 * (x * y * z)) := by
  have he2 : E2_list [u1, Vec3.neg u1, u2, Vec3.neg u2, u3, Vec3.neg u3] = -3 * L2 := by
    simp only [E2_list, List.foldl, dot3_neg_left, dot3_neg_right, h1, h2, h3]
    omega
  have he4 : E4_6 u1 (Vec3.neg u1) u2 (Vec3.neg u2) u3 (Vec3.neg u3) =
      3 * L2 * L2 + 2 * (dot3 u1 u2 * dot3 u1 u2 + dot3 u1 u3 * dot3 u1 u3 + dot3 u2 u3 * dot3 u2 u3) := by
    unfold E4_6 match4
    simp only [dot3_neg_left, dot3_neg_right, h1, h2, h3, Int.neg_mul, Int.mul_neg, Int.neg_neg]
    have hL2 : 3 * L2 * L2 = 3 * (L2 * L2) := Int.mul_assoc 3 L2 L2
    have hxy : dot3 u1 u3 * dot3 u1 u2 = dot3 u1 u2 * dot3 u1 u3 := Int.mul_comm _ _
    have hxz : dot3 u2 u3 * dot3 u1 u2 = dot3 u1 u2 * dot3 u2 u3 := Int.mul_comm _ _
    have hyz : dot3 u2 u3 * dot3 u1 u3 = dot3 u1 u3 * dot3 u2 u3 := Int.mul_comm _ _
    omega
  have he6 : E6_6 u1 (Vec3.neg u1) u2 (Vec3.neg u2) u3 (Vec3.neg u3) =
      -(L2 * L2 * L2) - 2 * L2 * (dot3 u1 u2 * dot3 u1 u2 + dot3 u1 u3 * dot3 u1 u3 + dot3 u2 u3 * dot3 u2 u3)
      - 8 * (dot3 u1 u2 * dot3 u1 u3 * dot3 u2 u3) := by
    unfold E6_6 match4
    simp only [dot3_neg_left, dot3_neg_right, h1, h2, h3, Int.neg_mul, Int.mul_neg, Int.neg_neg,
               Int.mul_add, Int.mul_assoc]
    have h1x : dot3 u1 u2 * (dot3 u1 u2 * L2) = L2 * (dot3 u1 u2 * dot3 u1 u2) := by
      rw [← Int.mul_assoc, Int.mul_comm _ L2]
    have h1y : dot3 u1 u3 * (dot3 u1 u3 * L2) = L2 * (dot3 u1 u3 * dot3 u1 u3) := by
      rw [← Int.mul_assoc, Int.mul_comm _ L2]
    have h1z : dot3 u1 u2 * (dot3 u2 u3 * dot3 u1 u3) = dot3 u1 u2 * (dot3 u1 u3 * dot3 u2 u3) := by
      rw [Int.mul_comm (dot3 u2 u3) (dot3 u1 u3)]
    have h2z : dot3 u1 u3 * (dot3 u1 u2 * dot3 u2 u3) = dot3 u1 u2 * (dot3 u1 u3 * dot3 u2 u3) := by
      rw [Int.mul_left_comm]
    have h3z : dot3 u1 u3 * (dot3 u2 u3 * dot3 u1 u2) = dot3 u1 u2 * (dot3 u1 u3 * dot3 u2 u3) := by
      rw [Int.mul_comm (dot3 u2 u3) (dot3 u1 u2), Int.mul_left_comm]
    have h2L : 2 * L2 * (dot3 u1 u2 * dot3 u1 u2 + dot3 u1 u3 * dot3 u1 u3 + dot3 u2 u3 * dot3 u2 u3) =
        2 * (L2 * (dot3 u1 u2 * dot3 u1 u2)) + 2 * (L2 * (dot3 u1 u3 * dot3 u1 u3)) +
        2 * (L2 * (dot3 u2 u3 * dot3 u2 u3)) := by
      simp only [Int.mul_add, Int.mul_assoc]
    have hL3 : L2 * (L2 * L2) = L2 * L2 * L2 := (Int.mul_assoc L2 L2 L2).symm
    omega
  dsimp only
  refine ⟨he2, he4, he6, ?_⟩
  rw [he2, he4, he6]
  let env : Nat → Int
    | 0 => L2
    | 1 => dot3 u1 u2 * dot3 u1 u2 + dot3 u1 u3 * dot3 u1 u3 + dot3 u2 u3 * dot3 u2 u3
    | 2 => dot3 u1 u2 * dot3 u1 u3 * dot3 u2 u3 | _ => 0
  let vL := RExpr.var 0; let vs2 := RExpr.var 1; let vxyz := RExpr.var 2
  let a := RExpr.add; let s := RExpr.sub; let m := RExpr.mul; let ng := RExpr.neg
  let e2e := m (RExpr.const (-3)) vL
  let e4e := a (m (m (RExpr.const 3) vL) vL) (m (RExpr.const 2) vs2)
  let e6e := s (s (ng (m (m vL vL) vL)) (m (m (RExpr.const 2) vL) vs2)) (m (RExpr.const 8) vxyz)
  let p4 := a (a (a (m (m (m (RExpr.const 315) vL) vL) vL) (m (m (m (RExpr.const 105) vL) vL) e2e))
                 (m (m (RExpr.const 21) vL) e4e)) (m (RExpr.const 3) e6e)
  let s1 := a (a (m (m (m (RExpr.const 135) vL) vL) vL) (m (m (m (RExpr.const 30) vL) vL) e2e))
                 (m (m (RExpr.const 3) vL) e4e)
  let eL := s (m (RExpr.const 18) p4) (m (RExpr.const 20) s1)
  let eR := m (RExpr.const 48) (s (m (m (RExpr.const 11) vL) vs2) (m (RExpr.const 9) vxyz))
  exact ring_eq_of_norm env eL eR (by decide)
