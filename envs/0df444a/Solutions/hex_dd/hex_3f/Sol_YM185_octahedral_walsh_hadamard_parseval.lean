-- Prove2me | solution 1 for YM185.octahedral_walsh_hadamard_parseval
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:49:36.606284+00:00
-- url     : https://prove2.me/submissions/4b9758e6-3412-423a-b15f-9d2e87d4f4d2

import Definitions.hex_a0.hex_ec.Def_Core_9VDV91
import Theorems.hex_e9.hex_0d.Thm_YM185_nat_add_ac4
import Theorems.hex_21.hex_f2.Thm_YM185_nat_add_right_cancel_c
import Theorems.hex_c3.hex_2c.Thm_YM185_nat_double
import Theorems.hex_97.hex_11.Thm_YM185_nat_mul_assoc_c
import Theorems.hex_9f.hex_2c.Thm_YM185_nat_two_mul_add
import Theorems.hex_3e.hex_3d.Thm_YM185_z_butterfly

open YM185

theorem solution
    (a b c d e f g h : Z)
    (h_stokes : ((a.p + b.p) + (c.p + d.p)) + ((e.p + f.p) + (g.p + h.p)) =
                ((a.m + b.m) + (c.m + d.m)) + ((e.m + f.m) + (g.m + h.m))) :
    let p0 := zadd a b; let m0 := zsub a b
    let p1 := zadd c d; let m1 := zsub c d
    let p2 := zadd e f; let m2 := zsub e f
    let p3 := zadd g h; let m3 := zsub g h
    let u0 := zadd p0 p1; let u1 := zsub p0 p1; let u2 := zadd m0 m1; let u3 := zsub m0 m1
    let v0 := zadd p2 p3; let v1 := zsub p2 p3; let v2 := zadd m2 m3; let v3 := zsub m2 m3
    let S1   := zsub u0 v0
    let S2   := zadd u1 v1
    let S12  := zsub u1 v1
    let S3   := zadd u2 v2
    let S31  := zsub u2 v2
    let S23  := zadd u3 v3
    let S123 := zsub u3 v3
    let lhsP := (zsqP S1 + (zsqP S2 + zsqP S12)) + ((zsqP S3 + zsqP S31) + (zsqP S23 + zsqP S123))
    let lhsN := (zsqN S1 + (zsqN S2 + zsqN S12)) + ((zsqN S3 + zsqN S31) + (zsqN S23 + zsqN S123))
    let rhsP := 8 * (((zsqP a + zsqP b) + (zsqP c + zsqP d)) + ((zsqP e + zsqP f) + (zsqP g + zsqP h)))
    let rhsN := 8 * (((zsqN a + zsqN b) + (zsqN c + zsqN d)) + ((zsqN e + zsqN f) + (zsqN g + zsqN h)))
    lhsP + rhsN = rhsP + lhsN := by
  let p0 := zadd a b; let m0 := zsub a b
  let p1 := zadd c d; let m1 := zsub c d
  let p2 := zadd e f; let m2 := zsub e f
  let p3 := zadd g h; let m3 := zsub g h
  let u0 := zadd p0 p1; let u1 := zsub p0 p1; let u2 := zadd m0 m1; let u3 := zsub m0 m1
  let v0 := zadd p2 p3; let v1 := zsub p2 p3; let v2 := zadd m2 m3; let v3 := zsub m2 m3
  -- Combine pairs of balanced equations (P1 + N2 = P2 + N1):
  have addEq : ∀ P1 N1 P2 N2 Q1 M1 Q2 M2 : Nat,
      P1 + N2 = P2 + N1 → Q1 + M2 = Q2 + M1 →
      (P1 + Q1) + (N2 + M2) = (P2 + Q2) + (N1 + M1) := fun P1 N1 P2 N2 Q1 M1 Q2 M2 e1 e2 =>
    Eq.trans (nat_add_ac4 P1 Q1 N2 M2)
      (Eq.trans (e1 ▸ e2 ▸ rfl) (nat_add_ac4 P2 N1 Q2 M1))
  -- Stage 1:
  have s1a := addEq _ _ _ _ _ _ _ _ (z_butterfly u0 v0) (z_butterfly u1 v1)
  have s1b := addEq _ _ _ _ _ _ _ _ (z_butterfly u2 v2) (z_butterfly u3 v3)
  have s1  := addEq _ _ _ _ _ _ _ _ s1a s1b
  -- Stage 2:
  have s2a := addEq _ _ _ _ _ _ _ _ (z_butterfly p0 p1) (z_butterfly m0 m1)
  have s2b := addEq _ _ _ _ _ _ _ _ (z_butterfly p2 p3) (z_butterfly m2 m3)
  have s2  := addEq _ _ _ _ _ _ _ _ s2a s2b
  -- Stage 3:
  have s3a := addEq _ _ _ _ _ _ _ _ (z_butterfly a b) (z_butterfly c d)
  have s3b := addEq _ _ _ _ _ _ _ _ (z_butterfly e f) (z_butterfly g h)
  have s3  := addEq _ _ _ _ _ _ _ _ s3a s3b
  -- Helper: regroup Stage 1 RHS into 2 * (Stage 2 LHS) and Stage 2 RHS into 2 * (Stage 3 LHS):
  have rg4 : ∀ f : Z → Nat,
      (2 * (f u0 + f v0) + 2 * (f u1 + f v1)) + (2 * (f u2 + f v2) + 2 * (f u3 + f v3)) =
      2 * (((f u0 + f u1) + (f u2 + f u3)) + ((f v0 + f v1) + (f v2 + f v3))) := fun f =>
    Eq.trans (nat_two_mul_add (f u0 + f v0) (f u1 + f v1) ▸ nat_two_mul_add (f u2 + f v2) (f u3 + f v3) ▸ rfl)
      (Eq.trans (nat_two_mul_add _ _)
        (congrArg (2 * ·)
          (Eq.trans (congrArg (· + ((f u2 + f v2) + (f u3 + f v3))) (nat_add_ac4 (f u0) (f v0) (f u1) (f v1)))
            (Eq.trans (congrArg (((f u0 + f u1) + (f v0 + f v1)) + ·) (nat_add_ac4 (f u2) (f v2) (f u3) (f v3)))
              (nat_add_ac4 (f u0 + f u1) (f v0 + f v1) (f u2 + f u3) (f v2 + f v3))))))
  have rg4p : ∀ f : Z → Nat,
      (2 * (f p0 + f p1) + 2 * (f m0 + f m1)) + (2 * (f p2 + f p3) + 2 * (f m2 + f m3)) =
      2 * (((f p0 + f m0) + (f p1 + f m1)) + ((f p2 + f m2) + (f p3 + f m3))) := fun f =>
    Eq.trans (nat_two_mul_add (f p0 + f p1) (f m0 + f m1) ▸ nat_two_mul_add (f p2 + f p3) (f m2 + f m3) ▸ rfl)
      (Eq.trans (nat_two_mul_add _ _)
        (congrArg (2 * ·)
          (Eq.trans (congrArg (· + ((f p2 + f p3) + (f m2 + f m3))) (nat_add_ac4 (f p0) (f p1) (f m0) (f m1)))
            (congrArg (((f p0 + f m0) + (f p1 + f m1)) + ·) (nat_add_ac4 (f p2) (f p3) (f m2) (f m3))))))
  have rg4a : ∀ F : Z → Nat,
      (2 * (F a + F b) + 2 * (F c + F d)) + (2 * (F e + F f) + 2 * (F g + F h)) =
      2 * (((F a + F b) + (F c + F d)) + ((F e + F f) + (F g + F h))) := fun F =>
    Eq.trans (nat_two_mul_add (F a + F b) (F c + F d) ▸ nat_two_mul_add (F e + F f) (F g + F h) ▸ rfl)
      (nat_two_mul_add _ _)
  -- Chain A + B' = A' + B with B + C' = B' + C => A + C' = C + A' (using nat_add_right_cancel_c!):
  have chainEq : ∀ A1 A2 B1 B2 C1 C2 : Nat,
      A1 + B2 = B1 + A2 → B1 + C2 = C1 + B2 → A1 + C2 = C1 + A2 := fun A1 A2 B1 B2 C1 C2 e1 e2 =>
    have hsum : (A1 + C2) + (B1 + B2) = (C1 + A2) + (B1 + B2) := by
      have tL : (A1 + C2) + (B1 + B2) = (A1 + B2) + (B1 + C2) :=
        Eq.trans (congrArg ((A1 + C2) + ·) (Nat.add_comm B1 B2))
          (Eq.trans (nat_add_ac4 A1 C2 B2 B1) (congrArg ((A1 + B2) + ·) (Nat.add_comm C2 B1)))
      have tR : (B1 + A2) + (C1 + B2) = (C1 + A2) + (B1 + B2) :=
        Eq.trans (nat_add_ac4 B1 A2 C1 B2)
          (Eq.trans (congrArg (· + (A2 + B2)) (Nat.add_comm B1 C1))
            (Eq.trans (nat_add_ac4 C1 B1 A2 B2)
              (congrArg ((C1 + A2) + ·) rfl)))
      exact Eq.trans tL (Eq.trans (e1 ▸ e2 ▸ rfl) tR)
    nat_add_right_cancel_c (A1 + C2) (C1 + A2) (B1 + B2) hsum
  -- Scale a balanced equation by k:
  have scaleEq : ∀ k X1 X2 Y1 Y2 : Nat, X1 + Y2 = Y1 + X2 → k * X1 + k * Y2 = k * Y1 + k * X2 :=
    fun k X1 X2 Y1 Y2 e =>
      Eq.trans (Nat.mul_add k X1 Y2).symm (Eq.trans (congrArg (k * ·) e) (Nat.mul_add k Y1 X2))
  -- Apply rg4/rg4p/rg4a to s1, s2, s3:
  have s1' :
      (((zsqP (zadd u0 v0) + zsqP (zsub u0 v0)) + (zsqP (zadd u1 v1) + zsqP (zsub u1 v1))) +
       ((zsqP (zadd u2 v2) + zsqP (zsub u2 v2)) + (zsqP (zadd u3 v3) + zsqP (zsub u3 v3)))) +
      2 * (((zsqN u0 + zsqN u1) + (zsqN u2 + zsqN u3)) + ((zsqN v0 + zsqN v1) + (zsqN v2 + zsqN v3))) =
      2 * (((zsqP u0 + zsqP u1) + (zsqP u2 + zsqP u3)) + ((zsqP v0 + zsqP v1) + (zsqP v2 + zsqP v3))) +
      (((zsqN (zadd u0 v0) + zsqN (zsub u0 v0)) + (zsqN (zadd u1 v1) + zsqN (zsub u1 v1))) +
       ((zsqN (zadd u2 v2) + zsqN (zsub u2 v2)) + (zsqN (zadd u3 v3) + zsqN (zsub u3 v3)))) :=
    rg4 zsqN ▸ rg4 zsqP ▸ s1
  have s2' := scaleEq 2 _ _ _ _ (rg4p zsqN ▸ rg4p zsqP ▸ s2)
  have s3' := scaleEq 4 _ _ _ _ (rg4a zsqN ▸ rg4a zsqP ▸ s3)
  have h22 : ∀ t : Nat, 2 * (2 * t) = 4 * t := fun t => (nat_mul_assoc_c 2 2 t).symm
  have h42 : ∀ t : Nat, 4 * (2 * t) = 8 * t := fun t => (nat_mul_assoc_c 4 2 t).symm
  have s12 := chainEq _ _ _ _ _ _ s1' (h22 _ ▸ h22 _ ▸ s2')
  have s123 := chainEq _ _ _ _ _ _ s12 (h42 _ ▸ h42 _ ▸ s3')
  -- Now cancel zsqP (zadd u0 v0) = zsqN (zadd u0 v0) using h_stokes!
  have h0eq : zsqP (zadd u0 v0) = zsqN (zadd u0 v0) := by
    let Sp := ((a.p + b.p) + (c.p + d.p)) + ((e.p + f.p) + (g.p + h.p))
    let Sm := ((a.m + b.m) + (c.m + d.m)) + ((e.m + f.m) + (g.m + h.m))
    change Sp * Sp + Sm * Sm = 2 * (Sp * Sm)
    exact Eq.trans (congrArg (fun z => Sp * Sp + z * z) h_stokes.symm)
      (Eq.trans (nat_double (Sp * Sp)) (congrArg (fun z => 2 * (Sp * z)) h_stokes))
  let lhsP := (zsqP (zsub u0 v0) + (zsqP (zadd u1 v1) + zsqP (zsub u1 v1))) +
              ((zsqP (zadd u2 v2) + zsqP (zsub u2 v2)) + (zsqP (zadd u3 v3) + zsqP (zsub u3 v3)))
  let lhsN := (zsqN (zsub u0 v0) + (zsqN (zadd u1 v1) + zsqN (zsub u1 v1))) +
              ((zsqN (zadd u2 v2) + zsqN (zsub u2 v2)) + (zsqN (zadd u3 v3) + zsqN (zsub u3 v3)))
  let rhsP := 8 * (((zsqP a + zsqP b) + (zsqP c + zsqP d)) + ((zsqP e + zsqP f) + (zsqP g + zsqP h)))
  let rhsN := 8 * (((zsqN a + zsqN b) + (zsqN c + zsqN d)) + ((zsqN e + zsqN f) + (zsqN g + zsqN h)))
  have pullHead : ∀ f : Z → Nat,
      (((f (zadd u0 v0) + f (zsub u0 v0)) + (f (zadd u1 v1) + f (zsub u1 v1))) +
       ((f (zadd u2 v2) + f (zsub u2 v2)) + (f (zadd u3 v3) + f (zsub u3 v3)))) =
      f (zadd u0 v0) + ((f (zsub u0 v0) + (f (zadd u1 v1) + f (zsub u1 v1))) +
       ((f (zadd u2 v2) + f (zsub u2 v2)) + (f (zadd u3 v3) + f (zsub u3 v3)))) := fun f =>
    Eq.trans (congrArg (· + ((f (zadd u2 v2) + f (zsub u2 v2)) + (f (zadd u3 v3) + f (zsub u3 v3))))
      (Nat.add_assoc (f (zadd u0 v0)) (f (zsub u0 v0)) (f (zadd u1 v1) + f (zsub u1 v1))))
      (Nat.add_assoc (f (zadd u0 v0)) (f (zsub u0 v0) + (f (zadd u1 v1) + f (zsub u1 v1))) _)
  have h1 : (zsqP (zadd u0 v0) + lhsP) + rhsN = rhsP + (zsqN (zadd u0 v0) + lhsN) :=
    pullHead zsqP ▸ pullHead zsqN ▸ s123
  have h2 : (lhsP + rhsN) + zsqN (zadd u0 v0) = (rhsP + lhsN) + zsqN (zadd u0 v0) := by
    have tL : (lhsP + rhsN) + zsqN (zadd u0 v0) = (zsqP (zadd u0 v0) + lhsP) + rhsN :=
      Eq.trans (Nat.add_comm (lhsP + rhsN) (zsqN (zadd u0 v0)))
        (Eq.trans (Nat.add_assoc (zsqN (zadd u0 v0)) lhsP rhsN).symm
          (congrArg (fun z => (z + lhsP) + rhsN) h0eq.symm))
    have tR : rhsP + (zsqN (zadd u0 v0) + lhsN) = (rhsP + lhsN) + zsqN (zadd u0 v0) :=
      Eq.trans (congrArg (rhsP + ·) (Nat.add_comm (zsqN (zadd u0 v0)) lhsN))
        (Nat.add_assoc rhsP lhsN (zsqN (zadd u0 v0))).symm
    exact Eq.trans tL (Eq.trans h1 tR)
  exact nat_add_right_cancel_c (lhsP + rhsN) (rhsP + lhsN) (zsqN (zadd u0 v0)) h2
