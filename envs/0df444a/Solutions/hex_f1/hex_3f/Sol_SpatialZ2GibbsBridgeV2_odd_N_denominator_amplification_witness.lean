-- Prove2me | solution 1 for SpatialZ2GibbsBridgeV2.odd_N_denominator_amplification_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:56:30.671139+00:00
-- url     : https://prove2.me/submissions/8604e9b3-13bd-4e4d-9e3e-e28510fff450

import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964
import Theorems.hex_c7.hex_75.Thm_SpatialZ2GibbsBridgeV2_dot_matPowVec_symm
import Theorems.hex_39.hex_00.Thm_SpatialZ2GibbsBridgeV2_mul_pair_swap
import Theorems.hex_e3.hex_68.Thm_SpatialZ2GibbsBridgeV2_sq_nonneg

open SpatialZ2GibbsBridgeV2

theorem solution
    (epsNum epsDen deltaNum deltaDen M : Int)
    (_hepsPos : 0 < epsNum) (hepsHalf : 2 * epsNum < epsDen)
    (hdPos : 0 < deltaNum) (hdLt : deltaNum < deltaDen)
    (hAmpl : epsDen * ((deltaNum + deltaDen) * (deltaNum + deltaDen)) >
      2 * M * dot 2 (oddWitnessDressing deltaNum deltaDen)
        (matPowVec 2 (oddWitnessKernel epsNum epsDen) 1 (oddWitnessDressing deltaNum deltaDen))) :
    let K := oddWitnessKernel epsNum epsDen
    let s := oddWitnessDressing deltaNum deltaDen
    let A := oddWitnessObs deltaNum deltaDen
    let u := mulVec s A
    let c0Sq := (deltaNum + deltaDen) * (deltaNum + deltaDen)
    let rNum := epsDen - 2 * epsNum
    let z1 := dot 2 s (matPowVec 2 K 1 s)
    let z2 := dot 2 s (matPowVec 2 K 2 s)
    let negE1Num := -(dot 2 u (matPowVec 2 K 1 u))
    let naiveScale := 2 * (deltaNum * deltaDen) * (deltaNum * deltaDen) * rNum
    dot 2 (fun _ => 1) u = 0 ∧
    2 * z1 = c0Sq * epsDen - (deltaDen - deltaNum) * (deltaDen - deltaNum) * rNum ∧
    negE1Num = naiveScale ∧
    2 * z2 = c0Sq * epsDen * epsDen + (deltaDen - deltaNum) * (deltaDen - deltaNum) * rNum * rNum ∧
    2 * z2 ≥ c0Sq * epsDen * epsDen ∧
    negE1Num * c0Sq * epsDen > 2 * M * z1 * naiveScale := by
  dsimp only
  have hSymK : ∀ i j, oddWitnessKernel epsNum epsDen i j = oddWitnessKernel epsNum epsDen j i := by
    intro i j
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> rfl
  have hOrth : dot 2 (fun _ => 1) (mulVec (oddWitnessDressing deltaNum deltaDen) (oddWitnessObs deltaNum deltaDen)) = 0 := by
    simp only [dot, sumRange, mulVec, oddWitnessDressing, oddWitnessObs]
    rw [Int.one_mul, Int.one_mul, Int.mul_neg, Int.mul_comm deltaDen deltaNum]
    omega
  have hTwoVec : ∀ x y : Int, 2 * (x * x + y * y) = (x + y) * (x + y) + (x - y) * (x - y) := by
    intro x y
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    have hxy : y * x = x * y := Int.mul_comm y x
    rw [hxy]
    omega
  have hZ1Id : 2 * dot 2 (oddWitnessDressing deltaNum deltaDen)
      (matPowVec 2 (oddWitnessKernel epsNum epsDen) 1 (oddWitnessDressing deltaNum deltaDen)) =
      (deltaNum + deltaDen) * (deltaNum + deltaDen) * epsDen -
      (deltaDen - deltaNum) * (deltaDen - deltaNum) * (epsDen - 2 * epsNum) := by
    simp only [dot, matPowVec, matVec, sumRange, oddWitnessKernel, oddWitnessDressing, Int.zero_add]
    let a := deltaNum
    let b := deltaDen
    let e1 := epsNum
    let e2 := epsDen
    change 2 * (a * (e1 * a + (e2 - e1) * b) + b * ((e2 - e1) * a + e1 * b)) =
      (a + b) * (a + b) * e2 - (b - a) * (b - a) * (e2 - 2 * e1)
    have ht1 : a * (e1 * a) = e1 * (a * a) := by
      rw [← Int.mul_assoc a e1 a, Int.mul_comm a e1, Int.mul_assoc]
    have ht2 : a * ((e2 - e1) * b) = e2 * (a * b) - e1 * (a * b) := by
      rw [Int.sub_mul, Int.mul_sub, ← Int.mul_assoc a e2 b, Int.mul_comm a e2, Int.mul_assoc,
          ← Int.mul_assoc a e1 b, Int.mul_comm a e1, Int.mul_assoc]
    have ht3 : b * ((e2 - e1) * a) = e2 * (a * b) - e1 * (a * b) := by
      rw [Int.sub_mul, Int.mul_sub, ← Int.mul_assoc b e2 a, Int.mul_comm b e2, Int.mul_assoc, Int.mul_comm b a,
          ← Int.mul_assoc b e1 a, Int.mul_comm b e1, Int.mul_assoc, Int.mul_comm b a]
    have ht4 : b * (e1 * b) = e1 * (b * b) := by
      rw [← Int.mul_assoc b e1 b, Int.mul_comm b e1, Int.mul_assoc]
    have hL : 2 * (a * (e1 * a + (e2 - e1) * b) + b * ((e2 - e1) * a + e1 * b)) =
        2 * (e1 * (a * a)) + 2 * (e1 * (b * b)) + 4 * (e2 * (a * b)) - 4 * (e1 * (a * b)) := by
      simp only [Int.mul_add]
      rw [ht1, ht2, ht3, ht4]
      omega
    have hP1 : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]; omega
    have hP2 : (b - a) * (b - a) = b * b - 2 * (a * b) + a * a := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm b a]; omega
    have hP2e1 : (b - a) * (b - a) * (2 * e1) =
        2 * (e1 * (b * b)) - 4 * (e1 * (a * b)) + 2 * (e1 * (a * a)) := by
      rw [hP2, Int.add_mul, Int.sub_mul]
      have haa : (a * a) * (2 * e1) = 2 * (e1 * (a * a)) := by
        rw [Int.mul_comm (a * a) (2 * e1), Int.mul_assoc 2 e1 (a * a)]
      have hbb : (b * b) * (2 * e1) = 2 * (e1 * (b * b)) := by
        rw [Int.mul_comm (b * b) (2 * e1), Int.mul_assoc 2 e1 (b * b)]
      have hab : (2 * (a * b)) * (2 * e1) = 4 * (e1 * (a * b)) := by
        rw [mul_pair_swap 2 (a * b) 2 e1, Int.mul_comm (a * b) e1]; omega
      rw [haa, hbb, hab]
    have hDiffe2 : (a + b) * (a + b) * e2 - (b - a) * (b - a) * e2 = 4 * (e2 * (a * b)) := by
      rw [← Int.sub_mul, hP1, hP2]
      have hmid : a * a + 2 * (a * b) + b * b - (b * b - 2 * (a * b) + a * a) = 4 * (a * b) := by omega
      rw [hmid, Int.mul_comm (4 * (a * b)) e2, ← Int.mul_assoc e2 4 (a * b), Int.mul_comm e2 4, Int.mul_assoc 4 e2 (a * b)]
    have hR : (a + b) * (a + b) * e2 - (b - a) * (b - a) * (e2 - 2 * e1) =
        2 * (e1 * (a * a)) + 2 * (e1 * (b * b)) + 4 * (e2 * (a * b)) - 4 * (e1 * (a * b)) := by
      rw [Int.mul_sub ((b - a) * (b - a)) e2 (2 * e1)]
      have htmp : (a + b) * (a + b) * e2 - ((b - a) * (b - a) * e2 - (b - a) * (b - a) * (2 * e1)) =
          ((a + b) * (a + b) * e2 - (b - a) * (b - a) * e2) + (b - a) * (b - a) * (2 * e1) := by omega
      rw [htmp, hDiffe2, hP2e1]
      omega
    rw [hL, hR]
  have hE1 : -(dot 2 (mulVec (oddWitnessDressing deltaNum deltaDen) (oddWitnessObs deltaNum deltaDen))
      (matPowVec 2 (oddWitnessKernel epsNum epsDen) 1
        (mulVec (oddWitnessDressing deltaNum deltaDen) (oddWitnessObs deltaNum deltaDen)))) =
      2 * (deltaNum * deltaDen) * (deltaNum * deltaDen) * (epsDen - 2 * epsNum) := by
    simp only [dot, matPowVec, matVec, sumRange, mulVec, oddWitnessKernel, oddWitnessDressing, oddWitnessObs, Int.zero_add]
    have hu1 : deltaDen * -deltaNum = -(deltaNum * deltaDen) := by
      rw [Int.mul_neg, Int.mul_comm deltaDen deltaNum]
    rw [hu1]
    have hE1Aux : ∀ q d1 d2 : Int,
        -(q * (d1 * q + (d2 - d1) * -q) + -q * ((d2 - d1) * q + d1 * -q)) = 2 * q * q * (d2 - 2 * d1) := by
      intro q d1 d2
      have hk1 : q * (d1 * q) = d1 * (q * q) := by
        rw [← Int.mul_assoc q d1 q, Int.mul_comm q d1, Int.mul_assoc]
      have hk2 : q * ((d2 - d1) * -q) = -(d2 * (q * q) - d1 * (q * q)) := by
        rw [Int.mul_neg, Int.mul_neg, Int.sub_mul, Int.mul_sub,
            ← Int.mul_assoc q d2 q, Int.mul_comm q d2, Int.mul_assoc,
            ← Int.mul_assoc q d1 q, Int.mul_comm q d1, Int.mul_assoc]
      have hk3 : (-q) * ((d2 - d1) * q) = -(d2 * (q * q) - d1 * (q * q)) := by
        rw [Int.neg_mul, Int.sub_mul, Int.mul_sub,
            ← Int.mul_assoc q d2 q, Int.mul_comm q d2, Int.mul_assoc,
            ← Int.mul_assoc q d1 q, Int.mul_comm q d1, Int.mul_assoc]
      have hk4 : (-q) * (d1 * -q) = d1 * (q * q) := by
        rw [Int.neg_mul, Int.mul_neg, Int.mul_neg, Int.neg_neg, hk1]
      have hr : 2 * q * q * (d2 - 2 * d1) = 2 * (d2 * (q * q)) - 4 * (d1 * (q * q)) := by
        have hr1 : 2 * (q * q) * d2 = 2 * (d2 * (q * q)) := by
          rw [Int.mul_comm (2 * (q * q)) d2, ← Int.mul_assoc d2 2 (q * q),
              Int.mul_comm d2 2, Int.mul_assoc 2 d2 (q * q)]
        have hr2 : 2 * (q * q) * (2 * d1) = 4 * (d1 * (q * q)) := by
          rw [mul_pair_swap 2 (q * q) 2 d1]
          have h22 : (2 : Int) * 2 = 4 := rfl
          rw [h22, Int.mul_comm (q * q) d1]
        rw [Int.mul_assoc 2 q q, Int.mul_sub, hr1, hr2]
      rw [Int.mul_add, Int.mul_add, hk1, hk2, hk3, hk4, hr]
      omega
    exact hE1Aux (deltaNum * deltaDen) epsNum epsDen
  have hZ2Id : 2 * dot 2 (oddWitnessDressing deltaNum deltaDen)
      (matPowVec 2 (oddWitnessKernel epsNum epsDen) 2 (oddWitnessDressing deltaNum deltaDen)) =
      (deltaNum + deltaDen) * (deltaNum + deltaDen) * epsDen * epsDen +
      (deltaDen - deltaNum) * (deltaDen - deltaNum) * (epsDen - 2 * epsNum) * (epsDen - 2 * epsNum) := by
    have hstep : dot 2 (oddWitnessDressing deltaNum deltaDen)
        (matPowVec 2 (oddWitnessKernel epsNum epsDen) 2 (oddWitnessDressing deltaNum deltaDen)) =
        normSq 2 (matVec 2 (oddWitnessKernel epsNum epsDen) (oddWitnessDressing deltaNum deltaDen)) := by
      change dot 2 (oddWitnessDressing deltaNum deltaDen)
          (matPowVec 2 (oddWitnessKernel epsNum epsDen) 1
            (matVec 2 (oddWitnessKernel epsNum epsDen) (oddWitnessDressing deltaNum deltaDen))) =
        dot 2 (matPowVec 2 (oddWitnessKernel epsNum epsDen) 1 (oddWitnessDressing deltaNum deltaDen))
          (matVec 2 (oddWitnessKernel epsNum epsDen) (oddWitnessDressing deltaNum deltaDen))
      exact dot_matPowVec_symm 2 (oddWitnessKernel epsNum epsDen) hSymK 1
        (oddWitnessDressing deltaNum deltaDen)
        (matVec 2 (oddWitnessKernel epsNum epsDen) (oddWitnessDressing deltaNum deltaDen))
    rw [hstep]
    simp only [normSq, dot, matVec, sumRange, oddWitnessKernel, oddWitnessDressing, Int.zero_add]
    let v0 := epsNum * deltaNum + (epsDen - epsNum) * deltaDen
    let v1 := (epsDen - epsNum) * deltaNum + epsNum * deltaDen
    change 2 * (v0 * v0 + v1 * v1) = _
    rw [hTwoVec v0 v1]
    have hsum : v0 + v1 = (deltaNum + deltaDen) * epsDen := by
      dsimp only [v0, v1]
      rw [Int.sub_mul, Int.sub_mul, Int.add_mul, Int.mul_comm deltaNum epsDen, Int.mul_comm deltaDen epsDen]
      omega
    have hdiff : v0 - v1 = (deltaDen - deltaNum) * (epsDen - 2 * epsNum) := by
      dsimp only [v0, v1]
      have hb2 : deltaDen * (2 * epsNum) = 2 * (epsNum * deltaDen) := by
        rw [← Int.mul_assoc deltaDen 2 epsNum, Int.mul_comm deltaDen 2,
            Int.mul_assoc 2 deltaDen epsNum, Int.mul_comm deltaDen epsNum]
      have ha2 : deltaNum * (2 * epsNum) = 2 * (epsNum * deltaNum) := by
        rw [← Int.mul_assoc deltaNum 2 epsNum, Int.mul_comm deltaNum 2,
            Int.mul_assoc 2 deltaNum epsNum, Int.mul_comm deltaNum epsNum]
      rw [Int.sub_mul, Int.sub_mul, Int.sub_mul, Int.mul_sub, Int.mul_sub]
      rw [Int.mul_comm deltaDen epsDen, Int.mul_comm deltaNum epsDen, hb2, ha2]
      omega
    rw [hsum, hdiff, mul_pair_swap (deltaNum + deltaDen) epsDen (deltaNum + deltaDen) epsDen,
        mul_pair_swap (deltaDen - deltaNum) (epsDen - 2 * epsNum) (deltaDen - deltaNum) (epsDen - 2 * epsNum)]
    rw [← Int.mul_assoc ((deltaNum + deltaDen) * (deltaNum + deltaDen)) epsDen epsDen,
        ← Int.mul_assoc ((deltaDen - deltaNum) * (deltaDen - deltaNum)) (epsDen - 2 * epsNum) (epsDen - 2 * epsNum)]
  have hZ2Ge : 2 * dot 2 (oddWitnessDressing deltaNum deltaDen)
      (matPowVec 2 (oddWitnessKernel epsNum epsDen) 2 (oddWitnessDressing deltaNum deltaDen)) ≥
      (deltaNum + deltaDen) * (deltaNum + deltaDen) * epsDen * epsDen := by
    rw [hZ2Id]
    have hsqd : 0 ≤ (deltaDen - deltaNum) * (deltaDen - deltaNum) := sq_nonneg _
    have hsqr : 0 ≤ (epsDen - 2 * epsNum) * (epsDen - 2 * epsNum) := sq_nonneg _
    have hp : 0 ≤ (deltaDen - deltaNum) * (deltaDen - deltaNum) * (epsDen - 2 * epsNum) * (epsDen - 2 * epsNum) := by
      rw [Int.mul_assoc ((deltaDen - deltaNum) * (deltaDen - deltaNum)) (epsDen - 2 * epsNum) (epsDen - 2 * epsNum)]
      exact Int.mul_nonneg hsqd hsqr
    omega
  have hNaivePos : 0 < 2 * (deltaNum * deltaDen) * (deltaNum * deltaDen) * (epsDen - 2 * epsNum) := by
    have hd2 : 0 < deltaNum * deltaDen := Int.mul_pos hdPos (by omega)
    have hd2sq : 0 < (deltaNum * deltaDen) * (deltaNum * deltaDen) := Int.mul_pos hd2 hd2
    have hrp : 0 < epsDen - 2 * epsNum := by omega
    have hp1 : 0 < 2 * ((deltaNum * deltaDen) * (deltaNum * deltaDen)) := by omega
    rw [Int.mul_assoc 2 (deltaNum * deltaDen) (deltaNum * deltaDen)]
    exact Int.mul_pos hp1 hrp
  have hAmplFinal : -(dot 2 (mulVec (oddWitnessDressing deltaNum deltaDen) (oddWitnessObs deltaNum deltaDen))
      (matPowVec 2 (oddWitnessKernel epsNum epsDen) 1
        (mulVec (oddWitnessDressing deltaNum deltaDen) (oddWitnessObs deltaNum deltaDen)))) *
      ((deltaNum + deltaDen) * (deltaNum + deltaDen)) * epsDen >
      2 * M * dot 2 (oddWitnessDressing deltaNum deltaDen)
        (matPowVec 2 (oddWitnessKernel epsNum epsDen) 1 (oddWitnessDressing deltaNum deltaDen)) *
        (2 * (deltaNum * deltaDen) * (deltaNum * deltaDen) * (epsDen - 2 * epsNum)) := by
    rw [hE1]
    have hMul := Int.mul_lt_mul_of_pos_right hAmpl hNaivePos
    have hOrd : (epsDen * ((deltaNum + deltaDen) * (deltaNum + deltaDen))) *
        (2 * (deltaNum * deltaDen) * (deltaNum * deltaDen) * (epsDen - 2 * epsNum)) =
        (2 * (deltaNum * deltaDen) * (deltaNum * deltaDen) * (epsDen - 2 * epsNum)) *
        ((deltaNum + deltaDen) * (deltaNum + deltaDen)) * epsDen := by
      rw [Int.mul_comm (epsDen * ((deltaNum + deltaDen) * (deltaNum + deltaDen))),
          Int.mul_comm epsDen ((deltaNum + deltaDen) * (deltaNum + deltaDen)),
          ← Int.mul_assoc]
    rw [← hOrd]
    exact hMul
  exact ⟨hOrth, hZ1Id, hE1, hZ2Id, hZ2Ge, hAmplFinal⟩
