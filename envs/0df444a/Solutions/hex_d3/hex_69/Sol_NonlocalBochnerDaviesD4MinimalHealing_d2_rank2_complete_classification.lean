-- Prove2me | solution 1 for NonlocalBochnerDaviesD4MinimalHealing.d2_rank2_complete_classification
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:06:23.787198+00:00
-- url     : https://prove2.me/submissions/c5913216-c53d-4058-bc03-4ef2b468c8e6

import Definitions.hex_94.hex_71.Def_NonlocalBochnerDaviesD4MinimalHealing_8Z980X
import Theorems.hex_32.hex_4f.Thm_NonlocalBochnerDaviesD4MinimalHealing_sq_nonneg_int

open NonlocalBochnerDaviesD4MinimalHealing NonlocalBochnerDaviesD4MinimalHealing.ZI NonlocalBochnerDaviesD4MinimalHealing.Mat2 NonlocalBochnerDaviesD4MinimalHealing.Mat3

theorem solution (pr pi qr qi d0 d1 : Int) :
    let L : Mat2 := ⟨ZI.zero, ⟨pr, pi⟩, ⟨qr, qi⟩, ZI.zero⟩
    let LdL := Mat2.mul (Mat2.dag L) L
    let K0 : Mat2 := ⟨⟨d0, 0⟩, ZI.zero, ZI.zero, ⟨d1, 0⟩⟩
    let E01 : Mat2 := ⟨ZI.zero, ⟨1, 0⟩, ZI.zero, ZI.zero⟩
    let E10 : Mat2 := ⟨ZI.zero, ZI.zero, ⟨1, 0⟩, ZI.zero⟩
    let c01 := Mat2.comm K0 E01
    let c10 := Mat2.comm K0 E10
    -- (1) L^* L is strictly diagonal with nonnegative diagonal entries:
    LdL.m01 = ZI.zero ∧ LdL.m10 = ZI.zero ∧
    LdL.m00 = ⟨qr * qr + qi * qi, 0⟩ ∧ LdL.m11 = ⟨pr * pr + pi * pi, 0⟩ ∧
    0 ≤ LdL.m00.re ∧ 0 ≤ LdL.m11.re ∧
    -- (2) [K_0, E_01] = (d0 - d1)*E_01 and [K_0, E_10] = (d1 - d0)*E_10:
    c01 = ⟨ZI.zero, ⟨d0 - d1, 0⟩, ZI.zero, ZI.zero⟩ ∧
    c10 = ⟨ZI.zero, ZI.zero, ⟨d1 - d0, 0⟩, ZI.zero⟩ ∧
    -- (3) Gauge generators for B_2 = span{sigma_z, E_01} span su(2) (3x3 det = -2 != 0):
    let sz : Mat2 := ⟨⟨1, 0⟩, ZI.zero, ZI.zero, ⟨-1, 0⟩⟩
    let Gz : Mat2 := ⟨ZI.add (Mat2.dag sz).m00 sz.m00, ZI.add (Mat2.dag sz).m01 sz.m01,
                      ZI.add (Mat2.dag sz).m10 sz.m10, ZI.add (Mat2.dag sz).m11 sz.m11⟩
    let Gx : Mat2 := ⟨ZI.add (Mat2.dag E01).m00 E01.m00, ZI.add (Mat2.dag E01).m01 E01.m01,
                      ZI.add (Mat2.dag E01).m10 E01.m10, ZI.add (Mat2.dag E01).m11 E01.m11⟩
    let Gy : Mat2 := ⟨ZI.mulI (ZI.sub (Mat2.dag E01).m00 E01.m00), ZI.mulI (ZI.sub (Mat2.dag E01).m01 E01.m01),
                      ZI.mulI (ZI.sub (Mat2.dag E01).m10 E01.m10), ZI.mulI (ZI.sub (Mat2.dag E01).m11 E01.m11)⟩
    Gz.m00.re * (Gx.m01.re * Gy.m01.im - Gx.m01.im * Gy.m01.re) = -2 := by
  have h1 : 0 ≤ qr * qr := sq_nonneg_int qr
  have h2 : 0 ≤ qi * qi := sq_nonneg_int qi
  have h3 : 0 ≤ pr * pr := sq_nonneg_int pr
  have h4 : 0 ≤ pi * pi := sq_nonneg_int pi
  simp only [Mat2.mul, Mat2.dag, Mat2.comm, Mat2.sub, ZI.add, ZI.sub, ZI.mul, ZI.conj, ZI.mulI, ZI.zero]
  refine ⟨by grind, by grind, by grind, by grind, ?_, ?_, by grind, by grind, by decide⟩
  · have heq : 0 * 0 - -0 * 0 + (qr * qr - -qi * qi) = qr * qr + qi * qi := by grind
    omega
  · have heq : pr * pr - -pi * pi + (0 * 0 - -0 * 0) = pr * pr + pi * pi := by grind
    omega
