-- Prove2me | solution 1 for QStab.Exterior.Wedge.certShard_05
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-17T06:12:53.319885+00:00
-- url     : https://prove2.me/submissions/c26327b0-5eaf-47f0-b534-7d29e7faf4af

import Definitions.hex_59.hex_c6.Def_QStab_Exterior_Poly3D_Kernel
import Definitions.hex_2a.hex_10.Def_QStab_Exterior_WedgeCert_S05

set_option autoImplicit false

namespace YuQ9.Exterior.HighRhoPoly3D.S05

open YuQ9.Cert.Poly3D
open YuQ9.Exterior.HighRhoPoly3D.S05

theorem leaf10_cm1_ok : checkPoly3D leaf10_cm1_spec leaf10_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=33, sq2=27, max_ctxBits=160

theorem leaf10_c0_ok : checkPoly3D leaf10_c0_spec leaf10_c0_cert = true := by
  decide +kernel

-- State c = 1: 1 leaves (0 Bern + 1 SOS), sq3=29, sq2=27, max_ctxBits=160

theorem leaf10_cp1_ok : checkPoly3D leaf10_cp1_spec leaf10_cp1_cert = true := by
  decide +kernel

-- State c = -1: 1 leaves (0 Bern + 1 SOS), sq3=36, sq2=28, max_ctxBits=160

theorem leaf23_cm1_ok : checkPoly3D leaf23_cm1_spec leaf23_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=31, sq2=27, max_ctxBits=160

theorem leaf23_c0_ok : checkPoly3D leaf23_c0_spec leaf23_c0_cert = true := by
  decide +kernel

-- State c = 1: 1 leaves (0 Bern + 1 SOS), sq3=26, sq2=28, max_ctxBits=160

theorem leaf23_cp1_ok : checkPoly3D leaf23_cp1_spec leaf23_cp1_cert = true := by
  decide +kernel

-- State c = -1: 1 leaves (0 Bern + 1 SOS), sq3=31, sq2=28, max_ctxBits=160

theorem leaf33_cm1_ok : checkPoly3D leaf33_cm1_spec leaf33_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=27, sq2=26, max_ctxBits=160

theorem leaf33_c0_ok : checkPoly3D leaf33_c0_spec leaf33_c0_cert = true := by
  decide +kernel

-- State c = 1: 1 leaves (0 Bern + 1 SOS), sq3=32, sq2=28, max_ctxBits=160

theorem leaf33_cp1_ok : checkPoly3D leaf33_cp1_spec leaf33_cp1_cert = true := by
  decide +kernel

-- State c = -1: 1 leaves (0 Bern + 1 SOS), sq3=33, sq2=28, max_ctxBits=160

theorem leaf37_cm1_ok : checkPoly3D leaf37_cm1_spec leaf37_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=29, sq2=27, max_ctxBits=160

theorem leaf37_c0_ok : checkPoly3D leaf37_c0_spec leaf37_c0_cert = true := by
  decide +kernel

-- State c = 1: 3 leaves (1 Bern + 2 SOS), sq3=53, sq2=55, max_ctxBits=160

theorem leaf37_cp1_ok : checkPoly3D leaf37_cp1_spec leaf37_cp1_cert = true := by
  decide +kernel


private theorem all_cons_ok {α : Type} {f : α → Bool} {x : α} {xs : List α}
    (hx : f x = true) (hxs : xs.all f = true) : (x :: xs).all f = true := by
  simp only [List.all_cons, hx, hxs, Bool.and_true]

theorem entries_ok : entries.all (fun e => checkPoly3D e.2.2.1 e.2.2.2) = true :=
  all_cons_ok leaf10_cm1_ok (
  all_cons_ok leaf10_c0_ok (
  all_cons_ok leaf10_cp1_ok (
  all_cons_ok leaf23_cm1_ok (
  all_cons_ok leaf23_c0_ok (
  all_cons_ok leaf23_cp1_ok (
  all_cons_ok leaf33_cm1_ok (
  all_cons_ok leaf33_c0_ok (
  all_cons_ok leaf33_cp1_ok (
  all_cons_ok leaf37_cm1_ok (
  all_cons_ok leaf37_c0_ok (
  all_cons_ok leaf37_cp1_ok (
  rfl))))))))))))

end YuQ9.Exterior.HighRhoPoly3D.S05

theorem solution :
YuQ9.Exterior.HighRhoPoly3D.S05.entries.all
        (fun e => YuQ9.Cert.Poly3D.checkPoly3D e.2.2.1 e.2.2.2) = true := by
  exact YuQ9.Exterior.HighRhoPoly3D.S05.entries_ok
