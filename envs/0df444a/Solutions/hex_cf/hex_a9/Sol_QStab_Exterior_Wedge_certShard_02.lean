-- Prove2me | solution 1 for QStab.Exterior.Wedge.certShard_02
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-17T05:53:49.391285+00:00
-- url     : https://prove2.me/submissions/7ae67885-21c8-4b8a-9c7f-dbf5b1fc3a62

import Definitions.hex_59.hex_c6.Def_QStab_Exterior_Poly3D_Kernel
import Definitions.hex_5f.hex_e4.Def_QStab_Exterior_WedgeCert_S02

set_option autoImplicit false

namespace YuQ9.Exterior.HighRhoPoly3D.S02

open YuQ9.Cert.Poly3D
open YuQ9.Exterior.HighRhoPoly3D.S02

theorem leaf6_cm1_ok : checkPoly3D leaf6_cm1_spec leaf6_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=32, sq2=27, max_ctxBits=160

theorem leaf6_c0_ok : checkPoly3D leaf6_c0_spec leaf6_c0_cert = true := by
  decide +kernel

-- State c = 1: 1 leaves (0 Bern + 1 SOS), sq3=30, sq2=28, max_ctxBits=160

theorem leaf6_cp1_ok : checkPoly3D leaf6_cp1_spec leaf6_cp1_cert = true := by
  decide +kernel

-- State c = -1: 1 leaves (0 Bern + 1 SOS), sq3=34, sq2=28, max_ctxBits=160

theorem leaf15_cm1_ok : checkPoly3D leaf15_cm1_spec leaf15_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=33, sq2=28, max_ctxBits=160

theorem leaf15_c0_ok : checkPoly3D leaf15_c0_spec leaf15_c0_cert = true := by
  decide +kernel

-- State c = 1: 3 leaves (1 Bern + 2 SOS), sq3=66, sq2=58, max_ctxBits=160

theorem leaf15_cp1_ok : checkPoly3D leaf15_cp1_spec leaf15_cp1_cert = true := by
  decide +kernel

-- State c = -1: 1 leaves (0 Bern + 1 SOS), sq3=34, sq2=28, max_ctxBits=160

theorem leaf19_cm1_ok : checkPoly3D leaf19_cm1_spec leaf19_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=33, sq2=27, max_ctxBits=160

theorem leaf19_c0_ok : checkPoly3D leaf19_c0_spec leaf19_c0_cert = true := by
  decide +kernel

-- State c = 1: 1 leaves (0 Bern + 1 SOS), sq3=33, sq2=28, max_ctxBits=160

theorem leaf19_cp1_ok : checkPoly3D leaf19_cp1_spec leaf19_cp1_cert = true := by
  decide +kernel

-- State c = -1: 1 leaves (0 Bern + 1 SOS), sq3=36, sq2=29, max_ctxBits=160

theorem leaf29_cm1_ok : checkPoly3D leaf29_cm1_spec leaf29_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=35, sq2=27, max_ctxBits=160

theorem leaf29_c0_ok : checkPoly3D leaf29_c0_spec leaf29_c0_cert = true := by
  decide +kernel

-- State c = 1: 1 leaves (0 Bern + 1 SOS), sq3=29, sq2=28, max_ctxBits=160

theorem leaf29_cp1_ok : checkPoly3D leaf29_cp1_spec leaf29_cp1_cert = true := by
  decide +kernel

-- State c = -1: 1 leaves (0 Bern + 1 SOS), sq3=34, sq2=28, max_ctxBits=160

theorem leaf40_cm1_ok : checkPoly3D leaf40_cm1_spec leaf40_cm1_cert = true := by
  decide +kernel

-- State c = 0: 1 leaves (0 Bern + 1 SOS), sq3=35, sq2=27, max_ctxBits=160

theorem leaf40_c0_ok : checkPoly3D leaf40_c0_spec leaf40_c0_cert = true := by
  decide +kernel

-- State c = 1: 1 leaves (0 Bern + 1 SOS), sq3=31, sq2=28, max_ctxBits=160

theorem leaf40_cp1_ok : checkPoly3D leaf40_cp1_spec leaf40_cp1_cert = true := by
  decide +kernel


private theorem all_cons_ok {α : Type} {f : α → Bool} {x : α} {xs : List α}
    (hx : f x = true) (hxs : xs.all f = true) : (x :: xs).all f = true := by
  simp only [List.all_cons, hx, hxs, Bool.and_true]

theorem entries_ok : entries.all (fun e => checkPoly3D e.2.2.1 e.2.2.2) = true :=
  all_cons_ok leaf6_cm1_ok (
  all_cons_ok leaf6_c0_ok (
  all_cons_ok leaf6_cp1_ok (
  all_cons_ok leaf15_cm1_ok (
  all_cons_ok leaf15_c0_ok (
  all_cons_ok leaf15_cp1_ok (
  all_cons_ok leaf19_cm1_ok (
  all_cons_ok leaf19_c0_ok (
  all_cons_ok leaf19_cp1_ok (
  all_cons_ok leaf29_cm1_ok (
  all_cons_ok leaf29_c0_ok (
  all_cons_ok leaf29_cp1_ok (
  all_cons_ok leaf40_cm1_ok (
  all_cons_ok leaf40_c0_ok (
  all_cons_ok leaf40_cp1_ok (
  rfl)))))))))))))))

end YuQ9.Exterior.HighRhoPoly3D.S02

theorem solution :
YuQ9.Exterior.HighRhoPoly3D.S02.entries.all
        (fun e => YuQ9.Cert.Poly3D.checkPoly3D e.2.2.1 e.2.2.2) = true := by
  exact YuQ9.Exterior.HighRhoPoly3D.S02.entries_ok
