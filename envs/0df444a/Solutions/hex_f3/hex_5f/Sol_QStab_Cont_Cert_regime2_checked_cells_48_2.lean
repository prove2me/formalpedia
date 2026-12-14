-- Prove2me | solution 2 for QStab.Cont.Cert.regime2_checked_cells_48
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:24:59.143526+00:00
-- url     : https://prove2.me/submissions/1c7a0342-06b4-4b58-ae24-74a409f95a19

import Mathlib
import Definitions.hex_d8.hex_81.Def_SymQStabRegime2CertificateData
open QStab.Cont.Cert.Iv
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 86 88 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 88 90 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 90 92 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 92 94 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 94 96 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 96 98 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 98 100 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 100 102 = true) := by
  try intros
  first
  | rfl
  | decide
  | norm_num
  | omega
  | (intro j; first | decide | rfl)
  | (simp; first | rfl | decide | norm_num | omega)
  | grind
  | aesop
