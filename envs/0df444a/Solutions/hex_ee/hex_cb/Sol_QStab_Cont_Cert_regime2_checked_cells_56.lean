-- Prove2me | solution 1 for QStab.Cont.Cert.regime2_checked_cells_56
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T01:06:19.354042+00:00
-- url     : https://prove2.me/submissions/3c85e90f-dbad-4201-ab71-c748469319f5

import Definitions.hex_d8.hex_81.Def_SymQStabRegime2CertificateData
open QStab.Cont.Cert.Iv

private theorem calc_cell_102_104 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 102 104 = true := by decide +kernel

private theorem calc_cell_104_106 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 104 106 = true := by decide +kernel

private theorem calc_cell_106_108 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 106 108 = true := by decide +kernel

private theorem calc_cell_108_110 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 108 110 = true := by decide +kernel

private theorem calc_cell_110_112 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 110 112 = true := by decide +kernel

private theorem calc_cell_112_114 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 112 114 = true := by decide +kernel

private theorem calc_cell_114_116 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 114 116 = true := by decide +kernel

private theorem calc_cell_116_120 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 116 120 = true := by decide +kernel

theorem solution :
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 102 104 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 104 106 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 106 108 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 108 110 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 110 112 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 112 114 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 114 116 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 116 120 = true) :=
  ⟨calc_cell_102_104, calc_cell_104_106, calc_cell_106_108, calc_cell_108_110, calc_cell_110_112, calc_cell_112_114, calc_cell_114_116, calc_cell_116_120⟩
