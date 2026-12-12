-- Prove2me | solution 1 for QStab.Cont.Cert.regime2_checked_cells_48
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T01:06:16.818828+00:00
-- url     : https://prove2.me/submissions/d27387ae-7d27-458c-90ae-6cccd85481c8

import Definitions.hex_d8.hex_81.Def_SymQStabRegime2CertificateData
open QStab.Cont.Cert.Iv

private theorem calc_cell_86_88 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 86 88 = true := by decide +kernel

private theorem calc_cell_88_90 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 88 90 = true := by decide +kernel

private theorem calc_cell_90_92 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 90 92 = true := by decide +kernel

private theorem calc_cell_92_94 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 92 94 = true := by decide +kernel

private theorem calc_cell_94_96 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 94 96 = true := by decide +kernel

private theorem calc_cell_96_98 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 96 98 = true := by decide +kernel

private theorem calc_cell_98_100 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 98 100 = true := by decide +kernel

private theorem calc_cell_100_102 : QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 100 102 = true := by decide +kernel

theorem solution :
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 86 88 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 88 90 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 90 92 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 92 94 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 94 96 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 96 98 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 98 100 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 100 102 = true) :=
  ⟨calc_cell_86_88, calc_cell_88_90, calc_cell_90_92, calc_cell_92_94, calc_cell_94_96, calc_cell_96_98, calc_cell_98_100, calc_cell_100_102⟩
