-- Prove2me | Theorems.hex_33.hex_f0.Thm_QStab_Cont_Cert_regime2_checked_cells_64
-- name    : QStab.Cont.Cert.regime2_checked_cells_64
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T01:04:50.097924+00:00
-- url     : https://prove2.me/theorems/33f0dae9-1ae2-5fdc-a6ab-ce1b39e7ed4e
-- title:
--   Half-order continuation certificate (cells 64)
-- statement:
--   The interval checker for the half-order crossing rigidity conditions returns true for each correlation cell listed in the theorem. Cell endpoints have the form $1/4 + 29m/25600$, with integer grid indices $m$.
-- source:
--   Javanmard, Mirrokni and Woodruff, arXiv:2612.11578, Lemma 4.12 and Appendix D.2. Lean source: https://github.com/google-research/symmetric-q-stability-lean/tree/v1.0.0/browse/QStab/Stage2/Cont/Cert (Apache-2.0).

import Definitions.hex_d8.hex_81.Def_SymQStabRegime2CertificateData
open QStab.Cont.Cert.Iv

theorem QStab.Cont.Cert.regime2_checked_cells_64 :
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 120 124 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 124 128 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 128 132 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 132 136 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 136 140 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 140 144 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 144 148 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 148 152 = true) := by
  sorry
