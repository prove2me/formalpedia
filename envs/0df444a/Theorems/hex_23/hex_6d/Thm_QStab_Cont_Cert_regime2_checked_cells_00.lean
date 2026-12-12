-- Prove2me | Theorems.hex_23.hex_6d.Thm_QStab_Cont_Cert_regime2_checked_cells_00
-- name    : QStab.Cont.Cert.regime2_checked_cells_00
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T01:04:50.428595+00:00
-- url     : https://prove2.me/theorems/236d4d55-b5cb-5258-b2ba-349d32b8382b
-- title:
--   Half-order continuation certificate (cells 00)
-- statement:
--   The interval checker for the half-order crossing rigidity conditions returns true for each correlation cell listed in the theorem. Cell endpoints have the form $1/4 + 29m/25600$, with integer grid indices $m$.
-- source:
--   Javanmard, Mirrokni and Woodruff, arXiv:2612.11578, Lemma 4.12 and Appendix D.2. Lean source: https://github.com/google-research/symmetric-q-stability-lean/tree/v1.0.0/browse/QStab/Stage2/Cont/Cert (Apache-2.0).

import Definitions.hex_d8.hex_81.Def_SymQStabRegime2CertificateData
open QStab.Cont.Cert.Iv

theorem QStab.Cont.Cert.regime2_checked_cells_00 :
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 0 1 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 1 2 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 2 3 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 3 4 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 4 5 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 5 6 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 6 7 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 7 8 = true) := by
  sorry
