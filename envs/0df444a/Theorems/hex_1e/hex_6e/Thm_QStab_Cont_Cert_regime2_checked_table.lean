-- Prove2me | Theorems.hex_1e.hex_6e.Thm_QStab_Cont_Cert_regime2_checked_table
-- name    : QStab.Cont.Cert.regime2_checked_table
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T01:04:49.029485+00:00
-- url     : https://prove2.me/theorems/1e6e7f4f-8d7f-5034-a9b1-2af95f1de3ac
-- title:
--   Half-order continuation certificate (table)
-- statement:
--   The tabulated integration bounds satisfy the midpoint and trapezoid recurrence for each of the 3,444 consecutive grid steps used in the calibration certificate.
-- source:
--   Javanmard, Mirrokni and Woodruff, arXiv:2612.11578, Lemma 4.12 and Appendix D.2. Lean source: https://github.com/google-research/symmetric-q-stability-lean/tree/v1.0.0/browse/QStab/Stage2/Cont/Cert (Apache-2.0).

import Definitions.hex_d8.hex_81.Def_SymQStabRegime2CertificateData
open QStab.Cont.Cert.Iv

theorem QStab.Cont.Cert.regime2_checked_table :
    (QStab.Cont.Cert.tabOK QStab.Cont.Cert.jtab 574 0 (QStab.Cont.Cert.eI (pt (QStab.Cont.Cert.gridN 0))) = true) ∧
    (QStab.Cont.Cert.tabOK QStab.Cont.Cert.jtab 574 574 (QStab.Cont.Cert.eI (pt (QStab.Cont.Cert.gridN 574))) = true) ∧
    (QStab.Cont.Cert.tabOK QStab.Cont.Cert.jtab 574 1148 (QStab.Cont.Cert.eI (pt (QStab.Cont.Cert.gridN 1148))) = true) ∧
    (QStab.Cont.Cert.tabOK QStab.Cont.Cert.jtab 574 1722 (QStab.Cont.Cert.eI (pt (QStab.Cont.Cert.gridN 1722))) = true) ∧
    (QStab.Cont.Cert.tabOK QStab.Cont.Cert.jtab 574 2296 (QStab.Cont.Cert.eI (pt (QStab.Cont.Cert.gridN 2296))) = true) ∧
    (QStab.Cont.Cert.tabOK QStab.Cont.Cert.jtab 574 2870 (QStab.Cont.Cert.eI (pt (QStab.Cont.Cert.gridN 2870))) = true) := by
  sorry
