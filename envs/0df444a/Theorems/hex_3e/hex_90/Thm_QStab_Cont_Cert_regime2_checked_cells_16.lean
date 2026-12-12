-- Prove2me | Theorems.hex_3e.hex_90.Thm_QStab_Cont_Cert_regime2_checked_cells_16
-- name    : QStab.Cont.Cert.regime2_checked_cells_16
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T01:04:50.220801+00:00
-- url     : https://prove2.me/theorems/3e90a9ba-7a4c-5476-8f52-5794d8711f2d
-- title:
--   Half-order continuation certificate (cells 16)
-- statement:
--   The interval checker for the half-order crossing rigidity conditions returns true for each correlation cell listed in the theorem. Cell endpoints have the form $1/4 + 29m/25600$, with integer grid indices $m$.
-- source:
--   Javanmard, Mirrokni and Woodruff, arXiv:2612.11578, Lemma 4.12 and Appendix D.2. Lean source: https://github.com/google-research/symmetric-q-stability-lean/tree/v1.0.0/browse/QStab/Stage2/Cont/Cert (Apache-2.0).

import Definitions.hex_d8.hex_81.Def_SymQStabRegime2CertificateData
open QStab.Cont.Cert.Iv

theorem QStab.Cont.Cert.regime2_checked_cells_16 :
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 22 24 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 24 26 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 26 28 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 28 30 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 30 32 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 32 34 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 34 36 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 36 38 = true) := by
  sorry
