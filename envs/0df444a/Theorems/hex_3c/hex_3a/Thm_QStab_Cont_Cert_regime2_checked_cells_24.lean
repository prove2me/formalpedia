-- Prove2me | Theorems.hex_3c.hex_3a.Thm_QStab_Cont_Cert_regime2_checked_cells_24
-- name    : QStab.Cont.Cert.regime2_checked_cells_24
-- status  : Proved
-- author  : @bhiaibogf
-- created : 2026-12-12T01:04:50.420175+00:00
-- url     : https://prove2.me/theorems/3c3af6ad-cbbb-5ab6-96dc-2533ee1a04e4
-- title:
--   Half-order continuation certificate (cells 24)
-- statement:
--   The interval checker for the half-order crossing rigidity conditions returns true for each correlation cell listed in the theorem. Cell endpoints have the form $1/4 + 29m/25600$, with integer grid indices $m$.
-- source:
--   Javanmard, Mirrokni and Woodruff, arXiv:2612.11578, Lemma 4.12 and Appendix D.2. Lean source: https://github.com/google-research/symmetric-q-stability-lean/tree/v1.0.0/browse/QStab/Stage2/Cont/Cert (Apache-2.0).

import Definitions.hex_d8.hex_81.Def_SymQStabRegime2CertificateData
open QStab.Cont.Cert.Iv

theorem QStab.Cont.Cert.regime2_checked_cells_24 :
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 38 40 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 40 42 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 42 44 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 44 46 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 46 48 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 48 50 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 50 52 = true) ∧
    (QStab.Cont.Cert.checkCell QStab.Cont.Cert.jtab 52 54 = true) := by
  sorry
