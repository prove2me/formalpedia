-- Prove2me | solution 1 for QStab.Cert.Pair.pairBoxCert_M4
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-17T21:38:40.423097+00:00
-- url     : https://prove2.me/submissions/b0ce40cf-84bc-49d2-8be6-25b35d132568

import Definitions.hex_4e.hex_2f.Def_QStab_Cert_Pair_Cell_M4

set_option autoImplicit false

open QStab.Sec9 QStab.Cert.Pair

theorem solution : PairBoxCert cell4 :=
  QStab.Cert.Pair.pairBoxCert_M4
