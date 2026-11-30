-- Prove2me | Theorems.hex_24.hex_73.Thm_FD1D_BellmanCertificate_chartThree_check
-- name    : FD1D.BellmanCertificate.chartThree_check
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:57:49.91264+00:00
-- url     : https://prove2.me/theorems/24734815-16e1-4868-95ba-83396bb86a33
-- title:
--   Bellman Certificate: chart Three check
-- statement:
--   The Bellman Certificate construction uses the chart Three check property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L587-L588
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/PolynomialCertificate.lean#L587-L588

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem FD1D.BellmanCertificate.chartThree_check : allNonnegative3 chartThree = true := by sorry
