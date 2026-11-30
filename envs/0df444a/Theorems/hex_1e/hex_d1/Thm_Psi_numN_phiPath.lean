-- Prove2me | Theorems.hex_1e.hex_d1.Thm_Psi_numN_phiPath
-- name    : Psi.numN_phiPath
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-23T22:57:46.660482+00:00
-- url     : https://prove2.me/theorems/1ed1cc1a-6025-4c46-8614-a45cd8941b8b
-- title:
--   Psi: num N phi Path
-- statement:
--   The Psi construction uses the num N phi Path property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/SashaIr/leaving-the-hall/blob/309149b9b3284a81cdbde5de942f50696d16bec0/RequestProject/Psi/PhiBasic.lean#L143-L162
-- source:
--   https://github.com/SashaIr/leaving-the-hall/blob/309149b9b3284a81cdbde5de942f50696d16bec0/RequestProject/Psi/PhiBasic.lean#L143-L162

import Definitions.hex_57.hex_ca.Def_RequestProject_Psi_PathLemmas
import Definitions.hex_14.hex_35.Def_RequestProject_Psi_PhiBasic
set_option autoImplicit true
open Psi

theorem Psi.numN_phiPath (w : List Bool) (av : List ℕ) : numN (phiPath w av) = w.length + 1 := by sorry
