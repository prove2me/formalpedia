-- Prove2me | Theorems.hex_2f.hex_63.Thm_QseriesFormalization_Ch10_prime_coeff_classification
-- name    : QseriesFormalization.Ch10.prime_coeff_classification
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:45:50.84473+00:00
-- url     : https://prove2.me/theorems/2f63e050-2ad4-5f0c-a34d-811d83101e9d
-- title:
--   Ch10: prime coeff classification
-- statement:
--   Prime coefficient nonvanishing and magnitude classification.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeBridge.lean#L103-L141
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeBridge.lean#L103-L141

import Definitions.hex_fd.hex_19.Def_QseriesFormalization_Ch10_SignCoherence
import Definitions.hex_20.hex_56.Def_QseriesFormalization_Ch10_NormTheta_Coeff
import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Definitions.hex_d5.hex_79.Def_QseriesFormalization_Ch10_PrimeBridge
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.prime_coeff_classification {p : Nat} (sp : SplitPrimeCert p)
    (c : SectorCert sp.π) (atoms : PrimeAtomCertificate sp c) :
    BCoeff ((p - 1) / 10) ∈ ({-2, -1, 1, 2} : Set Int) := by sorry
