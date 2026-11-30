-- Prove2me | Theorems.hex_2f.hex_d4.Thm_QEC_Coding_BDL26NativeTriangleColors_scan_value
-- name    : QEC.Coding.BDL26NativeTriangleColors.scan_value
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T05:52:21.086622+00:00
-- url     : https://prove2.me/theorems/2fd46224-50c3-4579-a483-de9e8ecb4361
-- title:
--   BDL26 Native Triangle Colors: scan value
-- statement:
--   The BDL26 Native Triangle Colors construction uses the scan value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/NativeTriangleColors.lean#L144-L155
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/NativeTriangleColors.lean#L144-L155

import Definitions.hex_11.hex_92.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeSupportMetadata
import Definitions.hex_d7.hex_17.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeTriangleKeys
import Definitions.hex_92.hex_b1.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeTriangleColors
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26NativeTriangleColors
open BDL26FiniteTannerSquare BDL26TannerLocalRegularity BDL26DecodingGraph
open BDL26RandomPerturbation BDL26BoundedValence
open G

theorem QEC.Coding.BDL26NativeTriangleColors.scan_value {A : Type*} [DecidableEq A] (k : ℕ) (a : A) (i : Fin 3)
    (L : List (AtlasRow A)) : (fiberScanQ k a i L).value=L.countP (hit k a i) := by sorry
