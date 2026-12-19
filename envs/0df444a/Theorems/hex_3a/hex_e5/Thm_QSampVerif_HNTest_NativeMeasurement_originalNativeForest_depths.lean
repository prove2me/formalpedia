-- Prove2me | Theorems.hex_3a.hex_e5.Thm_QSampVerif_HNTest_NativeMeasurement_originalNativeForest_depths
-- name    : QSampVerif.HNTest.NativeMeasurement.originalNativeForest_depths
-- status  : Proved
-- author  : @ethanlee515
-- created : 2026-12-19T07:21:02.258671+00:00
-- url     : https://prove2.me/theorems/3ae55da9-3549-5cf5-94f2-0e33056fa4de
-- title:
--   Depth parameters of the original preparation forest
-- statement:
--   At any security parameter and target circuit, the original CCZ preparation forest has the prescribed common depth parameters. Its node and tree indices therefore agree with the depths used by the ranked preparation schedule.
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestInputs.lean#L27-L36

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_ca.hex_4d.Def_QSampVerif_TargetCircuit
import Definitions.hex_cd.hex_0f.Def_CVQC_ProtocolScale

set_option autoImplicit false

open QSampVerif

theorem QSampVerif.HNTest.NativeMeasurement.originalNativeForest_depths (lam : ℕ) (C : TargetCircuit) :
    let μ := protocolScale lam C.encode.length
    1 ≤ Nat.clog 3 (μ^3) ∧ 0 < Nat.clog 2 (μ^3 + 2*(8*μ) + 1) := by sorry
