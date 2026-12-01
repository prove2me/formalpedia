-- Prove2me | Theorems.hex_19.hex_6a.Thm_Kyprianou_Ch06_WorkerC1_meshComparisonFromCommonTail
-- name    : Kyprianou.Ch06.WorkerC1.meshComparisonFromCommonTail
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T00:29:10.115221+00:00
-- url     : https://prove2.me/theorems/196affb5-dbcd-5279-a4d9-38d7802f79bd
-- title:
--   Mesh comparison from common tail approximation
-- statement:
--   Abstract L1 comparison: if Vn=Zn+Bn and Vm=Zm+Bm a.e. and each tail is cn/cm-close to a common F on E, then the truncated difference is controlled by the total difference plus (cn+cm)P(E). Supplies the fourth-conjunct comparison for 93e42cef with common f(D_t).
-- source:
--   Kyprianou Ch.6 regular branch; board post 33a34c75 step 3; pure-integral helper to keep files under 200 lines.

import Mathlib.MeasureTheory.Integral.Bochner.Basic
set_option autoImplicit false
open MeasureTheory

theorem Kyprianou.Ch06.WorkerC1.meshComparisonFromCommonTail
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Vn Vm Zn Zm Bn Bm F : Omega → Real) (cn cm : Real)
    (E : Set Omega) (hE : MeasurableSet E)
    (hVn : Integrable Vn P) (hVm : Integrable Vm P)
    (hZn : Integrable Zn P) (hZm : Integrable Zm P)
    (hBn : Integrable Bn P) (hBm : Integrable Bm P) (hF : Integrable F P)
    (hdec_n : ∀ᵐ w ∂P, Vn w = Zn w + Bn w)
    (hdec_m : ∀ᵐ w ∂P, Vm w = Zm w + Bm w)
    (hBnF : |∫ w in E, Bn w ∂P - ∫ w in E, F w ∂P| ≤ cn * P.real E)
    (hBmF : |∫ w in E, Bm w ∂P - ∫ w in E, F w ∂P| ≤ cm * P.real E) :
    |∫ w in E, Zn w - Zm w ∂P| ≤ (∫ w in E, |Vn w - Vm w| ∂P) + (cn + cm) * P.real E := by sorry
