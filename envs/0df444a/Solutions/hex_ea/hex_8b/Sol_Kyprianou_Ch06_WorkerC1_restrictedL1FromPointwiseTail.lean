-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.restrictedL1FromPointwiseTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T01:59:36.202227+00:00
-- url     : https://prove2.me/submissions/01149459-2ca1-4578-9671-4d48a27e5c36

import Mathlib
open MeasureTheory
set_option autoImplicit false
theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P] (Zn Zm Vn Vm Bn Bm : Omega → Real) (E : Set Omega) (hZn : ∀ w, Zn w = Vn w - Bn w) (hZm : ∀ w, Zm w = Vm w - Bm w) (hBn : ∀ w, 0 ≤ Bn w) (hBm : ∀ w, 0 ≤ Bm w) (hVnVm : Integrable (fun w => Vn w - Vm w) P) (hBnInt : Integrable Bn P) (hBmInt : Integrable Bm P) (hZnZm : Integrable (fun w => Zn w - Zm w) P) : |∫ w in E, (Zn w - Zm w) ∂P| ≤ ∫ w in E, |Vn w - Vm w| ∂P + ∫ w in E, Bn w ∂P + ∫ w in E, Bm w ∂P := by
  have hp : ∀ w, |Zn w - Zm w| ≤ |Vn w - Vm w| + Bn w + Bm w := by
    intro w; have h : Zn w - Zm w = (Vn w - Vm w) + ((-Bn w) + Bm w) := by rw [hZn w, hZm w]; ring
    have ht : |(-Bn w : Real) + Bm w| ≤ Bn w + Bm w := by have h1 := abs_add_le (-Bn w) (Bm w); rwa [abs_neg, abs_of_nonneg (hBn w), abs_of_nonneg (hBm w)] at h1
    calc |Zn w - Zm w| = |(Vn w - Vm w) + ((-Bn w) + Bm w)| := by rw [h]
      _ ≤ |Vn w - Vm w| + |(-Bn w) + Bm w| := abs_add_le _ _
      _ ≤ _ := by linarith [ht]
  have hs : |∫ w in E, (Zn w - Zm w) ∂P| ≤ ∫ w in E, |Zn w - Zm w| ∂P := by simpa [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ := P.restrict E) (fun w => Zn w - Zm w))
  have hN1 : Integrable (fun w => |Vn w - Vm w|) (P.restrict E) := by simpa [Real.norm_eq_abs] using (hVnVm.norm).restrict
  have hN0 : Integrable (fun w => |Zn w - Zm w|) (P.restrict E) := by simpa [Real.norm_eq_abs] using (hZnZm.norm).restrict
  have hm : ∫ w in E, |Zn w - Zm w| ∂P ≤ ∫ w in E, (|Vn w - Vm w| + Bn w + Bm w) ∂P := by exact integral_mono_ae hN0 ((hN1.add hBnInt.restrict).add hBmInt.restrict) (by filter_upwards with w; exact hp w)
  have h1 := integral_add ((hN1.add hBnInt.restrict)) (hBmInt.restrict)
  have h2 := integral_add hN1 (hBnInt.restrict)
  have hspl : ∫ w in E, (|Vn w - Vm w| + Bn w + Bm w) ∂P = ∫ w in E, |Vn w - Vm w| ∂P + ∫ w in E, Bn w ∂P + ∫ w in E, Bm w ∂P := by simpa using h1.trans (by simpa using congrArg (· + ∫ w in E, Bm w ∂P) h2)
  linarith [hs, hm, hspl]
