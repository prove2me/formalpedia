-- Prove2me | Theorems.hex_3e.hex_45.Thm_Mata2024_Bridges_rawFirstMarkUpperValue
-- name    : Mata2024.Bridges.rawFirstMarkUpperValue
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:31:36.434749+00:00
-- url     : https://prove2.me/theorems/3e45a6fa-d899-5a07-8266-cebcf3a0e9d2
-- title:
--   RawFirstMarkUpperValue
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024 Classical
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.rawFirstMarkUpperValue (b x q e : ℝ) (hb : 0 ≤ b) (hq : 0 < q)
    (f H : ℝ→ℝ) (hf : Measurable f) (hH : Measurable H) :
    ∃ (C : (ℝ≥0→ℝ)→WithTop ℝ≥0) (A : (ℝ≥0→ℝ)→ℝ),
      Measurable C ∧ Measurable A ∧
      (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (F : Filtration ℝ≥0 mΩ) [F.IsRightContinuous]
        (X : ℝ≥0→Ω→ℝ), Adapted F X → IsStoppingTime F (fun ω => C (fun t => X t ω))) ∧
      (∀ p : ℝ≥0→ℝ, IsCadlag (fun t => e*p t) → p 0=0 →
        let Y (x : ℝ) := if x<0 then 0 else e*p x.toNNReal
        (C p:ℝ≥0∞)=sInf ((fun s : ℝ => (s.toNNReal:ℝ≥0∞)) ''
          {s : ℝ | 0 < s ∧ Function.leftLim Y s < Y s})) ∧
      ∀ p : ℝ≥0→ℝ, IsCadlag p → p 0=0 →
        let Y (t : ℝ≥0) (_ : Unit) := b-(max (b-x) (LevyExtrema.SBA.runSup p t)-p t)
        let T : ℝ≥0∞ := strictBelow Y 0 ()
        let s : WithTop ℝ≥0 := C p
        A p=(∫ t in Ici (0:ℝ), if (t.toNNReal:ℝ≥0∞) < min T (s:ℝ≥0∞)
              then Real.exp (-q*t)*f (Y t.toNNReal ()) else 0)+
            (if (s:ℝ≥0∞) ≤ T then disc q s else 0)*H (Y (s.untopD 0) ()) := by sorry
