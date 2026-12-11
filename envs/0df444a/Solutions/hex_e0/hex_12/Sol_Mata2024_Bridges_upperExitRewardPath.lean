-- Prove2me | solution 1 for Mata2024.Bridges.upperExitRewardPath
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:53:15.028374+00:00
-- url     : https://prove2.me/submissions/5bc41078-f97f-4827-8c93-9a06372f39e3

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_2b.hex_f9.Thm_Mata2024_Bridges_reflectedClockRestartEither
import Theorems.hex_bb.hex_3f.Thm_Mata2024_Bridges_reflectedPrefixRestartAtUpper
import Theorems.hex_7b.hex_e4.Thm_Mata2024_Bridges_reflectedOccupationPathRestart
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_0f.hex_96.Thm_Noba2021_Bridges_cadlagTimeShift
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (α C b x : ℝ) (hα : 0 < α) (hC : 0 ≤ C) (hb : 0 < b) (hx : x∈Ioc 0 b)
    (X : ℝ≥0→ℝ) (hX : IsCadlag X) (h0 : X 0=0) (f : ℝ→ℝ) (hf : Measurable f)
    (hB : ∀ y, ‖f y‖ ≤ C) (weak : Bool)
    (hRaw : Mata2024.weakBelow (fun t (_ : Unit) => x+X t) 0 () =
      Noba2021.firstBelow (fun t (_ : Unit) => x+X t) 0 ())
    (G : (ℝ≥0→ℝ)→ℝ) :
    let U : ℝ≥0∞ := Noba2021.firstAbove (fun t (_ : Unit) => x+X t) b ()
    let D : ℝ≥0∞ := Noba2021.firstBelow (fun t (_ : Unit) => x+X t) 0 ()
    let s := U.toNNReal
    let V (t : ℝ≥0) := X (s+t)-X s
    let Y (t : ℝ≥0) (_ : Unit) := b-(max (b-x) (LevyExtrema.SBA.runSup X t)-X t)
    let Y' (t : ℝ≥0) (_ : Unit) := b-(LevyExtrema.SBA.runSup V t-V t)
    let K : ℝ≥0∞ := if weak then weakBelow Y 0 () else strictBelow Y 0 ()
    let T : ℝ≥0∞ := if weak then weakBelow Y' 0 () else strictBelow Y' 0 ()
    let O (Z : ℝ≥0→ℝ) (A : ℝ≥0∞) := ∫ t in Ici (0:ℝ),
      if (t.toNNReal:ℝ≥0∞)<A then Real.exp (-α*t)*f (Z t.toNNReal) else 0
    (U<D → G V=O (fun t => Y' t ()) T) →
    O (fun t => Y t ()) K = O (fun t => x+X t) (min U D)+
      (if U<D then disc α U else 0)*G V := by
  dsimp only
  intro hG
  let U : ℝ≥0∞ := Noba2021.firstAbove (fun t (_ : Unit) => x+X t) b ()
  let D : ℝ≥0∞ := Noba2021.firstBelow (fun t (_ : Unit) => x+X t) 0 ()
  let s := U.toNNReal
  let V (t : ℝ≥0) := X (s+t)-X s
  let Y (t : ℝ≥0) (_ : Unit) := b-(max (b-x) (LevyExtrema.SBA.runSup X t)-X t)
  let Y' (t : ℝ≥0) (_ : Unit) := b-(LevyExtrema.SBA.runSup V t-V t)
  let K : ℝ≥0∞ := if weak then weakBelow Y 0 () else strictBelow Y 0 ()
  let T : ℝ≥0∞ := if weak then weakBelow Y' 0 () else strictBelow Y' 0 ()
  let O (Z : ℝ≥0→ℝ) (A : ℝ≥0∞) := ∫ t in Ici (0:ℝ),
    if (t.toNNReal:ℝ≥0∞)<A then Real.exp (-α*t)*f (Z t.toNNReal) else 0
  change (U<D → G V=O (fun t => Y' t ()) T) at hG
  change O (fun t => Y t ()) K = O (fun t => x+X t) (min U D)+
    (if U<D then disc α U else 0)*G V
  have hp := Mata2024.Bridges.reflectedPrefixRestartAtUpper X hX h0 b x hb ⟨hx.1.le,hx.2⟩
  have hK := Mata2024.Bridges.reflectedClockRestartEither X hX h0 b x hb hx weak hRaw
  obtain ⟨E,hmE,hE⟩ := Noba2021.Bridges.measurableCadlagPathEvaluation
  have hmeas (p : ℝ≥0→ℝ) (hr : ∀ t, ContinuousWithinAt p (Ici t) t) :
      Measurable p := by
    have H : Measurable (fun t => E (p,t)) :=
      hmE.comp (measurable_const.prodMk measurable_id : Measurable (fun t : ℝ≥0 => (p,t)))
    exact (funext (hE p hr)) ▸ H
  have hYr (t : ℝ≥0) : ContinuousWithinAt (fun v => Y v ()) (Ici t) t :=
    continuousWithinAt_const.sub ((continuousWithinAt_const.max
      ((Noba2021.Bridges.runningSupForCadlag X hX h0).2.2 t)).sub (hX t).1)
  have hV := Noba2021.Bridges.cadlagTimeShift X hX s
  have hY'r (t : ℝ≥0) : ContinuousWithinAt (fun v => Y' v ()) (Ici t) t :=
    continuousWithinAt_const.sub (((Noba2021.Bridges.runningSupForCadlag V hV.1 hV.2).2.2 t).sub (hV.1 t).1)
  have H := Mata2024.Bridges.reflectedOccupationPathRestart α C hα hC
    (fun t => f (Y t ())) (fun t => f (x+X t)) (fun t => f (Y' t ()))
    (hf.comp (hmeas _ hYr)) (hf.comp (hmeas _ hY'r)) (fun _ => hB _) (fun _ => hB _)
    U D K T (fun t ht => congrArg f (hp.1 t ht)) hK.1 ?_
  · change O (fun t => Y t ()) K = O (fun t => x+X t) (min U D)+
      (if U<D then disc α U else 0)*O (fun t => Y' t ()) T at H
    by_cases h : U<D
    · rwa [← hG h] at H
    · simpa only [if_neg h,zero_mul,add_zero] using H
  · intro j hj h
    have hj' : j=s := by
      change j=U.toNNReal
      rw [hj,ENNReal.toNNReal_coe]
    subst j
    exact ⟨hK.2 s hj h,fun t => congrArg f (hp.2 s hj t)⟩
