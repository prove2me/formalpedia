-- Prove2me | solution 1 for PI.VolStabS.RestrProdA.hasProd_ofReal_of_complex
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-29T09:34:39.743277+00:00
-- url     : https://prove2.me/submissions/26fe34ad-ea03-462f-ba97-0cab92058f16

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Real
import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal


set_option autoImplicit false

theorem solution {β : Type} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) {q : ℂ}
    (h : HasProd (fun b => (f b : ℂ)) q) :
    HasProd (fun b => ENNReal.ofReal (f b)) (ENNReal.ofReal q.re) := by
  classical
  have hcast (s : Finset β) :
      s.prod (fun b => (f b : ℂ)) = ((s.prod f : ℝ) : ℂ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert b s hb ih =>
      simp only [Finset.prod_insert hb, ih, Complex.ofReal_mul]
  have hfinite (s : Finset β) :
      ENNReal.ofReal (s.prod f) = s.prod (fun b => ENNReal.ofReal (f b)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert b s hb ih =>
      simp only [Finset.prod_insert hb, ENNReal.ofReal_mul (hf b), ih]
  have hre : Continuous Complex.re := by
    first
    | exact Complex.continuous_re
    | apply Metric.continuous_iff.mpr
      intro x ε hε
      refine ⟨ε, hε, ?_⟩
      intro y hy
      rw [dist_eq_norm] at hy
      rw [Real.dist_eq, ← Complex.sub_re]
      exact lt_of_le_of_lt (Complex.abs_re_le_norm _) hy
  unfold HasProd at h ⊢
  simpa only [Function.comp_def, hcast, Complex.ofReal_re, hfinite] using
    ((ENNReal.continuous_ofReal.tendsto q.re).comp ((hre.tendsto q).comp h))
