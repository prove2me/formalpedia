-- Prove2me | solution 1 for Loeffen2008.Full.pareto_density_completely_monotone
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T19:34:49.071209+00:00
-- url     : https://prove2.me/submissions/145636ae-9491-4cd4-bd9b-57e04bbf2d44

import Theorems.hex_e6.hex_91.Thm_Loeffen2008_Full_negative_power_density_completely_monotone
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
open Set
open scoped Topology
noncomputable section

theorem solution (α : ℝ) (hα : 0 < α) :
    ContDiffOn ℝ ⊤
      (fun x : ℝ => α * Real.rpow (1+x) (-α-1)) (Ioi 0) ∧
    ∀ (n : ℕ) (x : ℝ), 0 < x →
      0 ≤ (-1 : ℝ)^n * iteratedDerivWithin n
        (fun x : ℝ => α * Real.rpow (1+x) (-α-1)) (Ioi 0) x := by
  have hexp : -1-α = -α-1 := by ring
  let f : ℝ → ℝ := fun y => α * Real.rpow y (-1-α)
  have hf : ContDiffOn ℝ ⊤ f (Ioi 0) :=
    (Loeffen2008.Full.negative_power_density_completely_monotone
      α α hα hα).1
  have hcont : ContDiffOn ℝ ⊤
      (fun x : ℝ => α * Real.rpow (1+x) (-α-1)) (Ioi 0) := by
    have hb : ContDiffOn ℝ ⊤ (fun x : ℝ => 1+x) (Ioi 0) := by fun_prop
    have hp : ContDiffOn ℝ ⊤
        (fun x : ℝ => Real.rpow (1+x) (-1-α)) (Ioi 0) := by
      apply ContDiffOn.rpow hb contDiffOn_const
      intro x hx
      exact ne_of_gt (by linarith [mem_Ioi.mp hx])
    have hαcont : ContDiffOn ℝ ⊤ (fun _ : ℝ => α) (Ioi 0) :=
      contDiffOn_const
    simpa [mul_comm, hexp] using hαcont.mul hp
  constructor
  · simpa [f] using hcont
  · intro n x hx
    have hx1 : 0 < 1+x := by linarith
    have hfAt : ContDiffAt ℝ n f (1+x) :=
      ((hf (1+x) hx1).of_le (by simp)).contDiffAt
        (isOpen_Ioi.mem_nhds hx1)
    have hwithinPower := iteratedDerivWithin_eq_iteratedDeriv
      (uniqueDiffOn_Ioi (0 : ℝ)) hfAt hx1
    have hshift :
        iteratedDeriv n
          (fun z : ℝ => α * Real.rpow (1+z) (-1-α)) x =
        iteratedDeriv n f (1+x) := by
      simpa [f, add_comm] using
        congrFun (iteratedDeriv_comp_const_add (n := n)
          (f := f) (s := (1 : ℝ))) x
    have hcontFinite : ContDiffWithinAt ℝ n
        (fun z : ℝ => α * Real.rpow (1+z) (-α-1)) (Ioi 0) x :=
      (hcont x hx).of_le (by simp)
    have hcontAt : ContDiffAt ℝ n
        (fun z : ℝ => α * Real.rpow (1+z) (-α-1)) x :=
      hcontFinite.contDiffAt (isOpen_Ioi.mem_nhds hx)
    have hwithinPareto := iteratedDerivWithin_eq_iteratedDeriv
      (uniqueDiffOn_Ioi (0 : ℝ)) hcontAt hx
    have hshift' :
        iteratedDeriv n
          (fun z : ℝ => α * Real.rpow (1+z) (-α-1)) x =
        iteratedDeriv n f (1+x) := by
      simpa [hexp] using hshift
    have hsign := (Loeffen2008.Full.negative_power_density_completely_monotone
      α α hα hα).2 n (1+x) hx1
    rw [hwithinPower] at hsign
    rw [hwithinPareto, hshift']
    exact hsign
