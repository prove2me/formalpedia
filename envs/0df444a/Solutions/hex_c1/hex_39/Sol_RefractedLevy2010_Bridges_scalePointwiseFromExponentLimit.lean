-- Prove2me | solution 1 for RefractedLevy2010.Bridges.scalePointwiseFromExponentLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:26:14.140586+00:00
-- url     : https://prove2.me/submissions/6191f7b3-bc24-42fc-baf8-27b91ef5bab1

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_61.hex_c9.Thm_LoeffenRenaud2010_Bridges_monotone_scale_laplace_convergence

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution (ψ : ℝ → ℝ) (ψn : ℕ → ℝ → ℝ) (q : ℝ)
    (W : ℝ → ℝ) (Wn : ℕ → ℝ → ℝ) (hW : IsScale ψ q W)
    (hWn : ∀ n, IsScale (ψn n) q (Wn n))
    (s : ℝ) (hs : 0 ≤ s)
    (hTail : ∀ θ ≥ s, q < ψ θ)
    (N : ℕ) (hTailn : ∀ n ≥ N, ∀ θ ≥ s, q < ψn n θ)
    (hT : ∀ θ ≥ s, Tendsto (fun n => ψn n θ) atTop (𝓝 (ψ θ))) :
    ∀ x > 0, Tendsto (fun n => Wn n x) atTop (𝓝 (W x)) := by
  let F (n : ℕ) := Wn (n+N)
  have hWI := (hW.2.2.2.2 s hs (hTail s le_rfl)).1
  have hFI (n : ℕ) := ((hWn (n+N)).2.2.2.2 s hs
    (hTailn (n+N) (Nat.le_add_left _ _) s le_rfl)).1
  have hPos : 0 < ∫ x in Ioi (0 : ℝ), Real.exp (-s*x)*W x := by
    rw [(hW.2.2.2.2 s hs (hTail s le_rfl)).2]
    exact inv_pos.mpr (sub_pos.mpr (hTail s le_rfl))
  have hMom (k : ℕ) :
      Tendsto (fun n => ∫ x in Ioi (0 : ℝ), Real.exp (-(s+(k : ℝ))*x)*F n x)
        atTop (𝓝 (∫ x in Ioi (0 : ℝ), Real.exp (-(s+(k : ℝ))*x)*W x)) := by
    let θ : ℝ := s + (k : ℝ)
    have hθ : s ≤ θ := le_add_of_nonneg_right (Nat.cast_nonneg k)
    change Tendsto (fun n => ∫ x in Ioi (0 : ℝ), Real.exp (-θ*x)*F n x)
      atTop (𝓝 (∫ x in Ioi (0 : ℝ), Real.exp (-θ*x)*W x))
    rw [(hW.2.2.2.2 θ (hs.trans hθ) (hTail θ hθ)).2]
    have hlim := ((hT θ hθ).comp (tendsto_add_atTop_nat N)).sub_const q
    have hh := (continuousAt_inv₀ (sub_ne_zero.mpr (hTail θ hθ).ne')).tendsto.comp hlim
    refine hh.congr fun n => ?_
    exact ((hWn (n+N)).2.2.2.2 θ (hs.trans hθ)
      (hTailn (n+N) (Nat.le_add_left _ _) θ hθ)).2.symm
  intro x hx
  exact (tendsto_add_atTop_iff_nat N).1 (
    LoeffenRenaud2010.Bridges.monotone_scale_laplace_convergence F W s
      (hW.2.2.1.mono Ioi_subset_Ici_self) (fun n => (hWn _).2.2.1.mono Ioi_subset_Ici_self)
      (fun x hx => hW.2.1 x hx.le) (fun n x hx => (hWn _).2.1 x hx.le)
      (fun n => (hWn _).2.2.2.1.mono Ioi_subset_Ici_self) hWI hFI hPos hMom x hx)
