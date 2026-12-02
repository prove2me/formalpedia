-- Prove2me | solution 1 for MPBSelect.theorem_3_partial_derivatives
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:20:13.875005+00:00
-- url     : https://prove2.me/submissions/d793ee89-b6ce-494e-b718-4739209744e6

import Mathlib
import Definitions.hex_2b.hex_e9.Def_MPBSelect_Problem
import Definitions.hex_03.hex_2b.Def_MPBSelect_Problem_G
import Definitions.hex_f3.hex_da.Def_MPBSelect_Problem_dGdOwn

set_option autoImplicit false
open MPBSelect Filter Topology

private theorem rate_derivative (K A B x : ℝ) (hx : x ≠ 0) (hS : A / x + B ≠ 0) :
    HasDerivAt (fun t : ℝ => K / (2 * (A / t + B)))
      (K / (2 * (A / x + B)) * (A / x ^ 2) / (A / x + B)) x := by
  have h1 : HasDerivAt (fun t : ℝ => A / t) (-A / x ^ 2) x := by
    simpa using! (hasDerivAt_const x A).div (hasDerivAt_id x) hx
  have h2 : HasDerivAt (fun t : ℝ => 2 * (A / t + B))
      (2 * (-A / x ^ 2)) x := (h1.add_const B).const_mul 2
  have h3 := (hasDerivAt_const x K).div h2 (mul_ne_zero (by norm_num) hS)
  convert! h3 using 1 <;> field_simp <;> ring

theorem solution {k B : ℕ} (P : Problem k B) (α : Fin k → Fin B → ℝ)
    (i : Fin k) (b : Fin B) (hi : i ≠ P.ib b) (hαi : 0 < α i b) (hαib : 0 < α (P.ib b) b) :
    HasDerivAt (fun t : ℝ => P.G (Function.update α i (Function.update (α i) b t)) i b)
        (P.dGdOwn α i b) (α i b) ∧
    HasDerivAt
        (fun t : ℝ => P.G (Function.update α (P.ib b) (Function.update (α (P.ib b)) b t)) i b)
        (P.dGdOpt α i b) (α (P.ib b) b) ∧
    P.dGdOpt α i b / P.dGdOwn α i b =
      (P.lam (P.ib b) b ^ 2 / α (P.ib b) b ^ 2) / (P.lam i b ^ 2 / α i b ^ 2) := by
  have hli : 0 < P.lam i b ^ 2 := sq_pos_of_pos (P.lam_pos i b)
  have hlb : 0 < P.lam (P.ib b) b ^ 2 := sq_pos_of_pos (P.lam_pos (P.ib b) b)
  have hden : 0 < P.rateDenom α i b :=
    add_pos (div_pos hli hαi) (div_pos hlb hαib)
  have hgap : P.y i b - P.y (P.ib b) b ≠ 0 :=
    ne_of_gt (sub_pos.mpr (P.ib_spec b i hi))
  have hG : 0 < P.G α i b := by
    rw [Problem.G, if_pos ⟨hαi, hαib⟩]
    exact div_pos (sq_pos_of_ne_zero hgap) (mul_pos (by norm_num) hden)
  refine ⟨?_, ?_, ?_⟩
  · have hd := rate_derivative ((P.y i b - P.y (P.ib b) b) ^ 2)
      (P.lam i b ^ 2) (P.lam (P.ib b) b ^ 2 / α (P.ib b) b) (α i b)
      hαi.ne' hden.ne'
    have hdeq : P.dGdOwn α i b =
        (P.y i b - P.y (P.ib b) b) ^ 2 /
          (2 * (P.lam i b ^ 2 / α i b + P.lam (P.ib b) b ^ 2 / α (P.ib b) b)) *
          (P.lam i b ^ 2 / α i b ^ 2) /
          (P.lam i b ^ 2 / α i b + P.lam (P.ib b) b ^ 2 / α (P.ib b) b) := by
      simp [Problem.dGdOwn, Problem.G, hαi, hαib, Problem.rateDenom]
    rw [hdeq]
    apply hd.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hαi] with t ht
    simp [Problem.G, Function.update, hi, Ne.symm hi, ht, hαib]
  · have hden' : P.lam (P.ib b) b ^ 2 / α (P.ib b) b + P.lam i b ^ 2 / α i b ≠ 0 := by
      simpa only [Problem.rateDenom, add_comm] using hden.ne'
    have hd := rate_derivative ((P.y i b - P.y (P.ib b) b) ^ 2)
      (P.lam (P.ib b) b ^ 2) (P.lam i b ^ 2 / α i b) (α (P.ib b) b)
      hαib.ne' hden'
    have hdeq : P.dGdOpt α i b =
        (P.y i b - P.y (P.ib b) b) ^ 2 /
          (2 * (P.lam (P.ib b) b ^ 2 / α (P.ib b) b + P.lam i b ^ 2 / α i b)) *
          (P.lam (P.ib b) b ^ 2 / α (P.ib b) b ^ 2) /
          (P.lam (P.ib b) b ^ 2 / α (P.ib b) b + P.lam i b ^ 2 / α i b) := by
      simp [Problem.dGdOpt, Problem.G, hαi, hαib, Problem.rateDenom, add_comm]
    rw [hdeq]
    apply hd.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hαib] with t ht
    simp [Problem.G, Function.update, hi, Ne.symm hi, ht, hαi, add_comm]
  · unfold Problem.dGdOpt Problem.dGdOwn
    field_simp [hG.ne', hden.ne', hαi.ne', hαib.ne', (P.lam_pos i b).ne']
