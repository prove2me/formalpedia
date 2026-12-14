-- Prove2me | solution 1 for NAGFlow.Flow.equiv_56_57
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:31:38.21068+00:00
-- url     : https://prove2.me/submissions/b8255d2e-9e0c-4c02-bbb9-9f08076caa21

import Mathlib
import Definitions.hex_44.hex_c2.Def_NAGFlow_Flow_Setting

open Set NAGFlow.Flow

theorem solution {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (f : V → ℝ) (gradf : V → V) (μ γ₀ : ℝ) (hf : NAGFlow.PredCorr.IsS1 f gradf μ) (hγ₀ : 0 < γ₀)
    (x₀ v₀ : V) :
    (∀ x v : ℝ → V, IsSys56 f gradf μ (gammaFn μ γ₀) x₀ v₀ x v →
      IsNAGSolution2 f gradf μ γ₀ x₀ v₀ x) ∧
    (∀ x : ℝ → V, IsNAGSolution2 f gradf μ γ₀ x₀ v₀ x →
      IsSys56 f gradf μ (gammaFn μ γ₀) x₀ v₀ x (fun t => x t + dI x t)) := by
  have rearrange (γ : ℝ) (p q g : V) :
      γ • q + (μ + γ) • p + g = 0 ↔ γ • (p + q) = μ • (-p) - g := by
    conv_rhs => rw [← sub_eq_zero]
    rw [add_smul, smul_add, smul_neg]
    exact iff_of_eq (congrArg (fun z : V => z = 0) (by abel))
  constructor
  · intro x v h
    have heq : EqOn (dI x) (fun t => v t - x t) (Ici 0) := h.eq_x
    have hdx : ContDiffOn ℝ 1 (dI x) (Ici 0) :=
      (h.contDiff_v.sub h.contDiff_x).congr heq
    refine ⟨?_, ?_, h.init_x, ?_⟩
    · exact (contDiffOn_succ_iff_derivWithin (n := 1) (uniqueDiffOn_Ici 0)).mpr
        ⟨h.contDiff_x.differentiableOn_one, by simp, hdx⟩
    · intro t ht
      have hddx : dI (dI x) t = dI v t - dI x t :=
        (derivWithin_congr heq (heq ht)).trans
          (derivWithin_fun_sub (h.contDiff_v.differentiableOn_one t ht)
            (h.contDiff_x.differentiableOn_one t ht))
      rw [rearrange, hddx, add_comm (dI x t), sub_add_cancel, h.eq_v t ht, h.eq_x t ht, neg_sub]
    · rw [h.eq_x 0 le_rfl, h.init_x, h.init_v]
  · intro x h
    have hx : ContDiffOn ℝ 1 x (Ici 0) := h.contDiff.of_le (by norm_num)
    have hdx : ContDiffOn ℝ 1 (dI x) (Ici 0) :=
      h.contDiff.derivWithin (uniqueDiffOn_Ici 0) (by norm_num)
    refine ⟨hx, hx.add hdx, ?_, ?_, h.init_x, ?_⟩
    · intro t _
      abel
    · intro t ht
      have hv : dI (fun s => x s + dI x s) t = dI x t + dI (dI x) t :=
        derivWithin_fun_add (hx.differentiableOn_one t ht) (hdx.differentiableOn_one t ht)
      rw [hv, show x t - (x t + dI x t) = -dI x t by abel]
      exact (rearrange _ _ _ _).mp (h.ode t ht)
    · rw [h.init_x, h.init_dx]
      abel
