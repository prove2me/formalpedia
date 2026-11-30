-- Prove2me | solution 1 for SeveralComplexVariables.summable_norm_pi_geometric
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:12:35.486475+00:00
-- url     : https://prove2.me/submissions/1f842086-73d8-4c84-a970-97c2d3ae737c

module
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Definitions.hex_d1.hex_ea.Def_SeveralComplexVariables_CauchyIntegral
public import Definitions.hex_1e.hex_42.Def_SeveralComplexVariables_CauchySeries
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii



set_option autoImplicit true
@[expose] public section
public section
open Complex Filter Function MeasureTheory Metric Set
open scoped Classical ENNReal NNReal Real Topology
open SeveralComplexVariables
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
namespace SeveralComplexVariables
theorem _root_.solution {K : Type*} [NormedCommRing K]
    {d : ℕ} (x : Fin d → K) (hx : ∀ i, ‖x i‖ < 1) :
    Summable fun m : Fin d → ℕ => ‖∏ i, x i ^ m i‖ := by
  induction d with
  | zero =>
      exact (hasSum_single (0 : Fin 0 → ℕ) fun m hm =>
        (hm (Subsingleton.elim _ _)).elim).summable
  | succ d ih =>
      let e := Fin.consEquiv (fun _ : Fin (d + 1) => ℕ)
      have hhead : Summable (fun n : ℕ => ‖x 0 ^ n‖) :=
        summable_norm_geometric_of_norm_lt_one (hx 0)
      have htail := ih (fun i => x i.succ) (fun i => hx i.succ)
      have hprod := hhead.mul_of_nonneg htail (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      rw [← e.summable_iff]
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hprod
      intro p
      simpa only [Function.comp_apply, e, Fin.consEquiv_apply, Fin.prod_univ_succ,
        Fin.cons_zero, Fin.cons_succ] using
        norm_mul_le (x 0 ^ p.1) (∏ i, x i.succ ^ p.2 i)
end SeveralComplexVariables
