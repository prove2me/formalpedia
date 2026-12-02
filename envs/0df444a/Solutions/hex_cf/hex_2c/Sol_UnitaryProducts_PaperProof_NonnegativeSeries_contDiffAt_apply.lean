-- Prove2me | solution 1 for UnitaryProducts.PaperProof.NonnegativeSeries.contDiffAt_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:56:31.044412+00:00
-- url     : https://prove2.me/submissions/10832959-32c4-4ffe-8dd2-ec602371da2f

module
public import Definitions.hex_2b.hex_0d.Def_UnitaryProducts_PaperProof_UnifiedDerivative
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Theorems.hex_7b.hex_47.Thm_UnitaryProducts_PaperProof_NonnegativeSeries_analytic

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] [Nontrivial E]
namespace UnitaryProducts.PaperProof
namespace NonnegativeSeries
theorem _root_.solution {c : ℕ → ℝ} (hc : NonnegativeSeries c)
    (L : E →L[ℂ] (E →L[ℂ] E)) (a b : E) (ha : ‖L a‖ < 2 * π) :
    ContDiffAt ℂ 1 (fun p : E × E ↦ algebraSeries c (L p.1) p.2) (a, b) := by
  have hs : ContDiffAt ℂ 1 (algebraSeries c : (E →L[ℂ] E) → (E →L[ℂ] E)) (L a) :=
    (hc.analytic _ (mem_ball_zero_iff.mpr ha)).contDiffAt
  have hl : ContDiffAt ℂ 1 (fun p : E × E ↦ L p.1) (a, b) :=
    L.contDiff.contDiffAt.comp (a, b) contDiffAt_fst
  exact (hs.comp (a, b) hl).clm_apply contDiffAt_snd
end NonnegativeSeries
end UnitaryProducts.PaperProof
