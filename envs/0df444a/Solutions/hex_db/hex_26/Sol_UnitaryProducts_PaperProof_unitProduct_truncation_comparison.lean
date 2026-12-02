-- Prove2me | solution 1 for UnitaryProducts.PaperProof.unitProduct_truncation_comparison
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:14:16.976097+00:00
-- url     : https://prove2.me/submissions/de52d590-2027-4ca6-8c06-4648dd6ba999

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_b7.hex_ff.Def_UnitaryProducts_PaperProof_ThmUnitStepsMax
public import Definitions.hex_0d.hex_82.Def_UnitaryProducts_PaperProof_WalkCutFormula
public import Definitions.hex_a6.hex_09.Def_UnitaryProducts_PaperProof_RotatingFrame
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Theorems.hex_65.hex_e4.Thm_UnitaryProducts_PaperProof_unitProduct_sample_error
public import Theorems.hex_ea.hex_fa.Thm_UnitaryProducts_PaperProof_unitProduct_truncation_split
public import Theorems.hex_ac.hex_5c.Thm_UnitaryProducts_PaperProof_uniform_phase_error_norm


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution {H A : ℝ → 𝕄} (T : ℕ)
    (hH : IsTimeDepHamiltonian H)
    (hA : IsTimeDepHamiltonian A) (X : 𝕄) {B : ℝ}
    (hB : ‖(unitProduct H T).1 - evol (H 1) (-(1 / 2)) * X * evol (H 0) (1 / 2)‖ ≤ B) :
    ‖evol (H 1) (1 / 2) * (unitProduct A T).1 * evol (H 0) (-(1 / 2)) - X‖ ≤
      B + ∑ j ∈ Finset.range T, ‖H ((j : ℝ) / T) - A ((j : ℝ) / T)‖ := by
  have hsplit := unitProduct_truncation_split (A := A) T hH X
  have hexact := hB
  rw [uniform_phase_error_norm _ _ _ _ (hH 0 (by norm_num)) (hH 1 (by norm_num))] at hexact
  exact hsplit.trans ((add_le_add (unitProduct_sample_error T hH hA) hexact).trans_eq (add_comm _
    _))
end UnitaryProducts.PaperProof
