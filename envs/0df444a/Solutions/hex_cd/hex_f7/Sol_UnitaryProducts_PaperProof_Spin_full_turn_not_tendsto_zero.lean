-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.full_turn_not_tendsto_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:43:22.615799+00:00
-- url     : https://prove2.me/submissions/d9fc8008-ef34-4e89-a881-2f8a5998b6a3

module
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Definitions.hex_9d.hex_89.Def_UnitaryProducts_PaperProof_SpinConsequences
public import Theorems.hex_a7.hex_a0.Thm_UnitaryProducts_PaperProof_Spin_full_turn_antiphase

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Set Complex Real Filter
open scoped Topology
open UnitaryProducts UnitaryProducts.Paper
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
open UnitaryProducts.PaperProof.Spin
namespace UnitaryProducts.PaperProof.Spin
theorem _root_.solution (U : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hU : ∀ T : ℕ, 0 < T → IsEvolution
      (fun t ↦ family (2 * π) (2 * π) (t / T)) (U T) 0 T) :
    ¬ Tendsto (fun T : ℕ ↦
      ‖evol (family (2 * π) (2 * π) 1) (1 / 2) *
        (unitProduct (family (2 * π) (2 * π)) T).1 *
        evol (family (2 * π) (2 * π) 0) (-(1 / 2)) - U T T‖) atTop (𝓝 0) := by
  intro hz
  have h := tendsto_nhds_unique (full_turn_antiphase U hU).2 hz
  norm_num at h
end UnitaryProducts.PaperProof.Spin
