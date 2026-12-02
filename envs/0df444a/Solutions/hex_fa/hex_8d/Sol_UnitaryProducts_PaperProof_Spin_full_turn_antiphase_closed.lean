-- Prove2me | solution 1 for UnitaryProducts.PaperProof.Spin.full_turn_antiphase_closed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:29:34.735179+00:00
-- url     : https://prove2.me/submissions/2a8f772f-dead-434c-a919-81a888b084ca

module
public import Definitions.hex_a4.hex_ff.Def_UnitaryProducts_PaperProof_PrecessingSpin
public import Definitions.hex_9d.hex_89.Def_UnitaryProducts_PaperProof_SpinConsequences
public import Theorems.hex_a9.hex_94.Thm_UnitaryProducts_PaperProof_Spin_evol_involution
public import Theorems.hex_0b.hex_e1.Thm_UnitaryProducts_PaperProof_Spin_full_turn_product
public import Theorems.hex_9d.hex_07.Thm_UnitaryProducts_PaperProof_Spin_full_turn_residual_limit
public import Theorems.hex_34.hex_a2.Thm_UnitaryProducts_PaperProof_Spin_pauli_relations
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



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
theorem _root_.solution :
    Tendsto (fun T : ℕ ↦
      evol Z ((2 * π) / 2) * evol (((2 * π * T : ℝ) • X) - (2 * π) • Z) (1 / 2) +
      evol (family (2 * π) (2 * π) 1) (1 / 2) *
        (unitProduct (family (2 * π) (2 * π)) T).1 *
        evol (family (2 * π) (2 * π) 0) (-(1 / 2))) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply (full_turn_residual_limit (2 * π)).congr'
  filter_upwards [eventually_ge_atTop 1] with T hT
  rw [full_turn_product (2 * π) (by omega)]
  have hp : evol Z π = -1 := by
    rw [evol_involution pauli_relations.2.2.1 pauli_relations.2.2.2.2.2.1]
    simp
  have hp2 : evol Z (2 * π) = 1 := by
    rw [evol_involution pauli_relations.2.2.1 pauli_relations.2.2.2.2.2.1]
    simp
  rw [show 2 * π / 2 = π by ring, hp, hp2, neg_one_mul]
  rw [← norm_neg]
  congr 1
  abel
end UnitaryProducts.PaperProof.Spin
