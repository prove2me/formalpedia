-- Prove2me | Theorems.hex_0a.hex_72.Thm_Lean4LPD_PauliString_stayAct_zero
-- name    : Lean4LPD.PauliString.stayAct_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T07:29:13.795158+00:00
-- url     : https://prove2.me/theorems/0a720ed1-3567-4cf6-90d3-c7f2134f863a
-- title:
--   Pauli String: stay Act zero
-- statement:
--   Zero is preserved by the unchanged branch; supporting lemma for
--   `apd:thm:layer_inflow`.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/LowWeightPauliDynamics/Pauli/LayerFlow.lean#L147-L149
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/LowWeightPauliDynamics/Pauli/LayerFlow.lean#L147-L149

module
public import Definitions.hex_3b.hex_e2.Def_LeanPool_LowWeightPauliDynamics_Pauli_Flow
public import Definitions.hex_f0.hex_10.Def_LeanPool_LowWeightPauliDynamics_Pauli_LayerWitness
public import Definitions.hex_8d.hex_81.Def_LeanPool_LowWeightPauliDynamics_Schur
public import Definitions.hex_30.hex_e1.Def_LeanPool_LowWeightPauliDynamics_Pauli_LayerFlow
set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD Lean4LPD.PauliString
open Finset Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ}

theorem Lean4LPD.PauliString.stayAct_zero (G : PauliString n) (θ : ℝ) : stayAct G θ 0 = 0 := by sorry
