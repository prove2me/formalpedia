-- Prove2me | solution 3 for Lean4LPD.LayerCounterexample.pf2Output_eq_four_layers
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:35:05.584239+00:00
-- url     : https://prove2.me/submissions/b559349e-de65-4554-8603-73b18da85175

module
public import Definitions.hex_30.hex_e1.Def_LeanPool_LowWeightPauliDynamics_Pauli_LayerFlow
public import Definitions.hex_5a.hex_ce.Def_LeanPool_LowWeightPauliDynamics_Pauli_Discard
public import Definitions.hex_33.hex_86.Def_LeanPool_LowWeightPauliDynamics_Pauli_LayerCounterexample
set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD Lean4LPD.LayerCounterexample
open PauliString LayerWitness Finset
attribute [local irreducible] layerAct
theorem solution (θ : ℝ) :
    pf2Output θ = layerConj (L₁.map fun G => (G, θ))
      (layerConj (L₂.map fun G => (G, θ))
        (layerConj (L₂.map fun G => (G, θ))
          (layerConj (L₁.map fun G => (G, θ)) (toMatrix (Z 3))))) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold pf2Output; try unfold layerConj; try unfold map; first | rfl | ring | abel | norm_num | simp_all | grind)
