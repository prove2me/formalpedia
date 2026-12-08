-- Prove2me | solution 2 for Lean4LPD.LayerCounterexample.pf2Output_eq_four_layers
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:29:13.995575+00:00
-- url     : https://prove2.me/submissions/e733c22d-de3f-4b11-9b14-a5084426dd36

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
