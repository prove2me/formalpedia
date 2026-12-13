-- Prove2me | solution 2 for Lean4LPD.PauliString.stayAct_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:17.585358+00:00
-- url     : https://prove2.me/submissions/11b970ff-de3d-4a78-9e5c-c8ac10ccfb13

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
theorem solution (G : PauliString n) (θ : ℝ)
    (y : EuclideanSpace ℂ (PauliIndex n)) (p : PauliIndex n) :
    (stayAct G θ y).ofLp p =
      if sympForm G (herm p) = 0 then y.ofLp p else (Real.cos θ : ℂ) * y.ofLp p := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold y.ofLp; first | rfl | simp_all | ring | omega | grind | aesop)
