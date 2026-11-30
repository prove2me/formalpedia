-- Prove2me | Theorems.hex_29.hex_7a.Thm_Lean4LPD_PauliString_phaseMul_phase
-- name    : Lean4LPD.PauliString.phaseMul_phase
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T06:57:57.162813+00:00
-- url     : https://prove2.me/theorems/297a656e-22a7-466a-bbfa-eb447c5a3cd6
-- title:
--   Pauli String: phase Mul phase
-- statement:
--   The Pauli String construction uses the phase Mul phase property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/LowWeightPauliDynamics/Pauli/Basic.lean#L297-L298
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/LowWeightPauliDynamics/Pauli/Basic.lean#L297-L298

module
public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Definitions.hex_60.hex_5e.Def_LeanPool_LowWeightPauliDynamics_Pauli_Basic
set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD
open Lean4LPD.PauliString
variable {n : ℕ} {s t u : PauliString n}

theorem Lean4LPD.PauliString.phaseMul_phase (k : ZMod 4) (s : PauliString n) :
    (phaseMul k s).phase = s.phase + k := by sorry

attribute [defeq] Lean4LPD.PauliString.phaseMul_phase
