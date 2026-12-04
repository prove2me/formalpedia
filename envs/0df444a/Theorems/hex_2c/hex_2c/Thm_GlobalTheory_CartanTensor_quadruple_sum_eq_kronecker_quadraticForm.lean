-- Prove2me | Theorems.hex_2c.hex_2c.Thm_GlobalTheory_CartanTensor_quadruple_sum_eq_kronecker_quadraticForm
-- name    : GlobalTheory.CartanTensor.quadruple_sum_eq_kronecker_quadraticForm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:57:22.039179+00:00
-- url     : https://prove2.me/theorems/2c2c58cc-e0f6-5743-b487-0c90f7a350df
-- title:
--   Cartan Tensor: quadruple sum eq kronecker quadratic Form
-- statement:
--   The Cartan Tensor construction uses the quadruple sum eq kronecker quadratic Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorCartanInvolutionInvariantAndPositive.lean#L53-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorCartanInvolutionInvariantAndPositive.lean#L53-L58

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c4.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorCartanInvolutionInvariantAndPositive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
open GlobalTheory GlobalTheory.CartanTensor
open Matrix
open scoped Kronecker ComplexOrder
variable {n d : ℕ}

theorem GlobalTheory.CartanTensor.quadruple_sum_eq_kronecker_quadraticForm (P : Matrix (Fin n) (Fin n) ℂ) (Q : Matrix (Fin d) (Fin d) ℂ) (x : Matrix (Fin n) (Fin d) ℂ) :
    (∑ i, ∑ j, ∑ k, ∑ l, x i j * P i k * Q j l * star (x k l)) =
      star (fun p : Fin n × Fin d => star (x p.1 p.2)) ⬝ᵥ ((P ⊗ₖ Q) *ᵥ fun p : Fin n × Fin d => star (x p.1 p.2)) := by sorry
