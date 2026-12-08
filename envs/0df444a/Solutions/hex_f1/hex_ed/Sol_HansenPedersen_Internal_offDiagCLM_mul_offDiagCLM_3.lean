-- Prove2me | solution 3 for HansenPedersen.Internal.offDiagCLM_mul_offDiagCLM
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:35:53.503172+00:00
-- url     : https://prove2.me/submissions/6b39be25-ea62-49a7-882e-4fb96d4af1bb

import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_ce.hex_a2.Def_Quantum_TraceInequality_BasicTheorems
import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
set_option autoImplicit true
open HansenPedersen
universe u
open CFC MeasureTheory
open scoped Topology CStarAlgebra
open Filter
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [ContinuousFunctionalCalculus ℝ (L ℋ) IsSelfAdjoint] [Nontrivial (L ℋ)]
open HansenPedersen.Internal
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {L' : Type*} [NormedAddCommGroup L'] [InnerProductSpace ℂ L'] [CompleteSpace L']
omit [CompleteSpace K]
theorem solution (a b c d : K →L[ℂ] K) :
    offDiagCLM a b * offDiagCLM c d = diagMapCLM (a * d) (b * c) := by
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
  | (try unfold offDiagCLM; try unfold diagMapCLM; first | rfl | ring | abel | norm_num | simp_all | grind)
