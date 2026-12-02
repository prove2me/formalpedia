-- Prove2me | solution 1 for HansenPedersen.Internal.offDiagCLM_inj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:56:04.392785+00:00
-- url     : https://prove2.me/submissions/acbb8eb5-8d35-49bd-ab76-2a93fa99246a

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
namespace HansenPedersen.Internal
theorem _root_.solution {a₁ b₁ a₂ b₂ : K →L[ℂ] K}
    (h : offDiagCLM a₁ b₁ = offDiagCLM a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  constructor
  · ext x
    have hx := congrArg
      (fun T : (WithLp 2 (K × K)) →L[ℂ] (WithLp 2 (K × K)) =>
        (T (WithLp.toLp 2 (0, x))).fst) h
    simpa using hx
  · ext x
    have hx := congrArg
      (fun T : (WithLp 2 (K × K)) →L[ℂ] (WithLp 2 (K × K)) =>
        (T (WithLp.toLp 2 (x, 0))).snd) h
    simpa using hx
end HansenPedersen.Internal
