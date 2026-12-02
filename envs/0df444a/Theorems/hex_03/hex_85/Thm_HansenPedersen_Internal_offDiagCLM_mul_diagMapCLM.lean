-- Prove2me | Theorems.hex_03.hex_85.Thm_HansenPedersen_Internal_offDiagCLM_mul_diagMapCLM
-- name    : HansenPedersen.Internal.offDiagCLM_mul_diagMapCLM
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:55:56.444508+00:00
-- url     : https://prove2.me/theorems/03858175-da40-5f3a-abaa-aa32bc9319bb
-- title:
--   Internal: off Diag CLM mul diag Map CLM
-- statement:
--   Right multiplication of an off-diagonal map by a diagonal map.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/Core.lean#L135-L139
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/Core.lean#L135-L139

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

theorem HansenPedersen.Internal.offDiagCLM_mul_diagMapCLM (a b c d : K →L[ℂ] K) :
    offDiagCLM a b * diagMapCLM c d = offDiagCLM (a * d) (b * c) := by sorry
