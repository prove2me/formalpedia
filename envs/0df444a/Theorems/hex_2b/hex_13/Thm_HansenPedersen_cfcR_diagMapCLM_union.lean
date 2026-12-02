-- Prove2me | Theorems.hex_2b.hex_13.Thm_HansenPedersen_cfcR_diagMapCLM_union
-- name    : HansenPedersen.cfcR_diagMapCLM_union
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:56:47.004767+00:00
-- url     : https://prove2.me/theorems/2b13c2c4-857b-5b77-98a1-03bcea97d66e
-- title:
--   Hansen Pedersen: cfc R diag Map CLM union
-- statement:
--   Real CFC of a block diagonal operator is computed on the two diagonal blocks,
--   provided `f` is continuous on the union of the two real spectra.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/UnitaryBlockMatrix.lean#L58-L96
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/UnitaryBlockMatrix.lean#L58-L96

import Definitions.hex_ce.hex_a2.Def_Quantum_TraceInequality_BasicTheorems
import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
import Definitions.hex_13.hex_9d.Def_Quantum_TraceInequality_UnitaryBlockMatrix
set_option autoImplicit true
open HansenPedersen
universe u
open CFC MeasureTheory
open scoped Topology
open Filter
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [ContinuousFunctionalCalculus ℝ (L ℋ) IsSelfAdjoint] [Nontrivial (L ℋ)]
open Internal
omit [Nontrivial (L ℋ)]

theorem HansenPedersen.cfcR_diagMapCLM_union {f : ℝ → ℝ} {a b : L ℋ}
    (hf : ContinuousOn f (spectrum ℝ a ∪ spectrum ℝ b))
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) :
    cfc (R := ℝ) f (HansenPedersen.Internal.diagMapCLM a b) =
      HansenPedersen.Internal.diagMapCLM (cfc (R := ℝ) f a) (cfc (R := ℝ) f b) := by sorry
