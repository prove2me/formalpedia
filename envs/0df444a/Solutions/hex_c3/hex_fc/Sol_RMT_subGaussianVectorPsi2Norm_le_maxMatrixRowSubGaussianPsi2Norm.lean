-- Prove2me | solution 1 for RMT.subGaussianVectorPsi2Norm_le_maxMatrixRowSubGaussianPsi2Norm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:56:47.696161+00:00
-- url     : https://prove2.me/submissions/cefb5336-46f8-466b-a247-7184e4e393b7

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {m n : ℕ}
    (A : Fin m → Fin n → Ω → ℝ) (μ : Measure Ω) (i : Fin m) :
    subGaussianVectorPsi2Norm (randomMatrixRowVector A i) μ ≤
      maxMatrixRowSubGaussianPsi2Norm A μ := by
  classical
  unfold maxMatrixRowSubGaussianPsi2Norm
  rw [dif_pos (show (Finset.univ : Finset (Fin m)).Nonempty from ⟨i, Finset.mem_univ i⟩)]
  exact Finset.le_sup'
    (f := fun i => subGaussianVectorPsi2Norm (randomMatrixRowVector A i) μ)
    (Finset.mem_univ i)
end RMT
