-- Prove2me | solution 1 for RMT.HasIndependentMeanZeroSubGaussianUpperTriangle.randomMatrix_isSymm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:58:46.70544+00:00
-- url     : https://prove2.me/submissions/3de9cd2e-59ff-44fc-9420-caf8d4fd796b

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply


attribute [local simp] RMT.randomMatrix_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
namespace RMT
namespace HasIndependentMeanZeroSubGaussianUpperTriangle
theorem _root_.solution {n : ℕ}
    {A : Fin n → Fin n → Ω → ℝ} {μ : Measure Ω}
    (hA : HasIndependentMeanZeroSubGaussianUpperTriangle A μ) (ω : Ω) :
    (randomMatrix A ω).IsSymm := by
  refine Matrix.IsSymm.ext ?_
  intro i j
  exact (hA.symmetric ω i j).symm
end HasIndependentMeanZeroSubGaussianUpperTriangle
end RMT
