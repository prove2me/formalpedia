-- Prove2me | solution 1 for RMT.sampleCovarianceDeviation_isSymm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:53:23.43803+00:00
-- url     : https://prove2.me/submissions/be6b7ae1-09b5-44bf-bcc1-52045edb3946

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (sampleCovarianceDeviation A).IsSymm := by
  have hgram : (A.conjTranspose * A).IsSymm := by
    rw [← Matrix.isHermitian_iff_isSymm]
    exact Matrix.isHermitian_conjTranspose_mul_self A
  refine Matrix.IsSymm.ext ?_
  intro i j
  have hji : (A.conjTranspose * A) j i = (A.conjTranspose * A) i j :=
    Matrix.IsSymm.apply hgram i j
  have hji' : (A.transpose * A) j i = (A.transpose * A) i j := by
    simpa using hji
  have hone : (1 : Matrix (Fin n) (Fin n) ℝ) j i = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
    by_cases hij : i = j
    · subst j
      rfl
    · have hji_ne : j ≠ i := fun h => hij h.symm
      simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne hji_ne]
  change (((m : ℝ)⁻¹ • (A.conjTranspose * A) -
      (1 : Matrix (Fin n) (Fin n) ℝ)) j i) =
    (((m : ℝ)⁻¹ • (A.conjTranspose * A) -
      (1 : Matrix (Fin n) (Fin n) ℝ)) i j)
  calc
    (((m : ℝ)⁻¹ • (A.conjTranspose * A) -
        (1 : Matrix (Fin n) (Fin n) ℝ)) j i)
        = (m : ℝ)⁻¹ * (A.transpose * A) j i -
            (1 : Matrix (Fin n) (Fin n) ℝ) j i := by simp
    _ = (m : ℝ)⁻¹ * (A.transpose * A) i j -
            (1 : Matrix (Fin n) (Fin n) ℝ) i j := by rw [hji', hone]
    _ = (((m : ℝ)⁻¹ • (A.conjTranspose * A) -
        (1 : Matrix (Fin n) (Fin n) ℝ)) i j) := by simp
end RMT
