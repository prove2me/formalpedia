-- Prove2me | solution 1 for RMT.inner_randomMatrix_eq_sum_entries
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:28:15.753149+00:00
-- url     : https://prove2.me/submissions/db9e79d7-08df-460d-80fe-e3eb97cc399d

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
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
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {m n : ℕ}
    (A : Fin m → Fin n → Ω → ℝ) (ω : Ω)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    inner ℝ ((randomMatrix A ω).toEuclideanLin x) y =
      ∑ p : Fin m × Fin n, (x p.2 * y p.1) * A p.1 p.2 ω := by
  change inner ℝ (WithLp.toLp 2 ((randomMatrix A ω).mulVec x.ofLp)) y =
    ∑ p : Fin m × Fin n, (x p.2 * y p.1) * A p.1 p.2 ω
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct, randomMatrix_apply]
  have hprod :
      (∑ p : Fin m × Fin n, (x.ofLp p.2 * y.ofLp p.1) * A p.1 p.2 ω) =
        ∑ i : Fin m, ∑ j : Fin n, (x.ofLp j * y.ofLp i) * A i j ω := by
    simpa using
      (Finset.sum_product' (Finset.univ : Finset (Fin m)) (Finset.univ : Finset (Fin n))
        (fun i j => (x.ofLp j * y.ofLp i) * A i j ω))
  rw [hprod]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring
end RMT
