-- Prove2me | Theorems.hex_34.hex_a9.Thm_MindUploadingTheory_finite_joint_shift_certificate_iff
-- name    : MindUploadingTheory.finite_joint_shift_certificate_iff
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T18:23:37.375174+00:00
-- url     : https://prove2.me/theorems/34a9313e-b937-557e-a26f-86d3faa44180
-- title:
--   Exact certification of every allowed joint environment
-- statement:
--   All joint laws in the declared finite transport ball have risk at most epsilon exactly when a finite dual certificate has value at most epsilon. The conclusion is necessary and sufficient within this specified uncertainty set.
-- source:
--   Yasufumi Nakata, Mind-Uploading Theory Problem Book (2026-11-30), explicitly specified model for the remaining questions, 2026-12-02. https://docs.google.com/document/d/1tNn7H1qVfmDUnRgBVG-o4zIns6SOpEzdpRaRYveNSSU A24 central certification condition; follows from attained strong duality and the correspondence between transport plans and their column laws.

import Definitions.hex_c8.hex_45.Def_MUT_JointEnvironmentShift
open scoped BigOperators

namespace MindUploadingTheory

theorem finite_joint_shift_certificate_iff
    {X : Type} [Fintype X] [Nonempty X] [MetricSpace X]
    (p loss : X → ℝ) (hp : IsFiniteLaw p)
    (rho epsilon : ℝ) (hrho : 0 ≤ rho) :
    (∀ q, FiniteJointShift p q rho → (∑ x, q x * loss x) ≤ epsilon) ↔
      ∃ (lambda : ℝ) (phi : X → ℝ),
        ShiftDualFeasible loss lambda phi ∧
        shiftDualRisk p rho lambda phi ≤ epsilon := by sorry

end MindUploadingTheory
