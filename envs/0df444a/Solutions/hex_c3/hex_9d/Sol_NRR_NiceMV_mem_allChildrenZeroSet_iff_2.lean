-- Prove2me | solution 2 for NRR.NiceMV.mem_allChildrenZeroSet_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:33:05.111047+00:00
-- url     : https://prove2.me/submissions/d6b264c1-c1bc-47ff-97d4-8ed47a431d25

import Definitions.hex_f0.hex_fc.Def_NRR_Multivalued_Operations
import Definitions.hex_1f.hex_92.Def_NRR_Multivalued_PhaseInterfaces
import Definitions.hex_89.hex_93.Def_NRR_Multivalued_ChildEvaluation
set_option autoImplicit true
open NRR.Geometry
open NRR
open NRR.NiceMV
variable {K : Geometry.ConvexBody Plane} {A : ℝ} {n : ℕ}
variable {X : Type*} [MetricSpace X] [CompactSpace X]
variable (sites : EMP.VariableBody.SiteFamily X n)
variable (hA : 0 < A) (hn : 0 < n)
variable (φ : NiceMV (BodySpace K (A / (n : ℝ))))
omit [CompactSpace X]
theorem solution
    (z : (BodySpace K A × X) × SignedInterval) :
    z ∈ φ.allChildrenZeroSet sites hA hn ↔
      ∀ i, φ.childEval sites hA hn z i = 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
