-- Prove2me | solution 1 for NRR.NiceMV.mem_allChildrenZeroSet_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:55:51.684596+00:00
-- url     : https://prove2.me/submissions/34a756b8-fd3c-4ccf-9233-ecba606389b5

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
namespace NRR.NiceMV
theorem _root_.solution
    (z : (BodySpace K A × X) × SignedInterval) :
    z ∈ φ.allChildrenZeroSet sites hA hn ↔
      ∀ i, φ.childEval sites hA hn z i = 0 :=
  Iff.rfl
end NRR.NiceMV
