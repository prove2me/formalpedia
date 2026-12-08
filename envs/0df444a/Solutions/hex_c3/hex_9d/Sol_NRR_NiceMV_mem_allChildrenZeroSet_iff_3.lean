-- Prove2me | solution 3 for NRR.NiceMV.mem_allChildrenZeroSet_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:51:12.347783+00:00
-- url     : https://prove2.me/submissions/29443a7a-53d2-4003-97de-856d1cd29590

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold allChildrenZeroSet; try unfold sites; try unfold childEval; first | rfl | ring | abel | norm_num | simp_all | grind)
