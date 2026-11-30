-- Prove2me | solution 1 for QEC.Coding.ClassicalWeightReduction.single_bitIncidenceAt_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T19:39:34.011189+00:00
-- url     : https://prove2.me/submissions/9f512441-6ea7-47ec-b43f-48baf6a82763

import Definitions.hex_6e.hex_07.Def_QEC_Coding_ChainComplex_HomotopyDistance
import Definitions.hex_3e.hex_1c.Def_QEC_Coding_CodeReduction_Classical_Core
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator



set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.ClassicalWeightReduction
open scoped BigOperators
universe u v w
variable {F : Type u} [Field F] [Fintype F] [DecidableEq F]
variable {Check : Type v} {Bit : Type w}
variable [Fintype Check] [DecidableEq Check]
variable [Fintype Bit] [DecidableEq Bit]
variable (R : Check → Bit → Prop) [DecidableRel R]
omit [Fintype F] [DecidableEq F]
namespace QEC.Coding.ClassicalWeightReduction
theorem _root_.solution (e : Incidence R)
    (k : Fin (Fintype.card (BitNeighbor R e.1.2))) :
    (Pi.single (Sum.inl (bitIncidenceAt R e.1.2 k)) 1 :
        Word F (WeightReducedBit R)) (Sum.inl e) =
      (Pi.single k 1 : Word F
        (Fin (Fintype.card (BitNeighbor R e.1.2)))) (bitPosition R e) := by
  classical
  by_cases hk : k = bitPosition R e
  · subst k
    rw [bitIncidenceAt_bitPosition R e]
    simp
  · have he : bitIncidenceAt R e.1.2 k ≠ e := by
      intro h
      apply hk
      have hn : bitNeighborOrder R e.1.2 k = ⟨e.1.1, e.2⟩ := by
        apply Subtype.ext
        exact congrArg (fun x : Incidence R => x.1.1) h
      have hp := congrArg (bitNeighborOrder R e.1.2).symm hn
      simpa [bitPosition] using hp
    simp [hk, he]
end QEC.Coding.ClassicalWeightReduction
