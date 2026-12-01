-- Prove2me | solution 1 for ThreeFlow.Inst.exists_fortyData_of_pairs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:37:43.812953+00:00
-- url     : https://prove2.me/submissions/ebc2cb67-33ca-458a-9816-563e8fbcc65c

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Theorems.hex_f0.hex_b7.Thm_ThreeFlow_Ends_lift_of_ne
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
public import Theorems.hex_3f.hex_62.Thm_ThreeFlow_Inst_mk_pair
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
attribute [local simp] ThreeFlow.Inst.contrRoot_z
attribute [local simp] ThreeFlow.Inst.contrW_z


attribute [local simp] ThreeFlow.Inst.forty_z

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E}
namespace ThreeFlow.Inst
theorem _root_.solution (hI : I.Good) (hdig : I.NoDigon) {u : V} (hu : u ∈ I.W)
    {x1 y1 x2 y2 : E} (hx1 : x1 ∈ I.M.cut {u}) (hy1 : y1 ∈ I.M.cut {u})
    (hx2 : x2 ∈ I.M.cut {u}) (hy2 : y2 ∈ I.M.cut {u})
    (d1 : x1 ≠ y1) (d2 : x1 ≠ x2) (d3 : x1 ≠ y2) (d4 : y1 ≠ x2) (d5 : y1 ≠ y2) (d6 : x2 ≠ y2)
    (hcov : ∀ e ∈ I.M.cut {u}, e = x1 ∨ e = y1 ∨ e = x2 ∨ e = y2)
    (hR1 : ¬ (other I.M u x1 = I.z ∧ other I.M u y1 = I.z))
    (hR2 : ¬ (other I.M u x2 = I.z ∧ other I.M u y2 = I.z)) :
    ∃ p1 q1 a1 b1 p2 q2 a2 b2, FortyData I u p1 q1 a1 b1 p2 q2 a2 b2 := by
  obtain ⟨p1, q1, a1, b1, hpq1, hP1, hb1⟩ := mk_pair hI hdig hu hx1 hy1 d1 hR1
  obtain ⟨p2, q2, a2, b2, hpq2, hP2, hb2⟩ := mk_pair hI hdig hu hx2 hy2 d6 hR2
  have hn : p2 ≠ p1 ∧ p2 ≠ q1 ∧ q2 ≠ p1 ∧ q2 ≠ q1 := by
    rcases hpq1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hpq2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> simp_all)
  refine ⟨p1, q1, a1, b1, p2, q2, a2, b2, hP1, ⟨hP2.hpq, hP2.hp.lift_of_ne hn.1 hn.2.1,
    hP2.hq.lift_of_ne hn.2.2.1 hn.2.2.2, hP2.hua, hP2.hub, hP2.hab⟩, hu, hb1, hb2, ?_⟩
  intro e he
  rcases hcov e he with rfl | rfl | rfl | rfl <;>
    rcases hpq1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hpq2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
end ThreeFlow.Inst
