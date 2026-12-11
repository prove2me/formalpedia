-- Prove2me | solution 1 for DynApproxIdx.Main.native_rejected_live_edit_ready
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T08:11:11.037215+00:00
-- url     : https://prove2.me/submissions/22af1eee-8d12-4f73-bc76-5dc40bee7d28

import Definitions.hex_03.hex_82.Def_DynApproxIdx_Main_NativeRejectedLive
import Theorems.hex_8c.hex_50.Thm_DynApproxIdx_Main_native_preserve_signature_heap_frame

open DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeRejectedLive
open DynApproxIdx.Main.SignatureArena
open DynApproxIdx.Main.NativeLetterIngress (Edit rootAt highAt inverseAt)
open DynApproxIdx.Main.NativeEnterRejectedMode (width middle descriptor scratch)

/-- Placement and height of an optional tree depend only on the heap above cell 127. -/
private theorem rootMove {B R top p : ℕ} {s u : NatState} {x : Option Bin}
    (same : ∀j,128 ≤ j → u.mem j=s.mem j) (r : rootAt B R top s p x) (h : highAt s p x) :
    rootAt B R top u p x ∧ highAt u p x := by
  cases x with
  | none => exact ⟨r,trivial⟩
  | some b =>
    have moved := native_preserve_signature_heap_frame B R top 128 B top p s u b r le_rfl le_rfl
      (fun j hj => by have := h j hj;omega) (fun j lo _ => same j lo)
    refine ⟨moved.1,?_⟩
    intro j hj
    change j∈SignatureProvenance.roots u.mem p b at hj
    exact h j (by rw [←moved.2];exact hj)

theorem solution : NativeRejectedLive.Spec := by
  intro R U inv B top i t L old T e s live valid radixFit roomBound reserve tagAt posAt rawAt
  have scaleU := live.scale.1
  have descInv := live.scale.2.1
  have scratchR := live.scale.2.2
  have topLo := live.arena.1
  have radixLo := live.arena.2.1
  have namesU := live.arena.2.2
  have lenR := live.raw.2.1
  have invR := live.raw.2.2
  have topW : top ≤ width U := le_trans (by omega) roomBound
  refine ⟨⟨topLo,topW,?_,?_,?_,?_⟩,roomBound,live.flag,live.config,?_⟩
  · unfold width middle;omega
  · unfold middle descriptor;omega
  · exact descInv.trans' (by omega)
  · unfold scratch at scratchR;omega
  intro u u48 u47 u58 u59 regs
  have heap (j : ℕ) (lo : 128 ≤ j) : u.mem j=s.mem j :=
    regs j (by simp [NativeFallbackEditFrame.editRegisters];omega)
  have reg (j : ℕ) (h : j∉63::NativeFallbackEditFrame.editRegisters) : u.mem j=s.mem j := regs j h
  have dictU := rootMove heap live.dict.1 live.dict.2
  have treeU := rootMove heap live.tree.1 live.tree.2
  have c137 : u.mem 137=s.mem 137 := heap 137 (by omega)
  have c160 : u.mem 160=s.mem 160 := heap 160 (by omega)
  rw [←c137] at dictU
  have radixBig : 3 ≤ e.radix B := by
    cases e <;> simp [Edit.radix] <;> omega
  have radixR : e.radix B < R := by
    have : e.radix B < (e.radix B)^3 := by
      calc e.radix B = (e.radix B)^1 := (pow_one _).symm
        _ < (e.radix B)^3 := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  exact {
    ingress := {
      limits := ⟨topLo,radixLo,radixFit,le_trans (by omega) roomBound,by unfold width middle;omega,
        by unfold middle descriptor;omega,descInv,by omega⟩
      dict := dictU.1
      dictHigh := dictU.2
      model := live.model
      baseRoot := treeU.1
      baseSlot := c160
      baseSpells := live.text
      valid := valid
      below := by omega
      position := (reg 45 (by simp [NativeFallbackEditFrame.editRegisters])).trans posAt
      inputTag := (reg 4 (by simp [NativeFallbackEditFrame.editRegisters])).trans tagAt
      raw := by
        cases e with
        | insertion a => exact (reg 46 (by simp [NativeFallbackEditFrame.editRegisters])).trans rawAt
        | deletion => trivial
      cursor := (heap 136 (by omega)).trans live.cursor.1
      radix := (heap 138 (by omega)).trans live.cursor.2.1
      width := u47
      midPtr := u58
      rowPtr := u59
      rawPtr := u48
      rawBound := live.raw.1
      inverse := fun id a h => (heap _ (by unfold descriptor at descInv;omega)).trans (live.inverse id a h)
      widths := fun j x h => (heap _ (by unfold width;omega)).trans (live.widths j x h) }
    sound := live.sound.1
    count := live.sound.2
    highBase := treeU.2
    fits := ⟨radixR,lenR⟩
    reserve := reserve }
