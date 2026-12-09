-- Prove2me | Theorems.hex_31.hex_d0.Thm_DynApproxIdx_Main_native_measured_anchor_path_copy
-- name    : DynApproxIdx.Main.native_measured_anchor_path_copy
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:58:39.300118+00:00
-- url     : https://prove2.me/theorems/31d070fd-b978-5bcb-8100-6cc5dfa241a9
-- title:
--   Native logarithmic anchor-directory updates with exact per-path allocation
-- statement:
--   Machine execution allocates exactly nine words per visited node and shares every unaffected subtree. The command realizes both suffix-gap translation and stable identifier retirement on the frozen anchor directory.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_04.hex_a3.Def_DynApproxIdx_Main_MeasuredAnchorPathCopy

namespace DynApproxIdx.Main

open DynApproxIdx.Main.MeasuredAnchorRAMLookup DynApproxIdx.Main.MeasuredAnchorArena DynApproxIdx.Main.MeasuredAnchorPathCopy DynApproxIdx.Main.RangeTree.RAM DynBrooks

theorem native_measured_anchor_path_copy (axis : Axis) :
    (copyCmd axis).room ∧
    (∀ (t : Tree) (q : ℕ),pathNodes axis q t ≤ height t+1 ∧ ∀ tally off,(choose axis tally off q t).item=target axis q t) ∧
    (∀ (R top p q : ℕ) (s : NatState) (x : Payload) (t : Tree),Ready R top p q s axis x t → Copied R top q s axis x t) ∧
    (∀ (σ w top p q : ℕ) (s : NatState) (x : Payload) (t : Tree),Ready (cap σ) top p q s axis x t →
      8*((copyCmd axis).degree+1)*Nat.clog 2 (σ+3) ≤ w →
      ∀ (P : Program) (ω : ℕ→BitVec w) (pc : ℕ) (c : Config w),c.pc=pc → At P pc ((copyCmd axis).emit.code pc) → Matches s (view c) →
        let finish:=top+9*pathNodes axis q t
        ∃ steps,steps ≤ ((copyCmd axis).emit.size+2)*(14*(height t+1)+10) ∧ let out:=run P ω c steps
          out.pc=pc+(copyCmd axis).emit.size ∧ (out.mem 6).toNat=finish ∧
          placed (cap σ) finish (fun j=>(out.mem j).toNat) top (replaceAt axis q x t) ∧
          out.input=c.input ∧ out.output=c.output ∧
          (∀ j,Outside 64 j → j≠6 → j≠50 → j≠51 → (j<top ∨ finish ≤ j) → out.mem j=c.mem j) ∧
          (∀ i,i<steps → ¬IsCompleted P (run P ω c i)) ∧ ∀ i ≤ steps,(run P ω c i).coinPos=c.coinPos) ∧
    ∀ (h : ℕ) (t : FrozenAnchorCoordinates.Node),MeasuredSequence.Good FrozenAnchorCoordinates.operations h t →
      height (encode gapPayload t) ≤ 2*h ∧
      (∀ ins q,shiftShape ins q (encode gapPayload t)=encode gapPayload (FrozenAnchorCoordinates.shiftTree ins q t).1) ∧
      ∀ q,retireShape q (encode gapPayload t)=encode gapPayload (FrozenAnchorDirectory.clearTree q t).1 := by sorry

end DynApproxIdx.Main
