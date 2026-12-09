-- Prove2me | Theorems.hex_32.hex_57.Thm_DynApproxIdx_Main_native_fixed_scale_initialization
-- name    : DynApproxIdx.Main.native_fixed_scale_initialization
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T21:37:53.21159+00:00
-- url     : https://prove2.me/theorems/32578166-08d4-5083-ba7d-d6900c885a97
-- title:
--   Fixed-scale initialization meets its actual online time and space obligations
-- statement:
--   For any operation handler following the initialization, the compiled word RAM reads exactly the supplied two words, initializes the complete shared parse directory and leaves the next operation pending. It takes linear time and at most linearly many live words throughout every execution, uniformly in the word width and random tape.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_7f.hex_cd.Def_DynApproxIdx_Main_FixedScaleControllerLayout

namespace DynApproxIdx.Main

open DynApproxIdx.Main.FixedScaleController DynApproxIdx.Main.RangeTree.RAM DynBrooks

theorem native_fixed_scale_initialization (b power : ℕ) :
    (initProgram b power).room ∧
    (∀ (k scale R : ℕ) (s : NatState) (tail : List ℕ),s.input=k::scale::tail → 2 ≤ scale → k ≤ scale →
      2*rectangleBase (arenaSize b power scale) (levels b scale)+100 < R →
      ∃ ticks d,BEval R (initProgram b power) s ticks d ∧ ticks ≤ initTicks b power scale ∧ Initialized b power k scale s d) ∧
    (∃ (d C : ℕ),0 < C ∧ ∀ (k scale w : ℕ),2 ≤ scale → k ≤ scale → d*Nat.clog 2 (scale+3) ≤ w →
      ∀ (body : DynBrooks.Program) (ω : ℕ→BitVec w) (ops : List (List ℕ)),let P:=assemble b power body
        WithinBounds P ω [k,scale] ops 0 ((C:ℝ)*scale) ((C:ℝ)*scale) ∧
        ∃ steps,steps ≤ C*scale ∧ let c:=initConfig w [k,scale];let z:=run P ω c steps
          complete P ω c=some z ∧ opTime P ω [k,scale] ops 0=(steps:ℕ∞) ∧
          Initialized b power k scale (FixedScaleController.observe c) (FixedScaleController.observe z) ∧
          ∀ j ≤ steps,(run P ω c j).coinPos=c.coinPos) := by sorry

end DynApproxIdx.Main
