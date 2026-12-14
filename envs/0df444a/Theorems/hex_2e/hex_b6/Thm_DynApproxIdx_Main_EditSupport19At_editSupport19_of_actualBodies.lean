-- Prove2me | Theorems.hex_2e.hex_b6.Thm_DynApproxIdx_Main_EditSupport19At_editSupport19_of_actualBodies
-- name    : DynApproxIdx.Main.EditSupport19At.editSupport19_of_actualBodies
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-14T16:27:18.513266+00:00
-- url     : https://prove2.me/theorems/2eb6063a-87ff-5f08-90c3-8f7ad64b0977
-- title:
--   Edit half of Theorem 1.1 at the repaired E19 certificate (exponent four, $K=\max(C_0,10^{24})$)
-- statement:
--   At clock exponent four and counting constant $K=\max(C_0,10^{24})$, the repaired actual-body certificate of the fixed-scale word-RAM machine — the first-edit and non-empty branches, the per-patch published certificates and body equalities, and the folded directory reserve that charges the walk's step limit to the clock budget and the static allocation plus the directory step and cell slack to the space budget — yields the installed edit run contract: for every restricted workload and every admissible word size, each insertion and deletion is completed by the committed update program with the recorded result inside the stated cell and step budgets.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, Sections 3.2 and 8-9, Appendix B; certificate shape from the machine-checked budget audits of waves 21-25.

import Definitions.hex_57.hex_9d.Def_DynApproxIdx_Main_ActualBodies19

namespace DynApproxIdx.Main.EditSupport19At

open DynBrooks
open DynApproxIdx.Main
open DynApproxIdx.Main.FixedScaleController (header arenaSize levels)
open DynApproxIdx.Main.FixedScaleDispatch (machine startPc endPc charge overhead)
open DynApproxIdx.Main.NativeDirectFixedScaleInvariant (Image Invariant editHistory)
open DynApproxIdx.Main.NativeAssembleCoinFixedScale (Handoff)
open DynApproxIdx.Main.NativeSimpleEdit (EditBody EditPrefix EditBodySlack)
open DynApproxIdx.Main.FixedScaleInterface
open DynApproxIdx.Main.NativeRejectedHardQuery (flagCell)
open DynApproxIdx.Main.NativeFallbackLedger (counted)
open DynApproxIdx.Main.NativeCellCountFrame (cellsIn)
open DynApproxIdx.Main.Wave9RouteA (editOfOp)
open DynApproxIdx.Main.RangeTree.RAM (cap)
open DynApproxIdx.Main.OrderedNameTable MeasuredSequence SignatureArena
open DynApproxIdx.Main.Wave12Counting
open DynApproxIdx.Main.Wave12Edit
open DynApproxIdx.Main.Wave14Counting
open DynApproxIdx.Main.Wave16Edit
open DynApproxIdx.Main.Wave17Edit
open DynApproxIdx.Main.Wave17Counting
open DynApproxIdx.Main.Wave24Edit

/-- The edit half of `FinalHandlerRuns19` at the repaired 19 certificate. -/
theorem editSupport19_of_actualBodies {queries : ℕ → Program}
    {C₀ d₀ w k s : ℕ} {σ : List Op} {ops : ℕ → FragmentPass}
    (hk : 1 ≤ k) (hseq : RestrictedSeq k s σ)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) =
      if j % 2 = 0 then .runs else .pairs)
    (hw : handlerWidth d₀ * Nat.clog 2 (s + maxLen k σ + maxWord σ + 3) ≤ w)
    (hactual : ActualBodiesAt19 queries C₀ k s σ ops (w := w)) :
    EditSupport 2 4 0 1 (committedUpdates (startPc 0 1) combinedUpdateBody) queries
      (countingK18 C₀) k s σ Set.univ (finalUniformImage19 w k s σ ops) := by sorry

end DynApproxIdx.Main.EditSupport19At
