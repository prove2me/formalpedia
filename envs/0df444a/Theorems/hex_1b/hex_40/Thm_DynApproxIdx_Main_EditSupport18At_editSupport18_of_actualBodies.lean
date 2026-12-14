-- Prove2me | Theorems.hex_1b.hex_40.Thm_DynApproxIdx_Main_EditSupport18At_editSupport18_of_actualBodies
-- name    : DynApproxIdx.Main.EditSupport18At.editSupport18_of_actualBodies
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-14T15:00:56.178331+00:00
-- url     : https://prove2.me/theorems/1b40f5a4-1b1b-5bf7-b9f0-ac2ce29fa1c6
-- title:
--   Edit half of Theorem 1.1 at exponent four and $K=\max(C_0,10^{24})$: actual bodies give the installed edit contract
-- statement:
--   At clock exponent four and counting constant $K=\max(C_0,10^{24})$, a certificate of the actual edit bodies of the fixed-scale word-RAM machine — per-patch published certificates, body equalities and the directory and slack allowances along the repaired first/nonempty split — yields the installed edit run contract: for every restricted workload and every admissible word size, each insertion and deletion of the workload is completed by the committed update program with the recorded result and the cell and step budgets of the interface.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, Sections 3.2 and 8-9, Appendix B (native edit construction); constants from the machine-checked clock audit of the published directory charge.

import Definitions.hex_55.hex_9b.Def_DynApproxIdx_Main_ActualBodies18

namespace DynApproxIdx.Main.EditSupport18At

open DynApproxIdx.Main
open DynBrooks FixedScaleInterface Wave16Edit Wave17Counting

theorem editSupport18_of_actualBodies {queries : ℕ → Program}
    {C₀ d₀ w k s : ℕ} {σ : List Op} {ops : ℕ → FragmentPass}
    (hk : 1 ≤ k) (hseq : RestrictedSeq k s σ)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) =
      if j % 2 = 0 then .runs else .pairs)
    (hw : handlerWidth d₀ * Nat.clog 2 (s + maxLen k σ + maxWord σ + 3) ≤ w)
    (hactual : DynApproxIdx.Main.Wave18Edit.ActualBodiesAt18 queries C₀ k s σ ops (w := w)) :
    EditSupport 2 4 0 1 (committedUpdates (DynApproxIdx.Main.FixedScaleDispatch.startPc 0 1) combinedUpdateBody) queries
      (countingK18 C₀) k s σ Set.univ (finalUniformImage18 w k s σ ops) := by sorry

end DynApproxIdx.Main.EditSupport18At
