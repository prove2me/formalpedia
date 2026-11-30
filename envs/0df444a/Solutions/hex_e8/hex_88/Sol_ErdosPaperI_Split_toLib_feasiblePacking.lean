-- Prove2me | solution 1 for ErdosPaperI.Split.toLib_feasiblePacking
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:00:46.202313+00:00
-- url     : https://prove2.me/submissions/314c1a99-bc62-4004-9463-7a5f2620e891

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ff.hex_5d.Def_ErdosPaperI_StrongDuality
public import Definitions.hex_f4.hex_c6.Def_ErdosPaperI_Solution
public import Theorems.hex_f5.hex_4f.Thm_ErdosPaperI_Split_toLib_edgeMem

set_option autoImplicit true
@[expose] public section
public section
open ErdosPaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
namespace ErdosPaperI
namespace Split
theorem _root_.solution (G : Split) (w : G.Triangle → ℝ) :
    G.toLib.FeasiblePacking w ↔ G.FeasiblePacking w := by
  have hfilter : ∀ e : G.Edge, (Finset.univ.filter (fun T => G.toLib.edgeMem e T)) =
      Finset.univ.filter (fun T => G.edgeMem e T) := by
    intro e; ext T
    exact (Finset.mem_filter.trans (and_congr Iff.rfl (G.toLib_edgeMem e T))).trans
      (@Finset.mem_filter _ (fun T => G.edgeMem e T)
        (fun T => Classical.propDecidable _) _ _).symm
  unfold PaperI.Split.FeasiblePacking Split.FeasiblePacking
  exact and_congr Iff.rfl (forall_congr' fun e =>
    Iff.of_eq (congrArg (fun s => ∑ T ∈ s, w T ≤ 1) (hfilter e)))
end Split
end ErdosPaperI
