-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.ColumnElementGluing.lvlChar_colEl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:08:20.185433+00:00
-- url     : https://prove2.me/submissions/aede3377-685f-4a35-a132-62960ee232ec

import Definitions.hex_40.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_AvgData
import Definitions.hex_20.hex_4b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_TransversalSums_ContinuousBlkAtApply
import Theorems.hex_2a.hex_1f.Thm_P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_lvlChar_colEl__a8da4aa2dfc0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.ColumnElementGluing
open PositivityTheory.RgUd.Form
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open Glue
namespace PositivityTheory.RgUd.Form.ColumnElementGluing
theorem _root_.solution (ψ : AddChar k Circle) {m N : ℕ} (h : m + 2 ≤ N) (x : Fin (m + 1) → k) :
    lvlChar k ψ N (m + 1) ⟨colEl k m N h x, colEl_mem_derUnip h x⟩ = Circle.toUnits (ψ (xi0 k m ⬝ᵥ x)) := by
  exact Glue.lvlChar_colEl' ψ h x
end PositivityTheory.RgUd.Form.ColumnElementGluing
