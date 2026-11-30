-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.ColumnElementGluing.Glue.derUnip_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:08:12.965595+00:00
-- url     : https://prove2.me/submissions/408c259b-37ea-4c5c-b9b7-186ee16982fd

import Definitions.hex_40.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_AvgData
import Definitions.hex_20.hex_4b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_TransversalSums_ContinuousBlkAtApply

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
open PositivityTheory.RgUd.Form.ColumnElementGluing.Glue
namespace PositivityTheory.RgUd.Form.ColumnElementGluing.Glue
theorem _root_.solution {N n n' : ℕ} (hn : n ≤ n') : derUnip k N n' ≤ derUnip k N n := by
  intro u hu
  rw [mem_derUnip_iff] at hu ⊢
  exact ⟨hu.1, fun i j hj => hu.2 i j (by omega)⟩
end PositivityTheory.RgUd.Form.ColumnElementGluing.Glue
