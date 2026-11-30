-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.ColumnElementGluing.continuous_blkAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:33:30.689625+00:00
-- url     : https://prove2.me/submissions/1728a26a-9c1e-4d1a-957a-dfb586525205

import Definitions.hex_40.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_AvgData
import Definitions.hex_20.hex_4b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_TransversalSums_ContinuousBlkAtApply
import Theorems.hex_c6.hex_de.Thm_P2M_PositivityTheory_RgUd_Form_ColumnElementGluing_Glue_continuous_blkAt__425a6abfda46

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
theorem _root_.solution (n N : ℕ) (h : n ≤ N) : Continuous (blkAt k n N h) := by
  exact Glue.continuous_blkAt' n N h
end PositivityTheory.RgUd.Form.ColumnElementGluing
