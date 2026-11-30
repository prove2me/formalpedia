-- Prove2me | solution 1 for DiskNice.smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:36:02.906359+00:00
-- url     : https://prove2.me/submissions/308f59b6-2c69-4d02-b71c-bc56101da892

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
open DiskNice
variable {w v : ℂ → ℝ}
namespace DiskNice
theorem _root_.solution (c : ℝ) (hw : DiskNice w) : DiskNice (fun z => c * w z) := by
  obtain ⟨O, hO, hDO, hwO, h0⟩ := hw
  exact ⟨O, hO, hDO, contDiffOn_const.mul hwO, fun z hz => by simp [h0 z hz]⟩
end DiskNice
