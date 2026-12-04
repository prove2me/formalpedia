-- Prove2me | solution 1 for PositivityTheory.ThKG.LocalRamifiedLeviRestriction.mb_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:19:14.889478+00:00
-- url     : https://prove2.me/submissions/f32f6d19-45e4-4cd0-b4d2-033eb48cebfb

import Definitions.hex_2b.hex_21.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSurj
import Definitions.hex_b4.hex_94.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_ExistsInvar
import Theorems.hex_ea.hex_e2.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_cont_cur
import Theorems.hex_c5.hex_3a.Thm_PositivityTheory_KCo_bx_compact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.LocalRamifiedLeviRestriction
open GlobalTheory.WeilM Filter Topology ValuativeRel Matrix PositivityTheory.KCo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
namespace PositivityTheory.ThKG.LocalRamifiedLeviRestriction
theorem _root_.solution (c : k) : IsCompact (mb m n c : Set (Matrix m n k)) := by
  have := (bx_compact (S := m × n) c).image (cont_cur (k := k))
  convert this using 1
  ext S
  exact ⟨fun h => ⟨fun x => S x.1 x.2, fun x => h x.1 x.2, rfl⟩, by rintro ⟨b, hb, rfl⟩ i j; exact hb (i, j)⟩
end PositivityTheory.ThKG.LocalRamifiedLeviRestriction
