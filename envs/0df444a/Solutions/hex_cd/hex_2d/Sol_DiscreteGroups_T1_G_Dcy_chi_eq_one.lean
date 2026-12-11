-- Prove2me | solution 1 for DiscreteGroups.T1.G.Dcy.chi_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T17:31:55.787565+00:00
-- url     : https://prove2.me/submissions/40a6a19e-3f26-4763-868b-30408cd47993

import Definitions.hex_7d.hex_0b.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiVecExHolds
import Definitions.hex_6e.hex_bb.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiSeenA
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.all false
noncomputable section
open NumberField Matrix MeasureTheory Filter Set
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.Desc
open scoped ENNReal
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G DiscreteGroups.T1.G.Dcy
attribute [local instance] borelH
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace DiscreteGroups.T1.G.Dcy
theorem _root_.solution {N : ℕ} {s : ℝ} (h : |s| ≤ N) : chi N s = 1 := by
  unfold chi
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]
end DiscreteGroups.T1.G.Dcy
