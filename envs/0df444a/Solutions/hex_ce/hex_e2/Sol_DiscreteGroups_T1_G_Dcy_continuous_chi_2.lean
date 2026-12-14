-- Prove2me | solution 2 for DiscreteGroups.T1.G.Dcy.continuous_chi
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:28:39.714662+00:00
-- url     : https://prove2.me/submissions/5be0a576-c0e6-48e7-90e2-5f296845cf92

import Mathlib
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
theorem solution (N : ℕ) : Continuous (chi N) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold chi; first | fun_prop | continuity | measurability | simp_all | aesop)
