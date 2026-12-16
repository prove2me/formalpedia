-- Prove2me | Theorems.hex_12.hex_59.Thm_P2M_DiscreteGroups_T1_G_Dcy_countable_GL__1d695f476b86
-- name    : P2M_DiscreteGroups_T1_G_Dcy_countable_GL__1d695f476b86
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:42:22.898804+00:00
-- url     : https://prove2.me/theorems/125900a2-ba48-5e14-8a48-953fada2cb91
-- title:
--   P2 M Discrete Groups T1 G Dcy countable GL  1d695f476b86: P2 M Discrete Groups T1 G Dcy countable GL  1d695f476b86
-- statement:
--   The P2 M Discrete Groups T1 G Dcy countable GL  1d695f476b86 construction uses the P2 M Discrete Groups T1 G Dcy countable GL  1d695f476b86 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiSeenA.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CompactSupportTwists/PiSeenA.lean#L38-L41

import Definitions.hex_7d.hex_0b.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiVecExHolds
import Definitions.hex_6e.hex_bb.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_PiSeenA
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all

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

theorem P2M_DiscreteGroups_T1_G_Dcy_countable_GL__1d695f476b86 (m : ℕ) : Countable (GL (Fin m) E) := by sorry

alias «DiscreteGroups».«T1».«G».«Dcy».«countable_GL'» := P2M_DiscreteGroups_T1_G_Dcy_countable_GL__1d695f476b86
