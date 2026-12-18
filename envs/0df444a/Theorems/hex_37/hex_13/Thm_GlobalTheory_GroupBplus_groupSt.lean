-- Prove2me | Theorems.hex_37.hex_13.Thm_GlobalTheory_GroupBplus_groupSt
-- name    : GlobalTheory.GroupBplus.groupSt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T04:04:32.271498+00:00
-- url     : https://prove2.me/theorems/3713722f-aef3-5106-b37c-cfb59334a6ca
-- title:
--   Group Bplus: group St
-- statement:
--   The Group Bplus construction uses the group St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GroupStructureOfHyp.lean#L20-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GroupStructureOfHyp.lean#L20-L29

import Mathlib
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_3c.hex_04.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HenselianLocalRingOfIsAdicComplete_9ef685ba288a59a1
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_97.hex_5b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CubeTheorem_0981a103bc2b86e9
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmAbelianTypePropagationStatement
import Definitions.hex_cf.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleExtensionNormalBaseStatement
import Definitions.hex_f0.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleExtensionUniquenessStatement
import Definitions.hex_54.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupStructureOfHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat
open GlobalTheory GlobalTheory.GroupBplus

theorem GlobalTheory.GroupBplus.groupSt : GlobalTheory.Published.RaynaudExtension → GlobalTheory.Published.GrothendieckOrthogonality → GlobalTheory.Published.DualAbelianScheme →
    GlobalTheory.Published.CubeTheorem → GroupSt := by sorry
