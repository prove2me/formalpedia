-- Prove2me | Theorems.hex_0f.hex_20.Thm_GlobalTheory_DefStab_isTest_indicator_comm
-- name    : GlobalTheory.DefStab.isTest_indicator_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:54:49.049727+00:00
-- url     : https://prove2.me/theorems/0f204441-e350-55d7-92d6-3e6acfff27d5
-- title:
--   Def Stab: is Test indicator comm
-- statement:
--   The Def Stab construction uses the is Test indicator comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteFormStabilizerFiniteAwayFromP.lean#L64-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DefiniteFormStabilizerFiniteAwayFromP.lean#L64-L91

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_ff.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalPairValueLinear
import Definitions.hex_6b.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupTestFunctionSupportBoundedDenominators
import Definitions.hex_4c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootFlatPushforwardGeoFun
import Definitions.hex_a9.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSumsVanishOfTrivialFlags
import Definitions.hex_62.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntOfDenLe
import Definitions.hex_fd.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDenBdd
import Definitions.hex_cd.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteFormStabilizerFiniteAwayFromP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.DefStab
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.DefStab.isTest_indicator_comm (G : HTGroup p) (K' : Subgroup (Gr G 1))
    (hK : Subgroup.Commensurable K' (KHT p G.m G.n 1 G.Fw)) :
    IsTest (sigG G 1) (KHT p G.m G.n 1 G.Fw) K' (Set.indicator (K' : Set (Gr G 1)) 1) := by sorry
