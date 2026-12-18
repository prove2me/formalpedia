-- Prove2me | Theorems.hex_3a.hex_1f.Thm_GlobalTheory_Fc_nonempty_hyps_of_allRows
-- name    : GlobalTheory.Fc.nonempty_hyps_of_allRows
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T23:47:02.855465+00:00
-- url     : https://prove2.me/theorems/3a1f4847-efcc-5205-af53-bacfc81be0f6
-- title:
--   Fc: nonempty hyps of all Rows
-- statement:
--   The Fc construction uses the nonempty hyps of all Rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NonemptyHypsOfAllRows.lean#L14-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NonemptyHypsOfAllRows.lean#L14-L96

import Mathlib
import Definitions.hex_a6.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotBaseCondFalse
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_4a.hex_c8.Def_Development_AutomorphicArithmetic_CharacterBoxes_ClassSel
import Definitions.hex_c8.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WorkingClassesFrozen
import Definitions.hex_a5.hex_51.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WorkingFamClassCopiesEqFrozenStatement
import Definitions.hex_96.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GenusMassEntryStatement
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AllRows
import Definitions.hex_54.hex_11.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_APerTw
import Definitions.hex_bd.hex_00.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NonemptyHypsOfAllRows
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0c.hex_45.Thm_Formalism_MainNotions_G_ExtremalProjector_R1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory Formalism.MainNotions.RT GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc
open GlobalTheory GlobalTheory.Fc

theorem GlobalTheory.Fc.nonempty_hyps_of_allRows : StandardLattice.SiegelMassRatioCM → LitThin → Formalism.L2.SG.Pf.WuDecayOfGap → Formalism.L2.SG.RowsDef.RowsFinDim → Formalism.L2.SG.RowsPos.TypeP → Formalism.L2.SG.RowsPos.RowNGP → Formalism.L2.SG.RowsPos.RowMainEqP → (∀ D, MassRatioUnderVolume D) → (∀ D, Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.GenusMassAt D 2) → ∀ (KP : ∀ B : GlobalTheory.Mem.Base, Fr B.toPre → Prop) (Q Q' : V4.Slot) (Lk : LkT Bundle) (N : FamClass → Prop) (DR : R1.DefT), (DC.MinkDiv → GroupRetwisting.BaseCond KP ∧ GroupRetwisting.FirstG KP Q ∧ GroupRetwisting.ExportF KP Q ∧ GroupRetwisting.SecondG KP Q Q') → ExBL KP Q Q' Lk → AllRows KP Q Q' Lk N DR → Nonempty (Hyps N DR) := by sorry
