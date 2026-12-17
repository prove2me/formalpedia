-- Prove2me | Theorems.hex_38.hex_ff.Thm_GlobalTheory_MiTop_trueE_of_trueD
-- name    : GlobalTheory.MiTop.trueE_of_trueD
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:09:34.909915+00:00
-- url     : https://prove2.me/theorems/38ff8847-e665-5d35-9043-5747953ac129
-- title:
--   Mi Top: true E of true D
-- statement:
--   The Mi Top construction uses the true E of true D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NonvanishingFromTruePack.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NonvanishingFromTruePack.lean#L23-L24

import Mathlib
import Definitions.hex_a7.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PtRows
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BrgStdR
import Definitions.hex_57.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsScaleWithBoundedGamma
import Definitions.hex_61.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueDOfTruePack
import Definitions.hex_6b.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RamShareOfFreeT
import Definitions.hex_b1.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RamBigOfRamShare
import Definitions.hex_07.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HdNumbers
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DiagCorollary
import Definitions.hex_1b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelPrimeWindow
import Definitions.hex_c8.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiveLeHalfKfk
import Definitions.hex_f1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinrankKerPuLeHsDev
import Definitions.hex_e5.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConstantsExistForBundleStatement
import Definitions.hex_58.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DegreeHypothesisAllMembersStatement
import Definitions.hex_2b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NonvanishingFromTruePack
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc GlobalTheory.MiS GlobalTheory.Fam
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MiTop
open GlobalTheory.Core.Rk

theorem GlobalTheory.MiTop.trueE_of_trueD {D : D7} (h : TrueD D) : TrueE D := by sorry
