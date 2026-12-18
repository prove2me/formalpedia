-- Prove2me | solution 1 for GlobalTheory.T.propositionCOneUsedTuples_one_of_tiesAt_sizeAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:29:08.453836+00:00
-- url     : https://prove2.me/submissions/6bb74ebd-6fd6-41d2-a6a9-049336c249d0

import Mathlib
import Definitions.hex_01.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetTableBoundConstantOneOfChainAgreement
import Definitions.hex_82.hex_15.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetSplitAmb
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_60.hex_35.Def_Formalism_LocalToGlobal_GroupLattices_AdmissibleAtGeneratorPlaces
import Definitions.hex_61.hex_8f.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaj
import Definitions.hex_fa.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetTableBoundConstantOneOfChainAgreementStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_99.hex_68.Thm_GlobalTheory_AtG_jetTableBound_constantOne_of_chainAgreement


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Fc GlobalTheory.Mem.Top GlobalTheory.AtG
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : JetSplitAmb → ∀ (D : D7) (L : SizeData₂ D) (EX : ErrX D) (Dx : DivX D), (∀ μ, (μ = D.what₂.mu0 ∨ ∃ w, μ = D.what₂.muAt w) → TiesAt D EX Dx μ) → (∀ i, GlobalTheory.IndefiniteRowSideFullHecke.BadPrimesPeriodBound.SizeAt D i) → Formalism.L2.G.Adm2InU.UsedTuplesBoundByConstant D L EX 1 := by
  first | exact @GlobalTheory.AtG.jetTableBound_constantOne_of_chainAgreement | exact GlobalTheory.AtG.jetTableBound_constantOne_of_chainAgreement | (intros; apply GlobalTheory.AtG.jetTableBound_constantOne_of_chainAgreement <;> assumption)
end _root_.GlobalTheory.T
