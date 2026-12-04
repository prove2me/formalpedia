-- Prove2me | Theorems.hex_07.hex_05.Thm_CrystallineSemistableComparison_formalIn
-- name    : CrystallineSemistableComparison.formalIn
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T02:33:53.592535+00:00
-- url     : https://prove2.me/theorems/0705599a-8163-5e29-b1db-f2ab68692642
-- title:
--   Crystalline Semistable Comparison: formal In
-- statement:
--   The Crystalline Semistable Comparison construction uses the formal In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/Formal.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/Formal.lean#L20-L23

import Mathlib
import Definitions.hex_a2.hex_7d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_EtProps
import Definitions.hex_ef.hex_9e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_Inputs
import Definitions.hex_26.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiIsoHypercohomologyBijective
import Definitions.hex_1c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyCoefficientLongExactSequence
import Definitions.hex_48.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyNegativeVanishingDegreeZero
import Definitions.hex_ec.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyBijectiveOfSupportBijective
import Definitions.hex_e5.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupProductGradedCommRingAxiomsHold
import Definitions.hex_c0.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupChernKummerPullbackNaturality
import Definitions.hex_b5.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyCoefficientRingInvariance
import Definitions.hex_a6.hex_00.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_Formal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open CrystallineSemistableComparison

theorem CrystallineSemistableComparison.formalIn : FormalIn := by sorry
