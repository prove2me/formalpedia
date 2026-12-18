-- Prove2me | Theorems.hex_02.hex_f6.Thm_GlobalTheory_QuotField_levelRes_surjective
-- name    : GlobalTheory.QuotField.levelRes_surjective
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T02:51:23.484374+00:00
-- url     : https://prove2.me/theorems/02f61068-b0aa-5747-8793-c3413a7884a6
-- title:
--   Quot Field: level Res surjective
-- statement:
--   The Quot Field construction uses the level Res surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsQuotientPDivGroupClosedSubgroupPTorsion.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsQuotientPDivGroupClosedSubgroupPTorsion.lean#L27-L34

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_64.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRetractionMulP
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_fd.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotientFiniteCommGroupSchemeClosedSubgrouStatement
import Definitions.hex_b8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotPDivGroup
import Definitions.hex_39.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivSubgroupQuotientTowerRSEqSRes
import Definitions.hex_b4.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BialgHomFactorThroughSplitInjectionStatement
import Definitions.hex_37.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientTransitionSurjectiveSameSubgroupStatement
import Definitions.hex_52.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotientPDivGroupClosedSubgroupPTorsion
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
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.HTPair
open GlobalTheory GlobalTheory.QuotField
variable {p : ℕ} {O : Type} [CommRing O] (G : PDivGroup p O)

theorem GlobalTheory.QuotField.levelRes_surjective (m : ℕ) : Function.Surjective (levelRes G m) := by sorry
