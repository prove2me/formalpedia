-- Prove2me | Theorems.hex_21.hex_06.Thm_P2M_GlobalTheory_ShiftLam__Multi_sum_smul_bfa9d1ec2ae9
-- name    : P2M_GlobalTheory_ShiftLam__Multi_sum_smul_bfa9d1ec2ae9
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:42:55.94414+00:00
-- url     : https://prove2.me/theorems/2106be53-edfe-527a-8095-18c4596cef6c
-- title:
--   P2 M Global Theory Shift Lam  Multi sum smul bfa9d1ec2ae9: P2 M Global Theory Shift Lam  Multi sum smul bfa9d1ec2ae9
-- statement:
--   The P2 M Global Theory Shift Lam  Multi sum smul bfa9d1ec2ae9 construction uses the P2 M Global Theory Shift Lam  Multi sum smul bfa9d1ec2ae9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrAlphaDeterminantValuation.lean#L14-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrAlphaDeterminantValuation.lean#L14-L34

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_52.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrDeterminantProductOrdersStatement
import Definitions.hex_18.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrDeterminantFrameRankStatement
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrAlphaDeterminantOrderStatement
import Definitions.hex_33.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisQuotientLatticeEigenStatement
import Definitions.hex_0d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumEigenMultiplicityStatement
import Definitions.hex_b9.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicRingHomEqCanonicalStatement
import Definitions.hex_e0.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrAlphaDeterminantValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.ShiftLam

theorem P2M_GlobalTheory_ShiftLam__Multi_sum_smul_bfa9d1ec2ae9 {K V : Type} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (z : Fin n → V) :
    exteriorPower.ιMulti K n (fun i => ∑ j, M i j • z j) = M.det • exteriorPower.ιMulti K n z := by sorry

alias «GlobalTheory».«ShiftLam».«ιMulti_sum_smul» := P2M_GlobalTheory_ShiftLam__Multi_sum_smul_bfa9d1ec2ae9
