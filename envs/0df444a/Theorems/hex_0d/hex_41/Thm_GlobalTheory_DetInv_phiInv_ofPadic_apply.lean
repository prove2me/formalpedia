-- Prove2me | Theorems.hex_0d.hex_41.Thm_GlobalTheory_DetInv_phiInv_ofPadic_apply
-- name    : GlobalTheory.DetInv.phiInv_ofPadic_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:31:58.194121+00:00
-- url     : https://prove2.me/theorems/0d4109e3-e65c-4e23-806f-202f0b405202
-- title:
--   Det Inv: phi Inv of Padic apply
-- statement:
--   The Det Inv construction uses the phi Inv of Padic apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentQuotientDatumCompat.lean#L40-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentQuotientDatumCompat.lean#L40-L48

import Mathlib
import Definitions.hex_44.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasisOfBot
import Definitions.hex_e6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentMatrixLocalSplitStatement
import Definitions.hex_1a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarActionStatement
import Definitions.hex_ea.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixSandwichTraceEqStatement
import Definitions.hex_c3.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrderStatement
import Definitions.hex_15.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentQuotientDatumCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv

theorem GlobalTheory.DetInv.phiInv_ofPadic_apply (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O] (c : ℤ_[p]) :
    phiInv p O (ofPadic p O c) = ofPadic p O c := by sorry
