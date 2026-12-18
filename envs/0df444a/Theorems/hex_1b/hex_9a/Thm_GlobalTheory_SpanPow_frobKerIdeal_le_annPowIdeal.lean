-- Prove2me | Theorems.hex_1b.hex_9a.Thm_GlobalTheory_SpanPow_frobKerIdeal_le_annPowIdeal
-- name    : GlobalTheory.SpanPow.frobKerIdeal_le_annPowIdeal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T01:32:49.302698+00:00
-- url     : https://prove2.me/theorems/1b9a897f-4363-50e2-a15b-08e9e5b5d2ef
-- title:
--   Span Pow: frob Ker Ideal le ann Pow Ideal
-- statement:
--   The Span Pow construction uses the frob Ker Ideal le ann Pow Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankSpanPowPDivGroupLevelLe.lean#L44-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankSpanPowPDivGroupLevelLe.lean#L44-L53

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_77.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DUnitMemRangeOfMemKerIdeal
import Definitions.hex_19.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankFrobeniusKernelQuotientLePowCotangentStatement
import Definitions.hex_df.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierDualPrimePowConvPairingStatement
import Definitions.hex_53.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRigidExtensionsEqHeightAndDimAddDualStatement
import Definitions.hex_98.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankSpanPowPDivGroupLevelLe
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
open Coalgebra Bialgebra WithConv
open GlobalTheory GlobalTheory.SpanPow
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem GlobalTheory.SpanPow.frobKerIdeal_le_annPowIdeal (h : (p : K) = 0) (G : PDivGroup p K) (r : ℕ) :
    frobKerIdeal (p ^ r) K (G.dual.A r) ≤ annPowIdeal h G r := by sorry
