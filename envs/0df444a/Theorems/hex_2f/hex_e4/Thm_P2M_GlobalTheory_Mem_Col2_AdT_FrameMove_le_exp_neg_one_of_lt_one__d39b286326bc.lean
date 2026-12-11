-- Prove2me | Theorems.hex_2f.hex_e4.Thm_P2M_GlobalTheory_Mem_Col2_AdT_FrameMove_le_exp_neg_one_of_lt_one__d39b286326bc
-- name    : P2M_GlobalTheory_Mem_Col2_AdT_FrameMove_le_exp_neg_one_of_lt_one__d39b286326bc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:58:05.573313+00:00
-- url     : https://prove2.me/theorems/2fe4017f-97bc-5fa8-814d-7fce977d1f9d
-- title:
--   P2 M Global Theory Mem Col2 Ad T Frame Move le exp neg one of lt one  d39b286326bc: P2 M Global Theory Mem Col2 Ad T Frame Move le exp neg one of lt one  d39b286326bc
-- statement:
--   The P2 M Global Theory Mem Col2 Ad T Frame Move le exp neg one of lt one  d39b286326bc construction uses the P2 M Global Theory Mem Col2 Ad T Frame Move le exp neg one of lt one  d39b286326bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartReadsAtClassGL.lean#L62-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartReadsAtClassGL.lean#L62-L68

import Mathlib
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_7f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicMatrixCongruenceBadPrimeIffCompletionStatement
import Definitions.hex_37.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPrinCongOfSm
import Definitions.hex_32.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartTiedLevelChain
import Definitions.hex_b4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedInvMulLe
import Definitions.hex_84.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulSubOneLeOfValuation
import Definitions.hex_29.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartReadsAtClassGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.AdT GlobalTheory.Mem.Col2.AdT.FrameMove
open GlobalTheory.Mem.Col2.LevFun GlobalTheory.Mem.Col2.Splice
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem P2M_GlobalTheory_Mem_Col2_AdT_FrameMove_le_exp_neg_one_of_lt_one__d39b286326bc {γ : WithZero (Multiplicative ℤ)} (h : γ < 1) : γ ≤ WithZero.exp (-((1 : ℕ) : ℤ)) := by sorry

alias «GlobalTheory».«Mem».«Col2».«AdT».«FrameMove».«le_exp_neg_one_of_lt_one'» := P2M_GlobalTheory_Mem_Col2_AdT_FrameMove_le_exp_neg_one_of_lt_one__d39b286326bc
