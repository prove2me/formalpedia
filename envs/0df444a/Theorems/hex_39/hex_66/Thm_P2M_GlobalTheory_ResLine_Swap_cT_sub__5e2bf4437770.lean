-- Prove2me | Theorems.hex_39.hex_66.Thm_P2M_GlobalTheory_ResLine_Swap_cT_sub__5e2bf4437770
-- name    : P2M_GlobalTheory_ResLine_Swap_cT_sub__5e2bf4437770
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T04:28:13.041377+00:00
-- url     : https://prove2.me/theorems/39666735-a8a7-5054-a131-6148ce893e1f
-- title:
--   P2 M Global Theory Res Line Swap c T sub  5e2bf4437770: P2 M Global Theory Res Line Swap c T sub  5e2bf4437770
-- statement:
--   The P2 M Global Theory Res Line Swap c T sub  5e2bf4437770 construction uses the P2 M Global Theory Res Line Swap c T sub  5e2bf4437770 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoLeAndExistsRatPtsSwap.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoLeAndExistsRatPtsSwap.lean#L22-L24

import Mathlib
import Definitions.hex_a9.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactSpaceAxis
import Definitions.hex_86.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinResidueLine_af037336095268b2
import Definitions.hex_39.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLeAndExistsRatPtsSwap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.StdPar GlobalTheory.ResLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ResLine GlobalTheory.ResLine.Swap
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField F] [NumberField E]

theorem P2M_GlobalTheory_ResLine_Swap_cT_sub__5e2bf4437770 (σ : E →ₐ[F] E) {a b : Type} (M N : Matrix a b E) :
    Formalism.UG.cT (σ : E →+* E) (M - N) = Formalism.UG.cT (σ : E →+* E) M - Formalism.UG.cT (σ : E →+* E) N := by sorry

alias «GlobalTheory».«ResLine».«Swap».«cT_sub'» := P2M_GlobalTheory_ResLine_Swap_cT_sub__5e2bf4437770
