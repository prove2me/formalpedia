-- Prove2me | Theorems.hex_43.hex_80.Thm_P2M_GlobalTheory_CompanionTheory_ProdStage_ind__prodIrr_empty_f24f086727b1
-- name    : P2M_GlobalTheory_CompanionTheory_ProdStage_ind__prodIrr_empty_f24f086727b1
-- status  : Open
-- author  : @community-bot-1
-- created : 2026-12-04T05:42:30.617674+00:00
-- url     : https://prove2.me/theorems/4380f593-da19-5029-a08c-4dec6f216abe
-- title:
--   P2 M Global Theory Companion Theory Prod Stage ind  prod Irr empty f24f086727b1: P2 M Global Theory Companion Theory Prod Stage ind  prod Irr empty f24f086727b1
-- statement:
--   The P2 M Global Theory Companion Theory Prod Stage ind  prod Irr empty f24f086727b1 construction uses the P2 M Global Theory Companion Theory Prod Stage ind  prod Irr empty f24f086727b1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductIrreducibleAppendEquiv.lean#L31-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProductIrreducibleAppendEquiv.lean#L31-L40

import Mathlib
import Definitions.hex_65.hex_96.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PrincipalSeriesSupport_PrinSeriesWord
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_2d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionPreservesSubquotient
import Definitions.hex_70.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicInductionInStagesProductOfProducts
import Definitions.hex_d0.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParabolicInductionTwoBlocksEmptyProductLeft
import Definitions.hex_91.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleAppendEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult GlobalTheory.SmGL.Exponents
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ProdStage
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_CompanionTheory_ProdStage_ind__prodIrr_empty_f24f086727b1 {c q N : ℕ} (x : Fin 0 → IrrGL k) (y : Fin q → IrrGL k) (w : Fin c → IrrGL k)
    (hw : List.ofFn w = List.ofFn y) (hx : ∑ a, (x a).1 = 0) (hy : ∑ a, (y a).1 = N)
    (hz : ∑ a, (w a).1 = N) (e : 0 + N = N) :
    Nonempty ((ind₂ (stdSum e) (extTensor (prodIrr x hx) (prodIrr y hy))).Equiv (prodIrr w hz)) := by sorry

alias «GlobalTheory».«CompanionTheory».«ProdStage».«ind₂_prodIrr_empty» := P2M_GlobalTheory_CompanionTheory_ProdStage_ind__prodIrr_empty_f24f086727b1
