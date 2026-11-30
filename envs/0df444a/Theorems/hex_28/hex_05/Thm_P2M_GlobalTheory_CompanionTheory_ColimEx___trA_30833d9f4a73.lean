-- Prove2me | Theorems.hex_28.hex_05.Thm_P2M_GlobalTheory_CompanionTheory_ColimEx___trA_30833d9f4a73
-- name    : P2M_GlobalTheory_CompanionTheory_ColimEx___trA_30833d9f4a73
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:24:43.629136+00:00
-- url     : https://prove2.me/theorems/2805ca67-3d94-5d51-912d-ec566cac815b
-- title:
--   P2 M Global Theory Companion Theory Colim Ex   tr A 30833d9f4a73: P2 M Global Theory Companion Theory Colim Ex   tr A 30833d9f4a73
-- statement:
--   The P2 M Global Theory Companion Theory Colim Ex   tr A 30833d9f4a73 construction uses the P2 M Global Theory Companion Theory Colim Ex   tr A 30833d9f4a73 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DirectedSystemTrR.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DirectedSystemTrR.lean#L65-L67

import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_dc.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DirectedSystemTrR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ColimEx
variable {A : Type} [CommRing A] {G : ℕ → Type} [∀ n, CommRing (G n)] [∀ n, Algebra A (G n)]
  (f : ∀ n, G n →ₐ[A] G (n + 1))

theorem P2M_GlobalTheory_CompanionTheory_ColimEx___trA_30833d9f4a73 (i j : ℕ) (h : i ≤ j) (x : G i) : ι f j (trA f i j h x) = ι f i x := by sorry

alias «GlobalTheory».«CompanionTheory».«ColimEx».«ι_trA» := P2M_GlobalTheory_CompanionTheory_ColimEx___trA_30833d9f4a73
