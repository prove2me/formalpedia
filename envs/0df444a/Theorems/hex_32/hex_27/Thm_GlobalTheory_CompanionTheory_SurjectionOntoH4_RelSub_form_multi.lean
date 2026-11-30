-- Prove2me | Theorems.hex_32.hex_27.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSub_form_multi
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.form_multi
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:51:26.713262+00:00
-- url     : https://prove2.me/theorems/3227a82b-ddbc-5201-b413-244f30d993d1
-- title:
--   Rel Sub: form multi
-- statement:
--   The Rel Sub construction uses the form multi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelativeFormsMapMemSpan.lean#L251-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelativeFormsMapMemSpan.lean#L251-L261

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_24.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonLNegMul
import Definitions.hex_96.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExceptionalIdealLeSpanPosDegree
import Definitions.hex_83.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativeFormsMapMemSpan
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
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
variable {K : Type} [Field K] {n d : ℕ}
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A]

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.form_multi {N : Type} [AddCommMonoid N] [Module K N] {a : ℕ} (Φ : Om K A a →ₗ[K] N) (T : Submodule K N)
    (y₀ : A) (V : Fin a → Set A) (h : ∀ x : Fin a → A, (∀ i, x i ∈ V i) → Φ (form K y₀ x) ∈ T)
    (y : Fin a → A) (hy : ∀ i, y i ∈ Submodule.span K (V i)) : Φ (form K y₀ y) ∈ T := by sorry
