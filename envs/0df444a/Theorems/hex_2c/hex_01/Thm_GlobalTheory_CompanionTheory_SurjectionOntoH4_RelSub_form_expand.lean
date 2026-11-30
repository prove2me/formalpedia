-- Prove2me | Theorems.hex_2c.hex_01.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSub_form_expand
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.form_expand
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:51:35.597137+00:00
-- url     : https://prove2.me/theorems/2c01a5d7-7b2b-5cca-8699-1fd5f3619e74
-- title:
--   Rel Sub: form expand
-- statement:
--   The Rel Sub construction uses the form expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelativeFormsMapMemSpan.lean#L137-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelativeFormsMapMemSpan.lean#L137-L160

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

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.form_expand {a : ℕ} (c₀ : Gam n d) (c : Fin a → Gam n d) :
    form K (monL K c₀) (fun k => monL K (c k)) =
      ∑ f : Fin a → E n d, (∏ k, c k (f k) : ℤ) • (monL K (c₀ + ∑ i, c i) • wedge (K := K) f) := by sorry
