-- Prove2me | Theorems.hex_38.hex_2d.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_RelSub_term_mem
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.term_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:51:35.808136+00:00
-- url     : https://prove2.me/theorems/382d78dc-c063-5519-8b2d-28399aaa0e39
-- title:
--   Rel Sub: term mem
-- statement:
--   The Rel Sub construction uses the term mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelativeFormsMapMemSpan.lean#L88-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RelativeFormsMapMemSpan.lean#L88-L114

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

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.term_mem (S : Finset (Fin d)) {a : ℕ} (g : Gam n d) (f : Fin a → E n d) (hf : Function.Injective f)
    (hx : ∀ l, 0 ≤ g (Sum.inl l)) (hxf : ∀ i l, f i = Sum.inl l → 0 < g (Sum.inl l))
    (ht : ∀ j, j ∉ S → 0 ≤ g (Sum.inr j)) (htf : ∀ i j, j ∉ S → f i = Sum.inr j → 0 < g (Sum.inr j))
    (hdeg : 1 ≤ tdeg g) : monL K g • wedge (K := K) f ∈ goodSpan K n d S a := by sorry
