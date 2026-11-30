-- Prove2me | Theorems.hex_1a.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeExt_FreeOn_mul
-- name    : GlobalTheory.CompanionTheory.Ar.Num.LocFreeExt.FreeOn.mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:47:16.410885+00:00
-- url     : https://prove2.me/theorems/1a4407ff-7c18-58f4-9de5-660eaa776168
-- title:
--   Free On: mul
-- statement:
--   The Free On construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SumMemLoc.lean#L66-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SumMemLoc.lean#L66-L91

import Mathlib
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_76.hex_55.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SumMemLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LocFreeExt
variable {o Ω : Type*} [CommRing o] [Field Ω] [Algebra o Ω]
variable {E : Type*} [AddCommGroup E] [Module Ω E]

theorem GlobalTheory.CompanionTheory.Ar.Num.LocFreeExt.FreeOn.mul {R : Subalgebra o Ω} {f g : Ω} (hf : f ∈ R) (hg : g ∈ R) {L : AddSubgroup E}
    (hL : ∀ a ∈ R, ∀ e ∈ L, a • e ∈ L) {r : ℕ} {b : Fin r → E}
    (h : FreeOn R f L b) : FreeOn R (f * g) L b := by sorry
