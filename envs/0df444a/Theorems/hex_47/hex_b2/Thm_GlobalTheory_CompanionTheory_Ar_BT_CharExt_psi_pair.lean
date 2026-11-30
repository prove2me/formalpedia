-- Prove2me | Theorems.hex_47.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_BT_CharExt_psi_pair
-- name    : GlobalTheory.CompanionTheory.Ar.BT.CharExt.psi_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:22:27.616085+00:00
-- url     : https://prove2.me/theorems/47b205f4-3718-4d8b-9abb-77426e72783d
-- title:
--   Char Ext: psi pair
-- statement:
--   The Char Ext construction uses the psi pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HopfOrderContainsCharacters.lean#L73-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HopfOrderContainsCharacters.lean#L73-L88

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_7d.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderContainsCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.CharExt
variable {R : Type} [CommRing R] {T : Type} [CommGroup T] [Fintype T]
variable (K : Type) [Field K] [Algebra R K]
variable {K}

theorem GlobalTheory.CompanionTheory.Ar.BT.CharExt.psi_pair [FaithfulSMul R K] {A : Subalgebra R (T → R)} {d : R} (hd0 : d ≠ 0) (hd : ∀ f : T → R, d • f ∈ A)
    (l : Module.Dual R A) (f : T → R) (hf : f ∈ A) :
    ∑ t, psi (K := K) d hd l t * algebraMap R K (f t) = algebraMap R K (l ⟨f, hf⟩) := by sorry
