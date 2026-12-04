-- Prove2me | Theorems.hex_19.hex_5f.Thm_GlobalTheory_LamTie_sum_th_empty_ne_zero
-- name    : GlobalTheory.LamTie.sum_th_empty_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:20:34.812693+00:00
-- url     : https://prove2.me/theorems/195f0edc-0183-5462-80de-abd121c81a93
-- title:
--   Lam Tie: sum th empty ne zero
-- statement:
--   The Lam Tie construction uses the sum th empty ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumThEmptyNeZero.lean#L10-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SumThEmptyNeZero.lean#L10-L23

import Mathlib
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
import Definitions.hex_60.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToricCharacterIsCMHostValueDatumStatement
import Definitions.hex_8e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHeckeLEqToricSumNeZeroStatement
import Definitions.hex_b5.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumThEmptyNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions Formalism.FrobeniusOrbits Formalism.L2.Host GlobalTheory.CMVal GlobalTheory.ToricDenom GlobalTheory.LamTie
open GlobalTheory GlobalTheory.LamTie

theorem GlobalTheory.LamTie.sum_th_empty_ne_zero : ∀ (D : D7) (N : NData D.R D.host D.what₂) (X : NTw D.R D.host D.what₂ D.LL0 N) (Z : LamDat D), Z.Ok → IsLamTie0 X Z → ∀ i, X.NonzeroIndexPlace i → ∀ lam : X.abelian₂ i, (∑ δ, X.th i ∅ lam δ) ≠ 0 ∧ ∃ s : ℤ, BlochKatoReduction.Gen.SOk X i lam s := by sorry
