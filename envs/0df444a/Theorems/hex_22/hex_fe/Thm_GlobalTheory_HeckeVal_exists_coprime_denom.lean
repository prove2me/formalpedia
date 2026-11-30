-- Prove2me | Theorems.hex_22.hex_fe.Thm_GlobalTheory_HeckeVal_exists_coprime_denom
-- name    : GlobalTheory.HeckeVal.exists_coprime_denom
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:59:48.065145+00:00
-- url     : https://prove2.me/theorems/22fedf70-92f1-51b9-9b88-ad0e11590ffb
-- title:
--   Hecke Val: exists coprime denom
-- statement:
--   The Hecke Val construction uses the exists coprime denom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitaryHeckeCharacterValues.lean#L110-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitaryHeckeCharacterValues.lean#L110-L130

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryHeckeCharacterValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.HeckeVal
variable {E A : Type} [Field E] [NumberField E] [CommRing A] (ι : E →+* A) (S : Subring A)

theorem GlobalTheory.HeckeVal.exists_coprime_denom (p : ℕ) (hp : p.Prime)
    (hden : ∀ x : A, ∃ n : ℕ, 0 < n ∧ (n : A) * x ∈ S) (w : Aˣ)
    (hw : ∀ k : ℕ, ∃ m : ℕ, 0 < m ∧ Nat.Coprime m p ∧ ∃ s ∈ S,
      (m : A) * ((w : A) - 1) = (p : A) ^ k * s) :
    (∃ M : ℕ, M.Coprime p ∧ (M : A) * w ∈ S) ∧
      ∃ M : ℕ, M.Coprime p ∧ (M : A) * ((w⁻¹ : Aˣ) : A) ∈ S := by sorry
