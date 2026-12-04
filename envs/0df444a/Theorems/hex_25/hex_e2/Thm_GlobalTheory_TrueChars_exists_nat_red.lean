-- Prove2me | Theorems.hex_25.hex_e2.Thm_GlobalTheory_TrueChars_exists_nat_red
-- name    : GlobalTheory.TrueChars.exists_nat_red
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:22:01.921825+00:00
-- url     : https://prove2.me/theorems/25e2741c-c3cd-50b6-98d2-4612d8bfda37
-- title:
--   True Chars: exists nat red
-- statement:
--   The True Chars construction uses the exists nat red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalAdditiveCharApply.lean#L140-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalAdditiveCharApply.lean#L140-L187

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_a9.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatCongrOfAbsNormPrime
import Definitions.hex_43.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharactersPrescribedValues
import Definitions.hex_f4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalAdditiveCharApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Col
open Formalism.L2.Host (HChar atFin IsUnitAt)
noncomputable section
open GlobalTheory GlobalTheory.TrueChars

theorem GlobalTheory.TrueChars.exists_nat_red {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] (j : K →+* E) {p : ℕ}
    (hp : p.Prime) {b : 𝓞 K} (hb : Ideal.absNorm (Ideal.span {b}) = p) (x : K) :
    ∃ n d : ℕ, (∀ w : HeightOneSpectrum (𝓞 E), RingOfIntegers.mapRingHom j b ∈ w.asIdeal →
        (d : 𝓞 E ⧸ w.asIdeal) ≠ 0) ∧
      ((∀ w : HeightOneSpectrum (𝓞 E), RingOfIntegers.mapRingHom j b ∈ w.asIdeal → IntAt w (j x) →
        (d : 𝓞 E ⧸ w.asIdeal) * redP w (j x) = n) ∨
      (∀ w : HeightOneSpectrum (𝓞 E), RingOfIntegers.mapRingHom j b ∈ w.asIdeal → IntAt w (j x) →
        (n : 𝓞 E ⧸ w.asIdeal) * redP w (j x) = d)) := by sorry
