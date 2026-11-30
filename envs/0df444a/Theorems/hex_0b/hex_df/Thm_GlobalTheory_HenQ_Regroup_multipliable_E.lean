-- Prove2me | Theorems.hex_0b.hex_df.Thm_GlobalTheory_HenQ_Regroup_multipliable_E
-- name    : GlobalTheory.HenQ.Regroup.multipliable_E
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:05:13.764002+00:00
-- url     : https://prove2.me/theorems/0bdf2d28-b5d0-5a7a-bca3-095f7b333b0d
-- title:
--   Regroup: multipliable E
-- statement:
--   The Regroup construction uses the multipliable E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvOneSubBound.lean#L239-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvOneSubBound.lean#L239-L298

import Mathlib
import Definitions.hex_e2.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaPair
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CountableIdealSummableAbsNormRpow
import Definitions.hex_e4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvOneSubBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.HenQ
noncomputable section
open GlobalTheory GlobalTheory.HenQ GlobalTheory.HenQ.Regroup
open IsDedekindDomain NumberField

theorem GlobalTheory.HenQ.Regroup.multipliable_E (E : Type) [Field E] [NumberField E]
    (SE : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E)))
    (BE : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E) → Multiset ℂ)
    (c₀ : ℝ) (r : ℕ)
    (hBE : ∀ w ∉ SE,
      (BE w).card ≤ r ∧
        ∀ b ∈ BE w,
          ‖b‖ ≤ (↑((Ideal.absNorm : Ideal (NumberField.RingOfIntegers E) → ℕ) w.asIdeal) : ℝ) ^ c₀)
    (s : ℂ) (hs : c₀ + (1 : ℝ) < s.re) :
    Multipliable fun (w : { w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E) //
        w ∉ SE }) ↦
      (Multiset.map
          (fun (b : ℂ) ↦
            ((1 : ℂ) -
                b *
                  (↑((Ideal.absNorm : Ideal (NumberField.RingOfIntegers E) → ℕ)
                          (↑w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E)).asIdeal) :
                      ℂ) ^
                    (-s))⁻¹)
          (BE (↑w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E)))).prod := by sorry
