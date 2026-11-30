-- Prove2me | Theorems.hex_20.hex_81.Thm_GlobalTheory_TameDifferent_not_pow_dvd_differentIdeal
-- name    : GlobalTheory.TameDifferent.not_pow_dvd_differentIdeal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:50:15.655382+00:00
-- url     : https://prove2.me/theorems/2081068e-701e-5a09-9033-5137f0feb85a
-- title:
--   Tame Different: not pow dvd different Ideal
-- statement:
--   The Tame Different construction uses the not pow dvd different Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowDvdDifferentIdealIffPowSuccDvdMap.lean#L199-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowDvdDifferentIdealIffPowSuccDvdMap.lean#L199-L217

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_91.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowDvdDifferentIdealIffPowSuccDvdMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory GlobalTheory.TameDifferent
open nonZeroDivisors Module
attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  [IsDedekindDomain A] [IsDedekindDomain B] [Module.IsTorsionFree A B] [Module.Finite A B]

theorem GlobalTheory.TameDifferent.not_pow_dvd_differentIdeal [Algebra.IsSeparable (FractionRing A) (FractionRing B)]
    {p : Ideal A} [p.IsMaximal] (P Q : Ideal B) [P.IsMaximal] [P.LiesOver p]
    [Algebra.IsSeparable (A ⧸ p) (B ⧸ P)] (hP0 : P ≠ ⊥)
    (n : ℕ) (hPQ : IsCoprime P Q) (hP : P ^ (n + 1) * Q = Ideal.map (algebraMap A B) p)
    (hn : ((n + 1 : ℕ) : A ⧸ p) ≠ 0) :
    ¬ P ^ (n + 1) ∣ differentIdeal A B := by sorry
