-- Prove2me | Theorems.hex_22.hex_0d.Thm_KStar_Ram_multiplicity_differentIdeal_eq_of_quotient
-- name    : KStar.Ram.multiplicity_differentIdeal_eq_of_quotient
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:48:01.731586+00:00
-- url     : https://prove2.me/theorems/220dba58-a18c-5468-83e4-d5e03fe078c6
-- title:
--   Ram: multiplicity different Ideal eq of quotient
-- statement:
--   The Ram construction uses the multiplicity different Ideal eq of quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/LocDiffY.lean#L230-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CyclotomicBounds/ClassNumberBounds/InertiaRamification/LocDiffY.lean#L230-L322

import Mathlib
import Definitions.hex_c1.hex_91.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_InertiaRamification_LocDiffY
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Ram

theorem KStar.Ram.multiplicity_differentIdeal_eq_of_quotient {A B A' B' : Type*}
    [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Module.IsTorsionFree A B] [Module.Finite A B] [CharZero A]
    [CommRing A'] [IsDomain A'] [IsPrincipalIdealRing A'] [CommRing B'] [IsDedekindDomain B']
    [Algebra A' B'] [Module.IsTorsionFree A' B'] [Module.Finite A' B'] [CharZero A']
    (f : A →+* A') (g : B →+* B') (hfg : g.comp (algebraMap A B) = (algebraMap A' B').comp f)
    {p : A} (hp : Prime p) (hp' : Prime (f p)) (P : Ideal B) (P' : Ideal B') [P.IsPrime]
    [P'.IsPrime] [P.LiesOver (Ideal.span {p})] [P'.LiesOver (Ideal.span {f p})]
    (hf : ∀ (n : ℕ) (y : A'), ∃ x : A, f p ^ n ∣ y - f x)
    (hf' : ∀ (n : ℕ) (x : A), f p ^ n ∣ f x → p ^ n ∣ x)
    (hg : ∀ (n : ℕ) (y : B'), ∃ x : B, y - g x ∈ P' ^ n)
    (hg' : ∀ n : ℕ, (P' ^ n).comap g = P ^ n) :
    P.ramificationIdx A = P'.ramificationIdx A' ∧ P.inertiaDeg A = P'.inertiaDeg A' ∧
      multiplicity P (differentIdeal A B) = multiplicity P' (differentIdeal A' B') := by sorry
