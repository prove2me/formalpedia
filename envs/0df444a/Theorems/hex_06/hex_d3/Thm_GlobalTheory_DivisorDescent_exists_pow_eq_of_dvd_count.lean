-- Prove2me | Theorems.hex_06.hex_d3.Thm_GlobalTheory_DivisorDescent_exists_pow_eq_of_dvd_count
-- name    : GlobalTheory.DivisorDescent.exists_pow_eq_of_dvd_count
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:39:46.231014+00:00
-- url     : https://prove2.me/theorems/06d32bf6-6a9b-504e-b379-e2f68c465c81
-- title:
--   Divisor Descent: exists pow eq of dvd count
-- statement:
--   The Divisor Descent construction uses the exists pow eq of dvd count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DivisorDescentModUnramifiedGaloisSubmodule.lean#L13-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DivisorDescentModUnramifiedGaloisSubmodule.lean#L13-L31

import Mathlib
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_3d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_WithZeroEqOfLeExpIff
import Definitions.hex_c3.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DivisorDescentModUnramifiedGaloisSubmodule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.DivisorDescent
open IsDedekindDomain
open scoped nonZeroDivisors Pointwise

theorem GlobalTheory.DivisorDescent.exists_pow_eq_of_dvd_count {R L : Type} [CommRing R] [IsDedekindDomain R]
    [Field L] [Algebra R L] [IsFractionRing R L] (N : ℕ) (I : FractionalIdeal R⁰ L) (hI : I ≠ 0)
    (h : ∀ v : HeightOneSpectrum R, (N : ℤ) ∣ FractionalIdeal.count L v I) :
    ∃ J : FractionalIdeal R⁰ L, J ^ N = I := by sorry
