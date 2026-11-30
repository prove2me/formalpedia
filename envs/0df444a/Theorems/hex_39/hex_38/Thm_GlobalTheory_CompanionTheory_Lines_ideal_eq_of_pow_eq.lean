-- Prove2me | Theorems.hex_39.hex_38.Thm_GlobalTheory_CompanionTheory_Lines_ideal_eq_of_pow_eq
-- name    : GlobalTheory.CompanionTheory.Lines.ideal_eq_of_pow_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:04:13.729798+00:00
-- url     : https://prove2.me/theorems/393885b7-15b1-5ffb-acb9-2fc8ab4b525e
-- title:
--   Lines: ideal eq of pow eq
-- statement:
--   The Lines construction uses the ideal eq of pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/IdealNormPrincipalInExtension.lean#L9-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/IdealNormPrincipalInExtension.lean#L9-L22

import Mathlib
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_11.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsDenominatorPrimesPrescribed
import Definitions.hex_b4.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IdealNormPrincipalInExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GroundTheory.Heights₂.Heights
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Lines

theorem GlobalTheory.CompanionTheory.Lines.ideal_eq_of_pow_eq {R : Type} [CommRing R] [IsDedekindDomain R] {a b : Ideal R} {h : ℕ}
    (hh : h ≠ 0) (ha : a ≠ ⊥) (hb : b ≠ ⊥) (hab : a ^ h = b ^ h) : a = b := by sorry
