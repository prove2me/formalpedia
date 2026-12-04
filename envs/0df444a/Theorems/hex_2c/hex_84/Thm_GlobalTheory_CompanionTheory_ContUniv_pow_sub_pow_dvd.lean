-- Prove2me | Theorems.hex_2c.hex_84.Thm_GlobalTheory_CompanionTheory_ContUniv_pow_sub_pow_dvd
-- name    : GlobalTheory.CompanionTheory.ContUniv.pow_sub_pow_dvd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:10:21.300693+00:00
-- url     : https://prove2.me/theorems/2c84d210-42bc-542c-8470-a773178e8f6b
-- title:
--   Cont Univ: pow sub pow dvd
-- statement:
--   The Cont Univ construction uses the pow sub pow dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentsUniqueForEpsilonRoot.lean#L38-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IdempotentsUniqueForEpsilonRoot.lean#L38-L54

import Mathlib
import Definitions.hex_48.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsLimHom
import Definitions.hex_35.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EpsilonCyclotomicElementPropertiesStatement
import Definitions.hex_27.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdempotentsUniqueForEpsilonRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris GlobalTheory.PDA CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ContUniv

theorem GlobalTheory.CompanionTheory.ContUniv.pow_sub_pow_dvd {O : Type} [CommRing O] [IsDomain O] {ζ : O} {n a b : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    ζ ^ a - ζ ^ b ∣ (n : O) := by sorry
