-- Prove2me | Theorems.hex_14.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_Conj_pow_interchange
-- name    : GlobalTheory.CompanionTheory.Ar.Conj.pow_interchange
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:50:26.352202+00:00
-- url     : https://prove2.me/theorems/1415f793-0ea5-52de-81ef-be7ecb786748
-- title:
--   Conj: pow interchange
-- statement:
--   The Conj construction uses the pow interchange property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PowOnePowTwoCommutation.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PowOnePowTwoCommutation.lean#L9-L10

import Mathlib
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GermComp1ZeroPointLeft
import Definitions.hex_36.hex_bb.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FirstPowerZeroAt
import Definitions.hex_de.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowOnePowTwoCommutation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj

theorem GlobalTheory.CompanionTheory.Ar.Conj.pow_interchange : ∀ (R : Type) [CommRing R] (d : ℕ) (O : Type) [CommRing O] [StarRing O] (B : FB R d O) (m n : ℕ), pow2 B n ^ m * ev (n := 2) ![pt R d 0, comp1 (B.A.act (n : O)) (pt R d 1)] (pow1 B m) = pow1 B m ^ n * ev (n := 2) ![comp1 (B.A.act (m : O)) (pt R d 0), pt R d 1] (pow2 B n) := by sorry
