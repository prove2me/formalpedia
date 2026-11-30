-- Prove2me | Theorems.hex_02.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_BlockRatio_aeval_ne_zero_of_unit
-- name    : GlobalTheory.CompanionTheory.Ar.BlockRatio.aeval_ne_zero_of_unit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:06:26.904879+00:00
-- url     : https://prove2.me/theorems/026de261-a39a-5d29-abca-831f314d1f5c
-- title:
--   Block Ratio: aeval ne zero of unit
-- statement:
--   The Block Ratio construction uses the aeval ne zero of unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SmallPointsCoordRatioBound.lean#L94-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SmallPointsCoordRatioBound.lean#L94-L113

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Definitions.hex_00.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmallPointsCoordRatioBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BlockRatio
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
variable {σ : Type} [Fintype σ]
variable {Ω : Type} [Field Ω]

theorem GlobalTheory.CompanionTheory.Ar.BlockRatio.aeval_ne_zero_of_unit {L S : Type} [Field L] [CharZero L] [CommRing S] (g : S →+* Ω)
    (hg : Function.Injective g) (φ : S →+* L) {x : σ → Ω} {w : σ → L} {i : σ} (hx : x i ≠ 0) (hw : w i ≠ 0)
    (t : σ → S) (ht : ∀ j, g (t j) = x j / x i) (ht' : ∀ j, φ (t j) * w i = w j)
    {F : MvPolynomial σ ℤ} {n N : ℕ} (hN : N ≠ 0) (hF : F.IsHomogeneous n) {e : S} (he : IsUnit e)
    (hFe : MvPolynomial.aeval x F = (N : Ω) * x i ^ n * g e) : MvPolynomial.aeval w F ≠ 0 := by sorry
