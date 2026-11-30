-- Prove2me | Theorems.hex_17.hex_bd.Thm_GlobalTheory_ArcPts_FPts_lev_one
-- name    : GlobalTheory.ArcPts.FPts.lev_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:17:59.103432+00:00
-- url     : https://prove2.me/theorems/17bd7146-f918-53ce-bd10-38e39ca8c492
-- title:
--   FPts: lev one
-- statement:
--   The FPts construction uses the lev one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ArchimedeanThetaValues/IsFShiftZeroIff.lean#L238-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ArchimedeanThetaValues/IsFShiftZeroIff.lean#L238-L246

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_7c.hex_17.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_DegeneratingToriPeriodMapEqBaseOfYEqZero
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPts
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)]
variable {S : Scheme.{0}}
variable {A : AnArc (𝓞 E)} {t : SAB H S} {y : Sp ℂ⸨X⸩ ⟶ S}
omit [StarRing (𝓞 E)]

theorem GlobalTheory.ArcPts.FPts.lev_one {V : Type} [AddCommGroup V] {act : 𝓞 E → V → V} {I : ℕ → Type} {F : Type} [Field F]
    {y₁ : Sp F ⟶ S} {φ : ∀ j, I j → V → F} (Θ : FPts act t y₁ φ) (k : ℕ) (hk : 1 ≤ k) (i₀ : I k) (z₀ : V)
    (h : φ k i₀ z₀ ≠ 0) : Θ.Lev k 1 (φ k) := by sorry
