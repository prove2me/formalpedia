-- Prove2me | Theorems.hex_44.hex_2e.Thm_GlobalTheory_TwoLevels_eq_of_proportional
-- name    : GlobalTheory.TwoLevels.eq_of_proportional
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:10:28.10144+00:00
-- url     : https://prove2.me/theorems/442e93b5-a832-5f9d-ba56-994f5e614c5d
-- title:
--   Two Levels: eq of proportional
-- statement:
--   The Two Levels construction uses the eq of proportional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/LevelBasisEqOfSameThetaPt.lean#L35-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaFamilyOrigin/LevelBasisEqOfSameThetaPt.lean#L35-L90

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily
import Definitions.hex_4d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsIndepSections
import Definitions.hex_26.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNeZeroHalfStandardAltFormConstOfExponentOn
import Definitions.hex_8b.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_LevelBasisEqOfSameThetaPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ZH
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TwoLevels
open ReciprocityTheory.ChartRestriction.G.Out ThetaCoord CommPairing GlobalLift VVRank

theorem GlobalTheory.TwoLevels.eq_of_proportional {R : Type} [CommRing R] [IsDomain R] {g n j N' : ℕ} (hn : Odd n) (hN : N' = n ^ j)
    {ζ : Rˣ} (hζ : IsPrimitiveRoot ζ (N' ^ 2))
    (σ : (Fin (2 * g) → ZMod (N' ^ 2)) →ₗ[ZMod (N' ^ 2)] (Fin (2 * g) → ZMod (N' ^ 2)))
    (hσ : ∀ a b, labelSymp (σ a) (σ b) = labelSymp a b) (hm : ∀ a, N' • σ a = N' • a)
    (v : (Fin (2 * g) → ZMod (N' ^ 2)) → R) (u u' : Rˣ) (hu : ∀ a, u * v (σ a) = u' * v a)
    (hr : ∀ a b, v a = (ζ ^ thetaRelExp N' 1 a b : Rˣ) * v (a + N' • b))
    (hs : ∀ c, ∃ d, v (c + n • d) ≠ 0) (a : Fin (2 * g) → ZMod (N' ^ 2)) : σ a = a := by sorry
