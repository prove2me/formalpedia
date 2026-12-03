-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Ht.height_eq_intersection_number
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:40:25.638155+00:00
-- url     : https://prove2.me/submissions/51dbdde3-dffa-4d57-8e09-3d47b356d9ec

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_14.hex_81.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_IntersectionNumberEqLineHeight
import Definitions.hex_7e.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightOfZeroDimVariety
import Theorems.hex_d5.hex_ed.Thm_CoverDenseAlt_intersection_number_eq_line_height


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht
namespace GlobalTheory.CompanionTheory.Ar.Ht
theorem _root_.solution :
    ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (II : IntersectionSystem), IsIntersectionSystem II → ∀ W : Ideal (MRing ι), IsArithVar W 1 → ∃ (L : Type) (_ : Field L) (_ : NumberField L) (w : (Σ k, ι k) → L), W = mCoordIdeal w ∧ w ∈ ptsOver L W ∧ ∀ A : HermLine ι, IsSmoothHerm A → II K ι W 1 ![A] / (degC W : ℝ) = lineHt A L w := by
  exact @CoverDenseAlt.intersection_number_eq_line_height
end GlobalTheory.CompanionTheory.Ar.Ht
