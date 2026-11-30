-- Prove2me | solution 1 for GlobalTheory.LieHt.SemiFib.full_lieLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:44:06.269819+00:00
-- url     : https://prove2.me/submissions/7639e7ab-2ee7-4755-9a4c-87d8260d9dde

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_75.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalBasisDescription
import Definitions.hex_0f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeFgAndSpanEqTopRingOfIntegers
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_77.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibLieLatticeFull
import Theorems.hex_b9.hex_46.Thm_GlobalTheory_LieHt_SemiFib_exists_cover_lieLat
import Theorems.hex_17.hex_86.Thm_GlobalTheory_CM_LieGlue_exists_cover_lieLat
import Theorems.hex_70.hex_42.Thm_GlobalTheory_CM_LieLattice_fg_and_span_eq_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.LieGlue
noncomputable section
open GlobalTheory GlobalTheory.LieHt GlobalTheory.LieHt.SemiFib
namespace GlobalTheory.LieHt.SemiFib
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (F : SemiFib K), Full F.lieLat := by
  intro K _ _ F
  obtain ⟨n, r, M, hr, hM, hL⟩ := F.exists_cover_lieLat
  exact GlobalTheory.CM.LieLattice.fg_and_span_eq_top F.lieLat r M hr (fun i => (hM i).2) hL
end GlobalTheory.LieHt.SemiFib
