-- Prove2me | Theorems.hex_0e.hex_94.Thm_GlobalTheory_Vanishing_vanishesTo_pullChart_iff_of_flat
-- name    : GlobalTheory.Vanishing.vanishesTo_pullChart_iff_of_flat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:28:46.706065+00:00
-- url     : https://prove2.me/theorems/0e945f03-0735-5a52-97d1-14d59242f954
-- title:
--   Vanishing: vanishes To pull Chart iff of flat
-- statement:
--   The Vanishing construction uses the vanishes To pull Chart iff of flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishesToPullChartIffOfFlat.lean#L108-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishesToPullChartIffOfFlat.lean#L108-L117

import Mathlib
import Definitions.hex_ab.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiRegularAlongOfEtale
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Definitions.hex_48.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishesToPullChartIffOfFlat
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_da.hex_53.Thm_GlobalTheory_Vanishing_VanishesTo_pullChart
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_f5.hex_4a.Thm_ReciprocityTheory_AnForm_R_ds_stalkId_eq_map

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
open GlobalTheory GlobalTheory.Vanishing
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX isPushout_sections)
open ReciprocityTheory.AnForm.R (ds_stalkId_eq_map)
open ReciprocityTheory.AnForm.R.FinalTheorems (stalkId)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.TangentOrigin
open GlobalTheory.Adelic (cutIdeal)
open H0
variable {k k' : Type} [CommRing k] [CommRing k'] {Y Y' T : Scheme.{0}} {φ : Y' ⟶ Y}
variable {p : Y ⟶ Sp k} {p' : Y' ⟶ Sp k'} {σ : k →+* k'} {B : LB Y} {B' : LB Y'} {O : Y.Opens}
  {I : Y.IdealSheafData} {I' : Y'.IdealSheafData} {n : ℕ}
  (hI : ∀ z, stalkId I' z = (stalkId I (φ z)).map (φ.stalkMap z).hom)
include hI

theorem GlobalTheory.Vanishing.vanishesTo_pullChart_iff_of_flat [Flat φ] [Surjective φ] (hB' : B'.IsLB)
    (a : ChartPull B' B φ) (w : φ ≫ p = p' ≫ spMap σ) (f : H0 p B O) :
    VanishesTo I' n (pullChart a w le_rfl f) ↔ VanishesTo I n f := by sorry
