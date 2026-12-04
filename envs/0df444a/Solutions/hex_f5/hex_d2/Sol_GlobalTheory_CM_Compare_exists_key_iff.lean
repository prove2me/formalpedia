-- Prove2me | solution 1 for GlobalTheory.CM.Compare.exists_key_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:23:50.265632+00:00
-- url     : https://prove2.me/submissions/4d7017ef-327d-4b7d-be31-ab2c5961c292

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_f9.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_LinePeriodExponential
import Definitions.hex_7d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveLieCharacterOfAdjoinGenerator
import Definitions.hex_36.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPosKeyArchAt
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_4a.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKroneckerCharIff
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key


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
open scoped CategoryTheory.Obj ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.Compare
open GlobalTheory.IndefiniteRowSideFullHecke
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CM.Compare
theorem _root_.solution (P : Out.PolAV (Sp (𝓞 K))) (x : KeyIn K) :
    (∃ (F : GenFib P) (hg : _) (rig : _) (hr : _) (th : _) (hth : _), F.key hg rig hr th hth = x) ↔
      ∃ φ : x.P.A.left ⟶ P.A.left, IsPolFibre (algebraMap (𝓞 K) K) P x.P φ := by
  constructor
  · rintro ⟨F, hg, rig, hr, th, hth, rfl⟩
    exact ⟨F.φ, F.fib⟩
  · rintro ⟨φ, h⟩
    exact ⟨⟨x.P, φ, h, x.v, x.basis⟩, x.g_pos, x.rig, x.rig_gen, x.th, x.th_ne, rfl⟩
end GlobalTheory.CM.Compare
