-- Prove2me | solution 1 for P2M_GlobalTheory_FibVan_integral_smul__95a312c2d03f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T23:36:49.609488+00:00
-- url     : https://prove2.me/submissions/a87df23f-f16c-4489-8e99-1f9b3fbac8a9

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_97.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernIntegralPullThirdStatement
import Definitions.hex_13.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlasStatement
import Definitions.hex_03.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstChernFormPropertiesStatement
import Definitions.hex_ca.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasTopFormIntegralFiniteAdditiveHomogeneousStatement
import Definitions.hex_65.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteSymmetricMulDifferenceStatement
import Definitions.hex_04.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleChernIntegralPullSecond
import Theorems.hex_bf.hex_dc.Thm_GlobalTheory_LineForm_wInt_one
import Theorems.hex_91.hex_9b.Thm_GlobalTheory_T_holAtlas_topFormIntegral_finite_additive_homogeneous
import Theorems.hex_51.hex_8c.Thm_GlobalTheory_ZJ_TestNorm_IsRigNorm_integral


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxForm GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.Cartier GlobalTheory.CovTest GlobalTheory.CovTest.SwapLine GlobalTheory.LineForm
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.FibVan
variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {n : ℕ} (A : HolAtlas M n)
namespace GlobalTheory.FibVan
theorem _root_.solution (t : ℝ) {α : A.Fld} (hα : A.IsForm α) : A.integral ((t : ℂ) • α) = t * A.integral α := by
  obtain ⟨-, -, hsm, -⟩ := GlobalTheory.T.holAtlas_topFormIntegral_finite_additive_homogeneous M n A
  rw [← wInt_one, ← wInt_one]
  exact hsm _ t α hα
end GlobalTheory.FibVan
