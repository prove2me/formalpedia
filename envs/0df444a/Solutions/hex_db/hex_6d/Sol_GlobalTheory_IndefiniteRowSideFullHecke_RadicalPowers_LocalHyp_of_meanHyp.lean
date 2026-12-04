-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers.LocalHyp.of_meanHyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T16:07:30.702301+00:00
-- url     : https://prove2.me/submissions/5be9e0f6-d7f7-43d1-956f-d03b13b2093b

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_5d.hex_2f.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TopRankPowers
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_8f.hex_51.Thm_GlobalTheory_HilbertSamuel_Data_MulStable_mulBound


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
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
variable {F : Type} [Field F] [NumberField F] (X : Data F)
variable {X}
namespace GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
namespace LocalHyp
theorem _root_.solution {β κ : (F →+* ℂ) → ℝ} (h : X.MeanHyp β κ) : LocalHyp X β κ :=
  ⟨h.totallyComplex, h.beta_pos, h.kappa_pos, h.pos, h.mulStable, h.mulBound, h.integralBound⟩
end LocalHyp
end GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
