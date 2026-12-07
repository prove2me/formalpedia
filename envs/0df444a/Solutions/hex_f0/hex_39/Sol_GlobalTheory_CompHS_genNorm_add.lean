-- Prove2me | solution 1 for GlobalTheory.CompHS.genNorm_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:14:07.513485+00:00
-- url     : https://prove2.me/submissions/5730d5a2-408a-4c8b-98e6-81f68992a625

import Mathlib
import Definitions.hex_7a.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyCuspFrame
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_3b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ProdSplitConjugateEmbeddings
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_NormBcharMulNfacRmul
import Definitions.hex_7d.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_BoundedSectionAlgebra
import Definitions.hex_ce.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VolMeasureOfAdd
import Theorems.hex_55.hex_86.Thm_GlobalTheory_CompHS_diagChar_add
import Theorems.hex_7f.hex_4d.Thm_GlobalTheory_CompHS_homFac_add
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField MeasureTheory Set
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CxPts GlobalTheory.TopForm GlobalTheory.ChartGlue
open scoped ENNReal
open GlobalTheory
open GlobalTheory.CompHS
open ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory.AllWt (exOf wtOf lieFacZ modelWt homN)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {r : ℕ} {σ : c.F →+* ℂ} (U : Unf Xo c σ r) (x : ℝ)
namespace GlobalTheory.CompHS
theorem _root_.solution (a b : AllWt.Weight Dw) (k : U.Comp) (w : (U.X k).dom) (t : Ix Dw → (CAt σ)ˣ) :
    genNorm U x (a + b) k w t = genNorm U x a k w t * genNorm U x b k w t := by
  rw [genNorm, homFac_add, exOf_add_zero, diagChar_add, norm_mul, mul_mul_mul_comm]
  rfl
end GlobalTheory.CompHS
