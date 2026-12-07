-- Prove2me | solution 1 for GlobalTheory.HSShort.SysHyp.isFull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T18:57:48.407062+00:00
-- url     : https://prove2.me/submissions/4bf60305-efe3-4156-9555-8035f52cee21

import Mathlib
import Definitions.hex_c7.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InclEquiv
import Definitions.hex_6e.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IntegralBound
import Definitions.hex_24.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexifyStatement
import Definitions.hex_df.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertSamuelLatticeSystemHyp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map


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
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory.ChowHt GlobalTheory.TangentOrigin
open GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
open GlobalTheory.HSCore GlobalTheory.QCoh
open GlobalTheory
open GlobalTheory.HSShort GlobalTheory.HSChoice MvPolynomial
open GlobalTheory GlobalTheory.HSShort GlobalTheory.HSShort.SysHyp
variable {F : Type} [Field F] [NumberField F]
variable (X : Data F)
namespace GlobalTheory.HSShort.SysHyp
theorem _root_.solution (Λ₀ : ℝ) (j : ℕ) : IsFull ((sysOf X Λ₀).M j) := by
  refine ⟨(X.full j).fg.map _, ?_⟩
  change Submodule.span F ((inclEquiv X j).toLinearMap '' (X.M j : Set (X.V j))) = ⊤
  rw [← Submodule.map_span, (X.full j).span, Submodule.map_top, LinearEquiv.range]
end GlobalTheory.HSShort.SysHyp
