-- Prove2me | solution 1 for GlobalTheory.UpperGrowth.norm_le_qf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:49:05.248481+00:00
-- url     : https://prove2.me/submissions/f63b0bd6-92ea-4dac-bc56-cd388123d890

import Mathlib
import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLatBasisZero
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanPeriodLatticeComplexSemiAbelianEqTopStatement
import Definitions.hex_59.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PerValNeZero
import Definitions.hex_3c.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolynomialGrowthUpperHalfLog

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh
open scoped Matrix CategoryTheory.Obj Topology
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UpperGrowth
open Complex
open scoped ComplexConjugate
namespace GlobalTheory.UpperGrowth
theorem _root_.solution {w : ℂ} (hw : 0 < w.im) : ‖w‖ ≤ qf w := by
  unfold qf
  rw [le_div_iff₀ hw]
  have h1 := mul_le_mul_of_nonneg_left (Complex.im_le_norm w) (norm_nonneg w)
  nlinarith [norm_nonneg w, sq_nonneg (‖w‖ - 1)]
end GlobalTheory.UpperGrowth
