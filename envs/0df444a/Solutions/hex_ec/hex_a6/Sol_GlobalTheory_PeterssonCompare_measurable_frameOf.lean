-- Prove2me | solution 1 for GlobalTheory.PeterssonCompare.measurable_frameOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:22:59.904412+00:00
-- url     : https://prove2.me/submissions/06f84499-a630-4f05-89b1-1c338190ac25

import Mathlib
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_c3.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthonormalFlagTranslateHolds
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
import Definitions.hex_a0.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_UnitaryHaarVolume
import Definitions.hex_aa.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProbabilityMeasureAutQuotientNormalized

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
open GlobalTheory GlobalTheory.PeterssonCompare
open MeasureTheory NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume
open scoped ENNReal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
variable (X : Data E r)
namespace GlobalTheory.PeterssonCompare
theorem _root_.solution : Measurable (frameOf X) := by
  refine measurable_pi_lambda _ fun τ => ?_
  have h : Continuous fun u : Upq r X.p0 =>
      mat (baseFr X) τ * ((u : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) :=
    continuous_const.matrix_mul (Units.continuous_val.comp continuous_subtype_val)
  exact measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun b =>
    (h.matrix_elem a b).measurable.comp (measurable_pi_apply τ)
end GlobalTheory.PeterssonCompare
