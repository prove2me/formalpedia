-- Prove2me | solution 1 for GlobalTheory.PeterssonCompare.frameOf_mem_dom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:01:06.263124+00:00
-- url     : https://prove2.me/submissions/7e5a6de5-81b9-44cd-b9f2-8d55b7861085

import Mathlib
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_c3.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthonormalFlagTranslateHolds
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
import Definitions.hex_a0.hex_d3.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_UnitaryHaarVolume
import Definitions.hex_aa.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProbabilityMeasureAutQuotientNormalized
import Theorems.hex_af.hex_10.Thm_GlobalTheory_PeterssonCompare_mat_frameOf
import Theorems.hex_19.hex_65.Thm_GlobalTheory_PeterssonCompare_det_baseFr
import Theorems.hex_1e.hex_52.Thm_GlobalTheory_PeterssonCompare_dmin_frameOf
import Theorems.hex_d6.hex_41.Thm_GlobalTheory_PeterssonCompare_abs_psgn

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
theorem _root_.solution (g : RealGrp X) : frameOf X g ∈ X.dom := by
  intro τ
  refine ⟨?_, fun i => ?_⟩
  · rw [mat_frameOf, Matrix.det_mul]
    exact mul_ne_zero (det_baseFr X τ) (g τ).1.det_ne_zero
  · rw [dmin_frameOf, Complex.ofReal_re, ← sq, ← sq_abs, abs_psgn]
    norm_num
end GlobalTheory.PeterssonCompare
