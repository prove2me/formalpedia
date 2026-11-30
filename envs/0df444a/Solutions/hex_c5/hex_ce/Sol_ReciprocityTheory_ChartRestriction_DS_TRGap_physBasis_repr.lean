-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.physBasis_repr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:51:12.837037+00:00
-- url     : https://prove2.me/submissions/f136ffe6-d53f-4130-a83a-a32245b1083a

import Definitions.hex_de.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AlgebraMapInvFf
import Definitions.hex_17.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_MemHighestWeightSubIff
import Definitions.hex_44.hex_7f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_InvoluteFfMapsTo
import Theorems.hex_ff.hex_ee.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_physBasis_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution (y : physFock ε) (S : LfIdx ε) :
    (physBasis ε).repr y S = (fockBasis n).repr y S.1 := by
  have : Finsupp.lapply S ∘ₗ (physBasis ε).repr.toLinearMap =
      Finsupp.lapply S.1 ∘ₗ (fockBasis n).repr.toLinearMap ∘ₗ (physFock ε).subtype := by
    refine (physBasis ε).ext fun T => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.repr_self, Finsupp.lapply_apply,
      Submodule.subtype_apply, physBasis_coe, Finsupp.single_apply, Subtype.ext_iff]
  exact LinearMap.congr_fun this y
end ReciprocityTheory.ChartRestriction.DS.TRGap
