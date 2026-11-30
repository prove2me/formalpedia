-- Prove2me | solution 1 for GlobalTheory.LB.isFrame_ofSec_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:20:21.95342+00:00
-- url     : https://prove2.me/submissions/76895d50-ccbb-4035-8a38-03591cd32fd3

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
import Definitions.hex_0d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUnitSmulEqOfBijectiveToSpanSingleton
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Theorems.hex_3c.hex_93.Thm_GlobalTheory_LB_isFrame_genSec
import Theorems.hex_30.hex_7f.Thm_GlobalTheory_LB_repr_chartSec
import Theorems.hex_f8.hex_3e.Thm_GlobalTheory_LB_exists_genSec_eq
import Theorems.hex_48.hex_e5.Thm_GlobalTheory_LB_chartEquiv_apply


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory
open GlobalTheory.LB
variable {X : Scheme.{0}}
variable {L M : LB X}
namespace GlobalTheory.LB
theorem _root_.solution (hL : L.IsLB) (σ : LB.Sec L) :
    IsFrame (ofSec σ ⊤) ↔ ∃ (t : LB.Gen L) (ht : t.IsGen), DVR.genSec t ht = σ := by
  refine ⟨fun h => exists_genSec_eq σ fun i => ?_, ?_⟩
  · refine ⟨(isFrame_chartSec hL i).unit h le_rfl le_top, ?_⟩
    rw [IsFrame.val_unit, repr_chartSec, map_ofSec, chartEquiv_apply, coord_ofSec, resG_resG,
      resG_self]
  · rintro ⟨t, ht, rfl⟩
    exact isFrame_genSec hL ht ⊤
end GlobalTheory.LB
