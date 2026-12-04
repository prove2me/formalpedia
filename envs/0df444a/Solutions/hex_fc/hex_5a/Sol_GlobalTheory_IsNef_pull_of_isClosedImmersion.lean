-- Prove2me | solution 1 for GlobalTheory.IsNef.pull_of_isClosedImmersion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:34:46.412484+00:00
-- url     : https://prove2.me/submissions/4dc731c6-eec6-4ffb-9466-7f5d820a471c

import Mathlib
import Definitions.hex_70.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_LocusEqTopOfDualPow
import Definitions.hex_1c.hex_85.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_InterNumConsEqCokernel
import Definitions.hex_7b.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsIsoGrCechMapPolyToGamma
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsLinearMapMultilinearMapBaseChange
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_fb.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyReducedOfPerfectField
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Theorems.hex_5a.hex_66.Thm_GlobalTheory_isNef_iff_isClosedImmersion
import Theorems.hex_98.hex_35.Thm_GlobalTheory_interNumOn_comp
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory
variable {k : Type} [Field k] {X Y : Scheme.{0}} [Algebra k Γ(X, ⊤)] {H L M N A B : LB X}
namespace GlobalTheory
namespace IsNef
theorem _root_.solution [Algebra k Γ(Y, ⊤)] (h : IsNef k L) (g : Y ⟶ X)
    [IsClosedImmersion g]
    (hg : ∀ r : k, g.appTop (algebraMap k Γ(X, ⊤) r) = algebraMap k Γ(Y, ⊤) r) :
    IsNef k (L.pull g) := by
  refine isNef_iff_isClosedImmersion.2 ⟨LB.isLB_pull h.isLB g, fun C i _ _ hd hp => ?_⟩
  have := (isNef_iff_isClosedImmersion.1 h).2 C (i ≫ g) inferInstance inferInstance hd
    (by rwa [Category.assoc, comp_strHom hg])
  rw [interNumOn_comp hg i (isLB_vecOne h.isLB)] at this
  refine this.trans_eq (congrArg _ (funext fun j => ?_))
  fin_cases j
  rfl
end IsNef
end GlobalTheory
