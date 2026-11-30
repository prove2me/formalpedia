-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_AgreementOnBase_proof_f087b8a0d83e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:40:26.757274+00:00
-- url     : https://prove2.me/submissions/ce049fde-f9d8-4ced-b21e-2c2833253ef2

import Mathlib
import Definitions.hex_b0.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPushDown
import Definitions.hex_99.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_JointExample
import Definitions.hex_ad.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PGlueRegularised
import Definitions.hex_21.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_AgreementOnBase
import Theorems.hex_ff.hex_39.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isPullHerm_pullHerm_924295e2684a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MvPolynomial Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ContDiff
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace AgreementOnBase
theorem _root_.solution (hPD : PushDown.Statement) : AgreementOnBase.Statement := by
  intro II hII Ψ _ _ K _ ι _ Ω _ _ E _ _ D Pl H Ba M S B G J r c N hJ hN hsm hlim
  obtain ⟨L, hL⟩ := hlim
  have hPush := (hPD II hII Ψ K ι Ω E D Pl H Ba).1
  have heq : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      fibNum G J c N * arLimFun H S B t = flagFun Pl H Ba S B c N t := by
    filter_upwards [hsm] with t ht
    unfold flagFun fibNum
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hPush G J (fun _ => muReg H S B t) (fun _ => regularizedFlagPullbackLine Pl H S B t) (N m) hJ (fun _ => ht)
      (fun _ => IndefiniteRowSideFullHecke.Inter.isPullHerm_pullHerm _ _) (hN m)]
    unfold arLimFun
    ring
  have hT : Tendsto (flagFun Pl H Ba S B c N) (𝓝[>] 0) (𝓝 (fibNum G J c N * L)) :=
    (hL.const_mul _).congr' heq
  have hA : arLim H S B = L := hL.limUnder_eq
  rw [hA]
  exact ⟨hT, hT.limUnder_eq⟩
end AgreementOnBase
end GroundTheory.Heights₂.Heights.AnalyticLimit
