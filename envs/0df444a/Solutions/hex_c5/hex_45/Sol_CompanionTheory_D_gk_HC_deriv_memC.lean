-- Prove2me | solution 1 for CompanionTheory.D.gk.HC.deriv_memC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:44:10.843174+00:00
-- url     : https://prove2.me/submissions/5bfaa6cd-774b-4490-b3b1-628738bbb97f

import Definitions.hex_1e.hex_7a.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_PCDesc
import Definitions.hex_d0.hex_c5.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_AdmissibleVectors

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open ReciprocityTheory.ChartRestriction.DS
open Formalism.BasicNotions.TH (GrpData URep GKMod Mat upq IsKC Eab wtSub hwSub posC)
namespace CompanionTheory.D.gk.HC
theorem _root_.solution {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] {S : Submodule ℂ H} (hS : IsClosed (S : Set H))
    {f : ℝ → H} {y : H} (hf : HasDerivAt f y 0) (hm : ∀ t, f t ∈ S) : y ∈ S :=
  hS.mem_of_tendsto (hasDerivAt_iff_tendsto_slope_zero.1 hf) (Eventually.of_forall fun t =>
    S.smul_of_tower_mem _ (S.sub_mem (hm _) (hm _)))
end CompanionTheory.D.gk.HC
