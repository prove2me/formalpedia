-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Cusp.intM_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:28:38.599119+00:00
-- url     : https://prove2.me/submissions/170bb1d0-19de-4c3b-b639-96643df764f2

import Definitions.hex_f0.hex_b5.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_ZariskiLocallyAffineLine
import Definitions.hex_89.hex_fb.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_LocalFieldT2Space
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp
open Filter Topology GlobalTheory.WeilM Matrix
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ}
namespace PositivityTheory.ThKEnd.Cusp
theorem _root_.solution : IsOpen (intM k n d : Set (Matrix (Fin n) (Fin d) k)) := by
  refine AddSubgroup.isOpen_of_mem_nhds _ (g := 0) ?_
  have h : {x : k | ValuativeRel.valuation k x < 1} ∈ 𝓝 (0 : k) := (IsValuativeTopology.hasBasis_nhds_zero' k).mem_of_mem one_ne_zero
  have h2 : ∀ᶠ Y : Matrix (Fin n) (Fin d) k in 𝓝 0, ∀ a b, ValuativeRel.valuation k (Y a b) < 1 :=
    eventually_all.2 fun a => eventually_all.2 fun b =>
      (show Continuous fun Y : Matrix (Fin n) (Fin d) k => Y a b by fun_prop).continuousAt.eventually_mem
        (s := {x : k | ValuativeRel.valuation k x < 1}) h
  exact h2.mono fun Y hY a b => (hY a b).le
end PositivityTheory.ThKEnd.Cusp
