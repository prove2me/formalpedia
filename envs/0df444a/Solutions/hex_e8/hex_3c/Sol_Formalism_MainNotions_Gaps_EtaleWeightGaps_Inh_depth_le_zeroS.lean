-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh.depth_le_zeroS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:00:43.444779+00:00
-- url     : https://prove2.me/submissions/d97f0610-3294-46bc-bbc3-43fed8b79959

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
import Theorems.hex_77.hex_c4.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_vAt_inc_oneS
import Theorems.hex_45.hex_0b.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Inh_wwc_oneS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
variable {D : D7} {K : Type} [Field K] [NumberField K] (e : 𝓞 K ≃+* D.what₂.O) {Sg : ∀ j, WeightFamilies.Wt D j → Prop}
  (hadd : ∀ j w w', Sg j w → Sg j w' → Sg j (wadd w w')) (P : ModuliIntegralCharts.Prov D) {j : ℕ} (dat : P.Dat)
  (h1 : j < D.R.m → P.rk dat = D.R.r) (h2 : j < D.R.m → P.jj dat = (D.R.sigW j).1)
  (hPt : ∀ p, Nonempty ((P.loc dat p).Pt (P.loc dat p).YY))
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
theorem _root_.solution {w : WeightFamilies.Wt D j} (h : Sg j w) (la : HeightOneSpectrum (𝓞 K))
    (y : (pjS e Sg hadd P j dat h1 h2 hPt).Pt la) :
    (pjS e Sg hadd P j dat h1 h2 hPt).depth (sWS K w) w la y ≤ 0 := by
  have hm : oneS e h ∈ (pjS e Sg hadd P j dat h1 h2 hPt).WWc (sWS K w) w := by
    rw [wwc_oneS e hadd P dat h1 h2 hPt h]; exact Submodule.subset_span ⟨0, rfl⟩
  calc (pjS e Sg hadd P j dat h1 h2 hPt).depth (sWS K w) w la y
      ≤ (pjS e Sg hadd P j dat h1 h2 hPt).vAt la y ((pjS e Sg hadd P j dat h1 h2 hPt).inc w (oneS e h)) :=
        iInf₂_le (oneS e h) hm
    _ = 0 := vAt_inc_oneS e hadd P dat h1 h2 hPt h la y
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
