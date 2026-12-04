-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh.not_sg_ka
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:30:57.626505+00:00
-- url     : https://prove2.me/submissions/4ba035bf-ae25-411f-b4fa-a419f950e81e

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra
import Definitions.hex_a3.hex_ba.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_SubsingletonRankIndicatorIff
import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop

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
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}
variable {j : ℕ} (τ0 : D.what₂.Tau) {ka wL wF : WeightFamilies.Wt D j} {T nP nW : ℕ}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
theorem _root_.solution (hn : ka.n = nP + T * nW) (hL : wL.n = nW) (hF : wF.n = nP)
    (haP : (wF.aP τ0 (lastP D j) : ℤ) = ka.aP τ0 (lastP D j) - T * wL.aP τ0 (lastP D j))
    (hs : (wL.aP τ0 (lastP D j) : ℤ) * wF.n < (wL.n : ℤ) * wF.aP τ0 (lastP D j)) :
    ¬ SgOf τ0 (wL.aP τ0 (lastP D j)) wL.n j ka := by
  unfold SgOf; push_neg
  rw [hn]; rw [hL, hF] at hs; rw [hL]; push_cast
  have : (ka.aP τ0 (lastP D j) : ℤ) = wF.aP τ0 (lastP D j) + T * wL.aP τ0 (lastP D j) := by linarith
  rw [this]; nlinarith
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Inh
