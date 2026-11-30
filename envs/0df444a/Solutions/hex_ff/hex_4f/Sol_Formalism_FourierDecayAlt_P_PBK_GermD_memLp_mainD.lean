-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBK.GermD.memLp_mainD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:41:36.230193+00:00
-- url     : https://prove2.me/submissions/20ff4cf8-ac34-418e-a766-56de8c844f97

import Definitions.hex_55.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLpBzOfSup
import Definitions.hex_bf.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TendstoIntegralInnerGermMoving
import Definitions.hex_ea.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TendstoRatioPow
import Theorems.hex_18.hex_bf.Thm_Formalism_FourierDecayAlt_P_PBK_GermD_memLp_bz
import Theorems.hex_e1.hex_f6.Thm_Formalism_FourierDecayAlt_P_PBK_memLp_mainD


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBK
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ι : Type} {s : ℕ} {β ε : ℂ} {Y : Finset ι} {ut : ι → ℂ → ℂ → H} {bt : ι → ℂ → H} {SS : ℝ}
namespace Formalism.FourierDecayAlt.P.PBK
namespace GermD
theorem _root_.solution (hG : GermD s β ε Y ut bt SS) {h : ι} (hh : h ∈ Y) (x : ℂ) :
    MemLp (mainD s β ε (bt h) x) 2 volume := Formalism.FourierDecayAlt.P.PBK.memLp_mainD hG.hs β hG.hε (hG.meas h hh) (hG.memLp_bz hh).1 x
end GermD
end Formalism.FourierDecayAlt.P.PBK
