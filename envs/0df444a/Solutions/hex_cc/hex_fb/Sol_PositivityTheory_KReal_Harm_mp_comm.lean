-- Prove2me | solution 1 for PositivityTheory.KReal.Harm.mp_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:43:34.936278+00:00
-- url     : https://prove2.me/submissions/0db0dcf8-6840-4339-b97b-3716b310cfd0

import Definitions.hex_f2.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreLie
import Definitions.hex_25.hex_d8.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_CoreHarm
import Theorems.hex_8f.hex_09.Thm_PositivityTheory_KReal_Harm_hc_ext
import Theorems.hex_f3.hex_12.Thm_PositivityTheory_KReal_Harm_mp_hc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ThetaSummability.Real ReciprocityTheory.ChartRestriction.G.ThK.Real FockH1Action MvPolynomial Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.KReal
open PositivityTheory.KReal.Harm
variable {σ : Type}
namespace PositivityTheory.KReal.Harm
theorem _root_.solution (T A B : Module.End ℂ (MvPolynomial σ ℂ))
    (hT : ∀ e P, homogeneousComponent e (T P) = T (homogeneousComponent e P))
    (h : T * A - A * T = B) (g : MvPolynomial σ ℂ) :
    T (minusPart A g) - minusPart A (T g) = minusPart B g := by
  apply hc_ext
  intro d
  have e1 : homogeneousComponent d (T (minusPart A g)) =
      homogeneousComponent d (T (A (homogeneousComponent (d + 2) g))) := by
    rw [hT, mp_hc, ← hT]
  have e2 : homogeneousComponent d (minusPart A (T g)) =
      homogeneousComponent d (A (T (homogeneousComponent (d + 2) g))) := by
    rw [mp_hc, hT]
  rw [map_sub, e1, e2, mp_hc, ← h, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, map_sub]
end PositivityTheory.KReal.Harm
