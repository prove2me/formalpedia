-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.degAt_disc_power_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:09:53.781079+00:00
-- url     : https://prove2.me/submissions/67e38619-bb88-45ee-b2c0-33bb2271d98b

import Definitions.hex_ec.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerMonomialMemSupported
import Definitions.hex_65.hex_a8.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerMonomialDegreeAtW
import Theorems.hex_6b.hex_3f.Thm_Formalism_MainNotions_SelectionLemmas_Pf_mem_degAt_det
import Theorems.hex_8c.hex_50.Thm_Formalism_MainNotions_SelectionLemmas_Pf_degAt_X
import Theorems.hex_ae.hex_d3.Thm_Formalism_MainNotions_SelectionLemmas_Pf_degAt_mul
import Theorems.hex_2d.hex_88.Thm_Formalism_MainNotions_SelectionLemmas_Pf_degAt_pow
import Theorems.hex_cf.hex_94.Thm_Formalism_MainNotions_SelectionLemmas_Pf_degAt_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (O : Type) [CommRing O] (j : ℤ) (b : ℤ → ℕ) (x : ℤ) :
    DegAt x (X.discPowerMonomialDegree p K j b x) (X.discPowerTimesMonomial p K O j b) := by
  classical
  unfold Dat.discPowerMonomialDegree Dat.discPowerTimesMonomial Dat.Dw
  refine degAt_mul (degAt_pow (mem_degAt_det _ x) _) ?_
  exact degAt_prod Finset.univ _ _ fun i _ => degAt_pow (degAt_X (x := x) (X.F.fr (j - 1) i.val, (0 : Fin r))) _
end Formalism.MainNotions.SelectionLemmas.Pf
