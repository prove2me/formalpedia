-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.Vac.spherical_section_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:42:22.303163+00:00
-- url     : https://prove2.me/submissions/68bb092b-eb6a-4d5f-a06f-71a53c4a2c1e

import Mathlib
import Definitions.hex_1e.hex_8c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_TopSing
import Definitions.hex_84.hex_11.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_MapsToUpToSign
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Matrix
open scoped NNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.Vac
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
namespace PositivityTheory.Rg.Sw.AbsSt.Vac
theorem _root_.solution (hD : CayleyBlocksInvertible) {n : ℕ} (p q : ℕ) (e : ℤ) (g : GR n) : F0 p q e g ≠ 0 := by
  have hne : (mR g).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (Units.isUnit (g : GL (Fin n ⊕ Fin n) ℂ))).ne_zero
  unfold F0 f0
  exact mul_ne_zero (zpow_ne_zero _ hne) (mul_ne_zero (zpow_ne_zero _ (hD n g).1) (zpow_ne_zero _ (hD n g).2))
end PositivityTheory.Rg.Sw.AbsSt.Vac
