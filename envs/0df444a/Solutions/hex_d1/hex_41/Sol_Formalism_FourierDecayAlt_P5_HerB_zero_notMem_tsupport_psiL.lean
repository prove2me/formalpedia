-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerB.zero_notMem_tsupport_psiL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:28:28.114052+00:00
-- url     : https://prove2.me/submissions/4dfea8ae-caef-4113-b823-1f96922fe886

import Definitions.hex_58.hex_dc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntMulOfCpt
import Definitions.hex_37.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZeroNotMemTsupportPsiL
import Theorems.hex_4b.hex_db.Thm_Formalism_FourierDecayAlt_P5_HerB_tsupport_psiL
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB
namespace Formalism.FourierDecayAlt.P5.HerB
theorem _root_.solution (n : ℕ) : (0 : ℂ) ∉ tsupport (psiL n) := by
  intro h
  have h1 := (tsupport_psiL n h).1
  rw [norm_zero] at h1
  exact absurd h1 (not_le.2 (Real.exp_pos _))
end Formalism.FourierDecayAlt.P5.HerB
