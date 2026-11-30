-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_UnitFL_twNorm_one__cec64a62ace1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:42:42.523544+00:00
-- url     : https://prove2.me/submissions/66cba1ce-839c-4d56-ab59-75b6bcfa1bf8

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_6d.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitFundamentalLemmaFirstHolds
import Theorems.hex_e3.hex_fc.Thm_PositivityTheory_Rg_Tf_Loc_twNorm_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Polynomial PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitFL
noncomputable section
namespace GlobalTheory.CompanionTheory.UnitFL
theorem _root_.solution {G : Type*} [Group G] (θ : Monoid.End G) (m : ℕ) : twNorm θ m (1 : G) = 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [twNorm_succ, ih]; simp
end GlobalTheory.CompanionTheory.UnitFL
