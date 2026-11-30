-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_UnitFL_twNorm_mul__cbc69770f0f6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:15:19.888631+00:00
-- url     : https://prove2.me/submissions/75cb1e9e-1347-442a-a3b4-07e205189c0d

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
theorem _root_.solution {G : Type*} [Group G] (θ : Monoid.End G) (a b : G)
    (hc : ∀ i j : ℕ, Commute ((θ ^ i) a) ((θ ^ j) b)) (m : ℕ) :
    twNorm θ m (a * b) = twNorm θ m a * twNorm θ m b := by
  have hN : ∀ (m j : ℕ), Commute ((θ ^ j) a) (twNorm θ m b) := by
    intro m j
    induction m with
    | zero => simp
    | succ m ih =>
      rw [twNorm_succ]
      exact ih.mul_right (hc j m)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [twNorm_succ, twNorm_succ, twNorm_succ, ih, map_mul, mul_assoc, mul_assoc,
      ← mul_assoc (twNorm θ m b), ← (hN m m).eq, mul_assoc]
end GlobalTheory.CompanionTheory.UnitFL
