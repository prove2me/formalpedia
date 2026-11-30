-- Prove2me | solution 1 for GlobalTheory.ChernLevineNirenberg.mInt_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:23:50.348372+00:00
-- url     : https://prove2.me/submissions/ea1d1e7b-101b-48a0-a3f7-85beca75e90c

import Mathlib
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_93.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundUnitPotentials
import Theorems.hex_71.hex_55.Thm_GlobalTheory_ChernLevineNirenberg_mInt_zero
import Theorems.hex_d4.hex_e7.Thm_ReciprocityTheory_AnForm_M_mIntLinear
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory
open GlobalTheory.ChernLevineNirenberg
variable {X : Type} [TopologicalSpace X]
namespace GlobalTheory.ChernLevineNirenberg
theorem _root_.solution {e : ℕ} [CompactSpace X] [T2Space X] (A : FinHolAtlas e X)
    (Φ : Fin e → LocPot X) (hΦ : ∀ i, IsPotential A (Φ i)) (g : X → ℝ) (hg : Continuous g) :
    mInt A Φ (fun x => -g x) = -mInt A Φ g := by
  have := mIntLinear A Φ hΦ (-1) g (fun _ => 0) (mIntegrableCont A Φ hΦ g hg)
    (mIntegrableCont A Φ hΦ _ continuous_const)
  rw [mInt_zero] at this
  simpa using this
end GlobalTheory.ChernLevineNirenberg
