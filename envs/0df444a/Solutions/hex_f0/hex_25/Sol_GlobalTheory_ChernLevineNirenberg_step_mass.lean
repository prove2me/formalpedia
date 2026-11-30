-- Prove2me | solution 1 for GlobalTheory.ChernLevineNirenberg.step_mass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:36:31.511175+00:00
-- url     : https://prove2.me/submissions/d52ba084-8cb0-4a58-bddd-5b7f8a7c10b1

import Mathlib
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_93.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundUnitPotentials
import Theorems.hex_8f.hex_31.Thm_GlobalTheory_ChernLevineNirenberg_cons_isPotential
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_6d.hex_59.Thm_ReciprocityTheory_AnForm_M_mIntAdd
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_a5.hex_90.Thm_ReciprocityTheory_AnForm_M_stokes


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
theorem _root_.solution {n : ℕ} [CompactSpace X] [T2Space X] (A : FinHolAtlas (n + 1) X)
    (Om : LocPot X) (τ : Fin n → LocPot X) (v : X → ℝ) (hOm : IsPotential A Om)
    (hτ : ∀ i, IsPotential A (τ i)) (hv : A.Smooth v) :
    mInt A (Fin.cons (Om + LocPot.ofFun v) τ) (fun _ => 1) =
      mInt A (Fin.cons Om τ) (fun _ => 1) := by
  have pv := isPotential_ofFun A v hv
  have h6 := mIntAdd A Om (LocPot.ofFun v) τ hOm pv hτ (fun _ => 1)
    (mIntegrableCont A _ (cons_isPotential A _ τ hOm hτ) _ continuous_const)
    (mIntegrableCont A _ (cons_isPotential A _ τ pv hτ) _ continuous_const)
  have h7 := stokes A v hv τ hτ
  linarith
end GlobalTheory.ChernLevineNirenberg
