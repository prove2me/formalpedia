-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.RankinSelberg.RealGamma.lR_differentiableAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:53:27.669037+00:00
-- url     : https://prove2.me/submissions/036e1b5c-de37-4448-b149-db5a346b34b2

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_60.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergGammaBound
import Theorems.hex_17.hex_94.Thm_GlobalTheory_CompanionTheory_RankinSelberg_RealGamma_gammaR_differentiableAt
import Theorems.hex_43.hex_77.Thm_GlobalTheory_CompanionTheory_RankinSelberg_RealGamma_shift_differentiableAt
import Theorems.hex_45.hex_51.Thm_GlobalTheory_CompanionTheory_RankinSelberg_RealGamma_tail_re_pos
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Complex
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg GlobalTheory.CompanionTheory.RankinSelberg.RealGamma
namespace GlobalTheory.CompanionTheory.RankinSelberg.RealGamma
theorem _root_.solution {k : ℕ} (hk : 1 ≤ k) (δ : Bool) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (Ad3.lR k δ) s := by
  have h2 : DifferentiableAt ℂ (fun z : ℂ => Gammaℝ (z + if δ then 0 else 1)) s :=
    DifferentiableAt.comp (𝕜 := ℂ) (g := Gammaℝ) (f := fun z : ℂ => z + if δ then 0 else 1) s
      (gammaR_differentiableAt (tail_re_pos δ hs)) (differentiableAt_id.add_const _)
  exact (shift_differentiableAt hk hs).mul h2
end GlobalTheory.CompanionTheory.RankinSelberg.RealGamma
