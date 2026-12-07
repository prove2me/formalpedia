-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EulerThree.HalfWt.differentiableAt_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:12:30.342357+00:00
-- url     : https://prove2.me/submissions/9ac474ba-9b97-44db-9a99-03744efcfa23

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_1e.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnTprodCubicFactor
import Definitions.hex_97.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLFactorRankThreeUnramified
import Theorems.hex_5f.hex_73.Thm_GlobalTheory_CompanionTheory_EulerThree_HalfWt_one_sub_ne_zero
import Theorems.hex_ac.hex_50.Thm_GroundTheory_Automorphic_FourierWhittaker_IsLastRowUnit_inv
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_d4.hex_46.Thm_GroundTheory_Automorphic_Spherical_Bdd_neg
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
open Ad3 Ad3.S
noncomputable section
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementSection (localChar)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EulerThree GlobalTheory.CompanionTheory.EulerThree.HalfWt
open GlobalTheory.CompanionTheory.EulerThree
namespace GlobalTheory.CompanionTheory.EulerThree.HalfWt
theorem _root_.solution {p : ℕ} (hp : 2 ≤ p) {a s : ℂ} (ha : ‖a‖ = 1) (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z : ℂ => (1 - a * (p : ℂ) ^ (-z))⁻¹) s := by
  have hp0 : (p : ℂ) ≠ 0 := by
    have : p ≠ 0 := by omega
    exact_mod_cast this
  have hpow : DifferentiableAt ℂ (fun z : ℂ => (p : ℂ) ^ (-z)) s :=
    (differentiableAt_id.neg).const_cpow (Or.inl hp0)
  exact ((differentiableAt_const _).sub ((differentiableAt_const _).mul hpow)).inv
    (one_sub_ne_zero hp ha hs)
end GlobalTheory.CompanionTheory.EulerThree.HalfWt
