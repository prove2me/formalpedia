-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NewformLiftDecay.exists_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:41:26.377245+00:00
-- url     : https://prove2.me/submissions/aed5229f-f5bf-4121-a981-493565dabd21

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_55.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftRapidDecay
import Theorems.hex_60.hex_3f.Thm_GlobalTheory_CompanionTheory_NewformLiftDecay_norm_eq_archLift
import Theorems.hex_40.hex_e0.Thm_GroundTheory_Automorphic_GL2Classical_exists_decomposition
import Theorems.hex_08.hex_26.Thm_GroundTheory_Automorphic_GL2Classical_norm_archLift
import Theorems.hex_00.hex_3a.Thm_GroundTheory_Automorphic_GL2Classical_sqrt_zpow_eq_rpow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Automorphic.AdelicGLn (integralFiniteGL FiniteAdelicGL prodEquiv)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate MatrixGroups ModularForm
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftDecay
namespace GlobalTheory.CompanionTheory.NewformLiftDecay
theorem _root_.solution {k N : ℕ} [NeZero N] (f : CuspForm (CongruenceSubgroup.Gamma1 N) (k : ℤ))
    {ω : HeckeCharacter ℚ} {φ : G2 → ℂ} (hL : Lift k N f ω φ) : ∃ C : ℝ, ∀ g, ‖φ g‖ ≤ C := by
  obtain ⟨C, hC⟩ := CuspFormClass.exists_bound f
  refine ⟨C, fun g => ?_⟩
  obtain ⟨γ, h, hpos, u, hu, rfl⟩ := exists_decomposition N g
  rw [norm_eq_archLift hL γ hpos hu, norm_archLift _ hpos]
  set z : UpperHalfPlane := h • UpperHalfPlane.I
  have hy := z.im_pos
  have hpow : 0 < z.im ^ (((k : ℤ) : ℝ) / 2) := Real.rpow_pos_of_pos hy _
  have h1 := hC z
  rw [sqrt_zpow_eq_rpow hy]
  calc z.im ^ (((k : ℤ) : ℝ) / 2) * ‖f z‖ ≤ z.im ^ (((k : ℤ) : ℝ) / 2) * (C / z.im ^ (((k : ℤ) : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left h1 hpow.le
    _ = C := by field_simp
end GlobalTheory.CompanionTheory.NewformLiftDecay
