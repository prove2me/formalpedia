-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NewformLiftDecay.norm_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:27:05.010544+00:00
-- url     : https://prove2.me/submissions/8206fb9f-6fc2-4732-b5bf-632fe74661ba

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_55.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftRapidDecay
import Theorems.hex_fd.hex_13.Thm_GlobalTheory_CompanionTheory_NewformLiftDecay_exists_level_idele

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
theorem _root_.solution {k N : ℕ} [NeZero N] {f : UpperHalfPlane → ℂ} {ω : HeckeCharacter ℚ} {φ : G2 → ℂ}
    (hL : Lift k N f ω φ) {u : FiniteAdelicGL ℚ 2} (hu : u ∈ Gamma0Level N) (g : G2) :
    ‖φ (g * finEmb ℚ 2 u)‖ = ‖φ g‖ := by
  obtain ⟨d, h1, h2⟩ := exists_level_idele N u hu
  rw [hL.level u hu d h1 h2 g, norm_mul, Circle.norm_coe, one_mul]
end GlobalTheory.CompanionTheory.NewformLiftDecay
