-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelbergEulerProduct.w_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:36:22.872014+00:00
-- url     : https://prove2.me/submissions/31b05823-cac1-432f-b906-0c5c12821049

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_ca.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergEulerProductPartial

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
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergEulerProduct
variable {N : ℕ} {ω : HeckeCharacter ℚ} {W : G2 → ℂ} {μ₁ μ₂ : ∀ v : Pl, (Qv v)ˣ →* ℂˣ}
  {φ₀ : ∀ v : Pl, (Fin 2 → Qv v) → ℂ}
namespace GlobalTheory.CompanionTheory.RankinSelbergEulerProduct
theorem _root_.solution (hB : B0) (hM : M0) (hm : Mod N ω W μ₁ μ₂ φ₀) {v : Pl} (hv : ¬ pOf v ∣ N)
    {x : GL (Fin 2) (Qv v)} (hx : x ∈ integralGL (Qv v) 2) (g : GL (Fin 2) (Qv v)) :
    W2 (localAdelicChar ℚ v) (μ₁ v) (μ₂ v) (φ₀ v) (g * x) = W2 (localAdelicChar ℚ v) (μ₁ v) (μ₂ v) (φ₀ v) g := by
  obtain ⟨h1, h2, h3⟩ := hm.good v hv
  rw [h3]
  exact (hM (Qv v) (localAdelicChar ℚ v) (hB.1 v).1 (μ₁ v) (μ₂ v) (hm.u₁ v) (hm.u₂ v) h1 h2).2.2.1 x hx g
end GlobalTheory.CompanionTheory.RankinSelbergEulerProduct
