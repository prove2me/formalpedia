-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.Mu.psi_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:51:59.571306+00:00
-- url     : https://prove2.me/submissions/c710a7ab-c666-4146-a564-a2f0c751934f

import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_d0.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RepsProd
import Definitions.hex_78.hex_82.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_TripleSumIndependence_TripleSumIndep
import Theorems.hex_d5.hex_3e.Thm_Formalism_L2_PairingIndexBounds_Eq_Mu_orthH
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.Mu
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H : Sesq V} {α : V → ℂ} {Λ₁ Λ₂ Λ₃ : AddSubgroup V}
namespace Formalism.L2.PairingIndexBounds.Eq.Mu
theorem _root_.solution (hT : TripleData H α Λ₁ Λ₂ Λ₃) (p : V →+ V) (hporth : ∀ x y, H (p x) (y - p y) = 0)
    {a₂ a₃ b₂ b₃ : V} (ha₂ : a₂ ∈ partP p Λ₂) (ha₃ : a₃ ∈ partP p Λ₃) (hb₂ : b₂ ∈ partQ p Λ₂)
    (hb₃ : b₃ ∈ partQ p Λ₃) (h1 : a₃ + a₂ ∈ Λ₁) (h1' : b₃ + b₂ ∈ Λ₁) :
    psiT H α (a₃ + b₃) (a₂ + b₂) = psiT H α a₃ a₂ * psiT H α b₃ b₂ := by
  have hH1 : H a₃ b₂ = 0 := orthH p hporth ha₃.2 hb₂.2
  have hH2 : H b₃ a₂ = 0 := by rw [hT.herm a₂ b₃, orthH p hporth ha₂.2 hb₃.2, map_zero]
  have hH3 : H a₃ b₃ = 0 := orthH p hporth ha₃.2 hb₃.2
  have hH4 : H a₂ b₂ = 0 := orthH p hporth ha₂.2 hb₂.2
  have hH5 : H (a₃ + a₂) (b₃ + b₂) = 0 :=
    orthH p hporth (by rw [map_add, ha₃.2, ha₂.2]) (by rw [map_add, hb₃.2, hb₂.2, add_zero])
  have e3 := hT.sc₃.2 a₃ ha₃.1 b₃ hb₃.1
  have e2 := hT.sc₂.2 a₂ ha₂.1 b₂ hb₂.1
  have e1 := hT.sc₁.2 _ h1 _ h1'
  simp only [altE, hH3, hH4, hH5, Complex.zero_im, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one] at e1 e2 e3
  have him : altE H (a₃ + b₃) (a₂ + b₂) = altE H a₃ a₂ + altE H b₃ b₂ := by
    simp only [altE, map_add, LinearMap.add_apply, hH1, hH2, add_zero, zero_add, Complex.add_im]
  unfold psiT
  rw [e3, e2, show a₃ + b₃ + (a₂ + b₂) = (a₃ + a₂) + (b₃ + b₂) by abel, e1, him, Complex.ofReal_add, mul_add,
    Complex.exp_add]
  ring
end Formalism.L2.PairingIndexBounds.Eq.Mu
