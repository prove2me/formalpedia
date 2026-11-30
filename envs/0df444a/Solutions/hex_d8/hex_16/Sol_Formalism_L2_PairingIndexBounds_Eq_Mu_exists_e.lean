-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.Mu.exists_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:52:40.621259+00:00
-- url     : https://prove2.me/submissions/624f0f98-4680-4795-8606-7353acd30338

import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_d0.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RepsProd
import Definitions.hex_78.hex_82.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_TripleSumIndependence_TripleSumIndep
import Theorems.hex_6a.hex_53.Thm_Formalism_L2_PairingIndexBounds_Eq_Mu_relIdx_smul_mem
import Theorems.hex_23.hex_21.Thm_Formalism_L2_Th1_H_relIdx_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.Mu
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H : Sesq V} {α : V → ℂ} {Λ₁ Λ₂ Λ₃ : AddSubgroup V}
namespace Formalism.L2.PairingIndexBounds.Eq.Mu
theorem _root_.solution (hT : TripleData H α Λ₁ Λ₂ Λ₃) :
    ∃ e : ℕ, 0 < e ∧ (∀ x ∈ Λ₂, e • x ∈ Λ₁) ∧ (∀ x ∈ Λ₃, e • x ∈ Λ₁) ∧ (∀ x ∈ Λ₃, e • x ∈ Λ₂) := by
  refine ⟨relIdx Λ₁ Λ₂ * relIdx Λ₁ Λ₃ * relIdx Λ₂ Λ₃,
    Nat.pos_of_ne_zero (mul_ne_zero (mul_ne_zero hT.i₁₂ hT.i₁₃) hT.i₂₃), ?_, ?_, ?_⟩
  · intro x hx
    have h := Λ₁.nsmul_mem (relIdx_smul_mem (M := Λ₁) hx) (relIdx Λ₁ Λ₃ * relIdx Λ₂ Λ₃)
    rw [smul_smul] at h
    convert h using 2; ring
  · intro x hx
    have h := Λ₁.nsmul_mem (relIdx_smul_mem (M := Λ₁) hx) (relIdx Λ₁ Λ₂ * relIdx Λ₂ Λ₃)
    rw [smul_smul] at h
    convert h using 2; ring
  · intro x hx
    have h := Λ₂.nsmul_mem (relIdx_smul_mem (M := Λ₂) hx) (relIdx Λ₁ Λ₂ * relIdx Λ₁ Λ₃)
    rw [smul_smul] at h
    convert h using 2
end Formalism.L2.PairingIndexBounds.Eq.Mu
