-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.Mu.tripleSum_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:31:21.28544+00:00
-- url     : https://prove2.me/submissions/8e9243c1-9907-4a26-a295-f1d03cf004eb

import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_d0.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_RepsProd
import Definitions.hex_78.hex_82.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_TripleSumIndependence_TripleSumIndep
import Theorems.hex_4b.hex_89.Thm_Formalism_L2_PairingIndexBounds_Eq_Mu_tripleSum_eq
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_86.hex_00.Thm_Formalism_L2_Th1_H_Tri_tripleSum_eq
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
theorem _root_.solution (hT : TripleData H α Λ₁ Λ₂ Λ₃) (m m' r : V →+ V) (e : ℕ)
    (inv : ∀ x, m' (m x) = x + e • r x) (hm1 : ∀ x ∈ Λ₁, m x ∈ Λ₁) (hm'1 : ∀ x ∈ Λ₁, m' x ∈ Λ₁)
    (her2 : ∀ x ∈ Λ₂, e • r x ∈ Λ₁) (her3 : ∀ x ∈ Λ₃, e • r x ∈ Λ₁)
    (hmα1 : ∀ x ∈ Λ₁, α (m x) = α x) (hmα2 : ∀ x ∈ Λ₂, α (m x) = α x) (hmα3 : ∀ x ∈ Λ₃, α (m x) = α x)
    (hmH : ∀ z ∈ Λ₃, ∀ y ∈ Λ₂, ∃ k : ℤ, altE H (m z) (m y) = -altE H z y + 2 * k)
    {A₂ A₃ : Finset V} (hA₂ : ∀ x ∈ A₂, x ∈ Λ₂) (hA₃ : ∀ x ∈ A₃, x ∈ Λ₃)
    (hi₂ : Set.InjOn m ↑A₂) (hi₃ : Set.InjOn m ↑A₃) :
    tripleSum H α Λ₁ (A₂.image m) (A₃.image m) = conj (tripleSum H α Λ₁ A₂ A₃) := by
  have hreal : ∀ {Λ : AddSubgroup V}, IsSemiChar H Λ α → ∀ x ∈ Λ, conj (α x) = α x := by
    intro Λ hs x hx
    rcases hs.1 x hx with h | h <;> rw [h] <;> simp
  rw [tripleSum_eq, tripleSum_eq, Finset.sum_image hi₃, map_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Finset.sum_image hi₂, map_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hz3 := hA₃ z hz
  have hy2 := hA₂ y hy
  have hc : m z + m y ∈ Λ₁ ↔ z + y ∈ Λ₁ := by
    rw [show m z + m y = m (z + y) from (map_add m z y).symm]
    refine ⟨fun h => ?_, fun h => hm1 _ h⟩
    have a1 := hm'1 _ h
    rw [inv, map_add, smul_add] at a1
    have := Λ₁.sub_mem a1 (Λ₁.add_mem (her3 z hz3) (her2 y hy2))
    rwa [show z + y + (e • r z + e • r y) - (e • r z + e • r y) = z + y by abel] at this
  unfold tf
  by_cases h : z + y ∈ Λ₁
  · rw [if_pos (hc.2 h), if_pos h]
    obtain ⟨k, hk⟩ := hmH z hz3 y hy2
    unfold psiT
    rw [show m z + m y = m (z + y) from (map_add m z y).symm, hmα1 _ h, hmα2 _ hy2, hmα3 _ hz3, hk, map_mul, map_mul, map_mul,
      hreal hT.sc₁ _ h, hreal hT.sc₂ _ hy2, hreal hT.sc₃ _ hz3, ← Complex.exp_conj]
    congr 1
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-k, ?_⟩
    simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  · rw [if_neg (fun h' => h (hc.1 h')), if_neg h, map_zero]
end Formalism.L2.PairingIndexBounds.Eq.Mu
