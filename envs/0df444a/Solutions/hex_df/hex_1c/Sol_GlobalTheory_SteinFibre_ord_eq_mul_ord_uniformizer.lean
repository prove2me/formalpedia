-- Prove2me | solution 1 for GlobalTheory.SteinFibre.ord_eq_mul_ord_uniformizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:22:19.002698+00:00
-- url     : https://prove2.me/submissions/c904229d-3a4a-4521-8361-52b55bdeac49

import Mathlib
import Definitions.hex_52.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdEqZeroOfUnderEqBot
import Definitions.hex_55.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformizerOrderMultiplicative
import Theorems.hex_10.hex_c5.Thm_GlobalTheory_SteinFibre_exists_mul_eq_mul_pow_of_uniformizer
import Theorems.hex_7a.hex_19.Thm_GlobalTheory_SteinFibre_ord_eq_zero_of_not_mem_under
import Theorems.hex_e8.hex_47.Thm_GlobalTheory_SteinFibre_ord_pow_of_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
set_option autoImplicit false
open GlobalTheory GlobalTheory.SteinFibre
namespace GlobalTheory.SteinFibre
theorem _root_.solution : ∀ (X : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X]
    [IsDedekindDomain Γ(X, ⊤)] (z : X)
    (P : Ideal Γ(X, ⊤)) (π a : Γ(X, ⊤)) (n : ℕ), P.IsPrime → P ≠ ⊥ → GlobalTheory.SteinFibre.under z = P →
    π ∈ P → π ∉ P ^ 2 → a ∈ P ^ n → a ∉ P ^ (n + 1) →
      Scheme.ord (algebraMap Γ(X, ⊤) X.functionField a) z =
        n * Scheme.ord (algebraMap Γ(X, ⊤) X.functionField π) z := by
  intro X _ _ _ z P π a n hP _ hz hπ hπ2 ha ha1
  haveI : Nonempty (⊤ : X.Opens) := ⟨⟨Nonempty.some inferInstance, trivial⟩⟩
  have inj : Function.Injective (algebraMap Γ(X, ⊤) X.functionField) :=
    X.germToFunctionField_injective ⊤
  obtain ⟨s, s', hs, hs', he⟩ := exists_mul_eq_mul_pow_of_uniformizer P π a n hπ hπ2 ha ha1
  have ha0 : a ≠ 0 := by rintro rfl; exact ha1 (Ideal.zero_mem _)
  have hπ0 : π ≠ 0 := by rintro rfl; exact hπ2 (Ideal.zero_mem _)
  have hs0 : s ≠ 0 := by rintro rfl; exact hs (Ideal.zero_mem _)
  have hs'0 : s' ≠ 0 := by rintro rfl; exact hs' (Ideal.zero_mem _)
  rw [← hz] at hs hs'
  have nz : ∀ x : Γ(X, ⊤), x ≠ 0 → algebraMap Γ(X, ⊤) X.functionField x ≠ 0 :=
    fun x hx => (map_ne_zero_iff _ inj).2 hx
  have key := congrArg (fun x => Scheme.ord (algebraMap Γ(X, ⊤) X.functionField x) z) he
  simp only [map_mul, map_pow] at key
  rw [Scheme.ord_mul (nz s' hs'0) (nz a ha0), Scheme.ord_mul (nz s hs0) (pow_ne_zero _ (nz π hπ0)),
    ord_eq_zero_of_not_mem_under z s' hs', ord_eq_zero_of_not_mem_under z s hs, zero_add, zero_add,
    ord_pow_of_ne_zero z _ (nz π hπ0)] at key
  exact key
end GlobalTheory.SteinFibre
