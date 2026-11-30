-- Prove2me | solution 1 for GlobalTheory.ModularLattice.HasModular.mul_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:01:15.890595+00:00
-- url     : https://prove2.me/submissions/4dcc75e7-06f4-41c3-9a2b-4f5c1faeb2d2

import Mathlib
import Definitions.hex_4d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulInvolEqOfFixed
import Definitions.hex_e5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopOfSmul
import Theorems.hex_d7.hex_0e.Thm_GlobalTheory_ModularLattice_map_algebraMap
import Theorems.hex_5a.hex_58.Thm_GlobalTheory_ModularLattice_conjO_conjO
import Theorems.hex_25.hex_4f.Thm_GlobalTheory_ModularLattice_cancel_mem
import Theorems.hex_86.hex_72.Thm_GlobalTheory_ModularLattice_conj_mul_mem
import Theorems.hex_b3.hex_32.Thm_GlobalTheory_ModularLattice_HasModular_scale
import Theorems.hex_9d.hex_d8.Thm_GlobalTheory_ModularLattice_HasModular_inert

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.ModularLattice
variable {E : Type} [Field E] [NumberField E]
variable {d : ℕ}
variable {σ : E →+* E} {h : (Fin d → E) → (Fin d → E) → E}
namespace GlobalTheory.ModularLattice
namespace HasModular
theorem _root_.solution (hσ : ∀ x, σ (σ x) = x) (hadd : ∀ y x x', h y (x + x') = h y x + h y x')
    (hsm : ∀ y (a : E) x, h y (a • x) = a * h y x) (hsy : ∀ x y, h y x = σ (h x y)) (hd : Even d)
    (hun : ∀ p : Ideal (𝓞 E), p.IsMaximal → ∃ θ, conjO σ θ - θ ∉ p) (I : Ideal (𝓞 E)) :
    I ≠ ⊥ → (∀ o ∈ I, conjO σ o ∈ I) → ∀ A : FractionalIdeal (𝓞 E)⁰ E, A ≠ 0 → (∀ z ∈ A, σ z ∈ A) →
      HasModular h A → HasModular h (A * (I : FractionalIdeal (𝓞 E)⁰ E)) := by
  induction I using IsNoetherian.induction with
  | hgt I ih =>
  intro hI0 hIσ A hA0 hAσ hA
  have hcoe : ∀ J : Ideal (𝓞 E), (∀ o ∈ J, conjO σ o ∈ J) →
      ∀ z ∈ (J : FractionalIdeal (𝓞 E)⁰ E), σ z ∈ (J : FractionalIdeal (𝓞 E)⁰ E) := by
    intro J hJ z hz
    obtain ⟨c, hc, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hz
    exact FractionalIdeal.mem_coeIdeal_of_mem _ (hJ c hc)
  have step : ∀ P : Ideal (𝓞 E), P ≠ ⊤ → (∀ o ∈ P, conjO σ o ∈ P) → I ≤ P →
      HasModular h (A * (P : FractionalIdeal (𝓞 E)⁰ E)) → HasModular h (A * (I : FractionalIdeal (𝓞 E)⁰ E)) := by
    intro P hPt hPσ hIP hAP
    obtain ⟨J, rfl⟩ := Ideal.dvd_iff_le.2 hIP
    have hP0 : P ≠ ⊥ := left_ne_zero_of_mul hI0
    have hJ0 : J ≠ ⊥ := right_ne_zero_of_mul hI0
    have hP0' : (P : FractionalIdeal (𝓞 E)⁰ E) ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.2 hP0
    have hlt : P * J < J := by
      refine lt_of_le_of_ne Ideal.mul_le_right fun e => hPt ?_
      have : P * J = 1 * J := by rw [one_mul]; exact e
      rw [mul_right_cancel₀ hJ0 this, Ideal.one_eq_top]
    have hJσ : ∀ o ∈ J, conjO σ o ∈ J := by
      intro o ho
      have : algebraMap (𝓞 E) E (conjO σ o) ∈ (J : FractionalIdeal (𝓞 E)⁰ E) := by
        refine cancel_mem hP0' fun t ht => ?_
        have h1 := FractionalIdeal.mul_mem_mul (hcoe P hPσ t ht) (FractionalIdeal.mem_coeIdeal_of_mem (𝓞 E)⁰ ho)
        rw [← FractionalIdeal.coeIdeal_mul] at h1
        have h2 := hcoe _ hIσ _ h1
        rwa [map_mul, hσ, FractionalIdeal.coeIdeal_mul, mul_comm (P : FractionalIdeal (𝓞 E)⁰ E)] at h2
      obtain ⟨c, hc, e⟩ := (FractionalIdeal.mem_coeIdeal _).1 this
      rwa [← IsFractionRing.injective (𝓞 E) E e]
    rw [FractionalIdeal.coeIdeal_mul, ← mul_assoc]
    exact ih J hlt hJ0 hJσ _ (mul_ne_zero hA0 hP0') (conj_mul_mem hAσ (hcoe P hPσ)) hAP
  by_cases hIt : I = ⊤
  · rw [hIt, FractionalIdeal.coeIdeal_top, mul_one]; exact hA
  obtain ⟨p, hp, hIp⟩ := Ideal.exists_le_maximal I hIt
  have hp0 : p ≠ ⊥ := fun e => hI0 (le_bot_iff.1 (e ▸ hIp))
  by_cases hpσ : ∀ o ∈ p, conjO σ o ∈ p
  · obtain ⟨θ, hθ⟩ := hun p hp
    exact step p hp.ne_top hpσ hIp (hA.inert hσ hadd hsm hsy hd hA0 hAσ p hp hp0 hpσ θ hθ)
  · let q : Ideal (𝓞 E) := p.comap (conjO σ)
    have hq : ∀ o, o ∈ q ↔ conjO σ o ∈ p := fun o => Iff.rfl
    have hpq : p ⊔ q = ⊤ := by
      refine hp.out.2 _ (lt_of_le_of_ne le_sup_left fun e => hpσ fun o ho => ?_)
      rw [e]
      exact Ideal.mem_sup_right ((hq _).2 (by rwa [conjO_conjO hσ]))
    have hinf : p * q = p ⊓ q := Ideal.mul_eq_inf_of_coprime hpq
    refine step (p * q) (fun e => hp.ne_top (top_le_iff.1 (e ▸ Ideal.mul_le_left))) ?_ ?_ ?_
    · intro o ho
      rw [hinf] at ho ⊢
      exact ⟨ho.2, (hq _).2 (by rw [conjO_conjO hσ]; exact ho.1)⟩
    · rw [hinf]; exact fun o ho => ⟨hIp ho, hIp (hIσ o ho)⟩
    · rw [FractionalIdeal.coeIdeal_mul, ← mul_assoc]
      refine hA.scale hσ hadd hsm hsy (FractionalIdeal.coeIdeal_ne_zero.2 hp0) fun z => ⟨fun hz => ?_, fun hz => ?_⟩
      · obtain ⟨c, hc, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hz
        exact FractionalIdeal.mem_coeIdeal_of_mem _ ((hq c).1 hc)
      · obtain ⟨c, hc, e⟩ := (FractionalIdeal.mem_coeIdeal _).1 hz
        refine (FractionalIdeal.mem_coeIdeal _).2 ⟨conjO σ c, (hq _).2 (by rwa [conjO_conjO hσ]), ?_⟩
        rw [← map_algebraMap, e, hσ]
end HasModular
end GlobalTheory.ModularLattice
