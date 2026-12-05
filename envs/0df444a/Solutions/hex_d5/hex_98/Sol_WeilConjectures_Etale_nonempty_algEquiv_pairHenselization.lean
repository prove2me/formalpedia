-- Prove2me | solution 1 for WeilConjectures.Etale.nonempty_algEquiv_pairHenselization
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:29:20.927145+00:00
-- url     : https://prove2.me/submissions/7be30b6c-1abb-4466-af67-444e7aff6d49

import Mathlib
import Definitions.hex_b7.hex_a5.Def_WeilConjectures_ArtinApprox_AlgPSUnivHeavy3
import Theorems.hex_1c.hex_cf.Thm_WeilConjectures_ArtinApprox_pairHenselization_algHom_ext
import Theorems.hex_e2.hex_d2.Thm_WeilConjectures_Etale_henselianLocalRing_of_surjective_nilpotent

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.nonempty_algEquiv_pairHenselization`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open Polynomial IsLocalRing WeilConjectures.Etale WeilConjectures.ArtinApprox WeilConjectures.Etale.Henselization

namespace WeilConjectures.Etale

universe u

/-- Henselization along a maximal ideal and a power of it -/
theorem _root_.solution {P : Type u} [CommRing P] (J₁ J₂ : Ideal P)
    [J₂.IsMaximal] (h12 : J₁ ≤ J₂) (k : ℕ) (hk : J₂ ^ k ≤ J₁) :
    Nonempty (pairHenselization J₁ ≃ₐ[P] pairHenselization J₂) := by
  let H₁ := pairHenselization J₁
  let H₂ := pairHenselization J₂

  have hprime : ∀ Q : Ideal P, Q.IsPrime → J₁ ≤ Q → J₂ ≤ Q := fun Q hQ h ↦
    hQ.le_of_pow_le (hk.trans h)
  have hne : J₂.map (Ideal.Quotient.mk J₁) ≠ ⊤ := fun h ↦ (inferInstance : J₂.IsMaximal).ne_top (by
    have := Ideal.comap_map_of_surjective (Ideal.Quotient.mk J₁) Ideal.Quotient.mk_surjective J₂
    rw [h, Ideal.comap_top, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.2 h12] at this
    exact this.symm)
  have hJ₂q : (J₂.map (Ideal.Quotient.mk J₁)).IsMaximal :=
    (Ideal.map_eq_top_or_isMaximal_of_surjective (Ideal.Quotient.mk J₁) Ideal.Quotient.mk_surjective
      (inferInstance : J₂.IsMaximal)).resolve_left hne
  have : IsLocalRing (P ⧸ J₁) := by
    refine IsLocalRing.of_unique_max_ideal ⟨_, hJ₂q, fun M hM ↦ ?_⟩
    have hc : (M.comap (Ideal.Quotient.mk J₁)).IsMaximal :=
      Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
    have hle : J₁ ≤ M.comap (Ideal.Quotient.mk J₁) := fun x hx ↦ by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hx]; exact zero_mem _
    have heq : J₂ = M.comap (Ideal.Quotient.mk J₁) :=
      (inferInstance : J₂.IsMaximal).eq_of_le hc.ne_top (hprime _ hc.isPrime hle)
    rw [heq, Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective]
  have hmaxq : maximalIdeal (P ⧸ J₁) = J₂.map (Ideal.Quotient.mk J₁) :=
    (eq_maximalIdeal hJ₂q).symm
  have hkq : maximalIdeal (P ⧸ J₁) ^ k = ⊥ := by
    rw [hmaxq, ← Ideal.map_pow, eq_bot_iff]
    exact (Ideal.map_mono hk).trans (Ideal.map_quotient_self J₁).le
  let q : H₁ →+* P ⧸ J₁ := (quotientEquiv J₁).toRingHom.comp (Ideal.Quotient.mk _)
  have hq : Function.Surjective q :=
    (quotientEquiv J₁).surjective.comp Ideal.Quotient.mk_surjective
  have hqker : RingHom.ker q = J₁.map (algebraMap P H₁) := by
    ext x
    rw [RingHom.mem_ker]
    change quotientEquiv J₁ (Ideal.Quotient.mk _ x) = 0 ↔ _
    rw [map_eq_zero_iff _ (quotientEquiv J₁).injective, Ideal.Quotient.eq_zero_iff_mem]
  have : HenselianLocalRing H₁ :=
    henselianLocalRing_of_surjective_nilpotent _ q hq hqker k hkq
  have hJ₁H₁ : J₁.map (algebraMap P H₁) ≤ maximalIdeal H₁ :=
    (HenselianRing.jac (R := H₁) (I := J₁.map (algebraMap P H₁))).trans
      (by rw [jacobson_eq_maximalIdeal ⊥ bot_ne_top])
  have hJ₂H₁ : J₂.map (algebraMap P H₁) ≤ maximalIdeal H₁ := by
    refine (maximalIdeal.isMaximal H₁).isPrime.le_of_pow_le (n := k) ?_
    rw [← Ideal.map_pow]
    exact (Ideal.map_mono hk).trans hJ₁H₁
  have hJ₂H₂ : J₂.map (algebraMap P H₂) ≤ maximalIdeal H₂ :=
    (maximalIdeal_pairHenselization J₂).symm.le
  have hJ₁H₂ : J₁.map (algebraMap P H₂) ≤ maximalIdeal H₂ := (Ideal.map_mono h12).trans hJ₂H₂
  let φ : H₁ →ₐ[P] H₂ := pairHenselizationLift hJ₁H₂
  let ψ : H₂ →ₐ[P] H₁ := pairHenselizationLift hJ₂H₁
  exact ⟨AlgEquiv.ofAlgHom φ ψ (pairHenselization_algHom_ext hJ₂H₂ _ _)
    (pairHenselization_algHom_ext hJ₁H₁ _ _)⟩

end WeilConjectures.Etale
end

end
