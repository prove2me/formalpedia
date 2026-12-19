-- Prove2me | solution 1 for NumberField.exists_subfield_cyclotomic_prime_of_dvd_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T02:19:01.39412+00:00
-- url     : https://prove2.me/submissions/7ff37480-3894-4416-af7f-bb6c9b4e245d

import Mathlib
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField

namespace X1N

theorem ram_aux (q : ℕ) (hq : q.Prime) (d : ℕ) (hd : d ∣ q - 1)
    (F : Type*) [Field F] [NumberField F] [IsGalois ℚ F]
    [Algebra F (CyclotomicField q ℚ)] [IsScalarTower ℚ F (CyclotomicField q ℚ)]
    (hF : Module.finrank ℚ F = d) :
    (Ideal.span {(q : ℤ)}).ramificationIdxIn (𝓞 F) = d := by
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : NeZero q := ⟨hq.ne_zero⟩
  let L := CyclotomicField q ℚ
  haveI : IsCyclotomicExtension {q} ℚ L := CyclotomicField.isCyclotomicExtension q ℚ
  haveI : NumberField L := IsCyclotomicExtension.numberField {q} ℚ L
  haveI : IsGalois ℚ L := IsCyclotomicExtension.isGalois {q} ℚ L
  haveI : IsGalois F L := IsGalois.tower_top_of_isGalois ℚ F L
  have hL : (Ideal.span {(q : ℤ)}).ramificationIdxIn (𝓞 L) = q - 1 :=
    IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_prime q L
  obtain ⟨P0, hP0, hP0l⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (Ideal.span {(q : ℤ)}) (S := 𝓞 F)
  have htower : (Ideal.span {(q : ℤ)}).ramificationIdxIn (𝓞 F) * P0.ramificationIdxIn (𝓞 L) =
      (Ideal.span {(q : ℤ)}).ramificationIdxIn (𝓞 L) :=
    Ideal.ramificationIdxIn_mul_ramificationIdxIn P0 Gal(F/ℚ) _ Gal(L/ℚ) Gal(L/F)
  have h1 := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (Ideal.span {(q : ℤ)}) (𝓞 F) Gal(F/ℚ)
  have h2 := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn P0 (𝓞 L) Gal(L/F)
  rw [IsGalois.card_aut_eq_finrank, hF] at h1
  rw [IsGalois.card_aut_eq_finrank] at h2
  have hfin := Module.finrank_mul_finrank ℚ F L
  have hLq : Module.finrank ℚ L = q - 1 := by
    rw [IsCyclotomicExtension.Rat.finrank q L, Nat.totient_prime hq]
  rw [hF, hLq] at hfin
  have hdpos : 0 < d := hF ▸ Module.finrank_pos
  have hmpos : 0 < Module.finrank F L := Module.finrank_pos
  have e1 : (Ideal.span {(q : ℤ)}).ramificationIdxIn (𝓞 F) ≤ d := by
    apply Nat.le_of_dvd hdpos
    rw [← h1]
    exact ⟨((Ideal.span {(q : ℤ)}).primesOver (𝓞 F)).ncard *
      (Ideal.span {(q : ℤ)}).inertiaDegIn (𝓞 F), by ring⟩
  have e2 : P0.ramificationIdxIn (𝓞 L) ≤ Module.finrank F L := by
    apply Nat.le_of_dvd hmpos
    rw [← h2]
    exact ⟨(P0.primesOver (𝓞 L)).ncard * P0.inertiaDegIn (𝓞 L), by ring⟩
  rw [hL] at htower
  have hdm : d * Module.finrank F L = q - 1 := hfin
  by_contra hne
  have hlt : (Ideal.span {(q : ℤ)}).ramificationIdxIn (𝓞 F) < d := lt_of_le_of_ne e1 hne
  have : (Ideal.span {(q : ℤ)}).ramificationIdxIn (𝓞 F) * P0.ramificationIdxIn (𝓞 L) <
      d * Module.finrank F L :=
    Nat.mul_lt_mul_of_lt_of_le hlt e2 hmpos
  omega

theorem cyc_exists {G : Type*} [Group G] [Finite G] [IsCyclic G] (d : ℕ) (hd : d ∣ Nat.card G) :
    ∃ H : Subgroup G, Nat.card H = d := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hd0 : d ≠ 0 := fun h => by rw [h] at hd; exact absurd (Nat.eq_zero_of_zero_dvd hd) hpos.ne'
  obtain ⟨e, he⟩ := hd
  have he0 : e ≠ 0 := fun h => by rw [h] at he; simp at he; omega
  refine ⟨Subgroup.zpowers (g ^ e), ?_⟩
  rw [Nat.card_zpowers, orderOf_pow_of_dvd he0 (by rw [hg, he]; exact Dvd.intro_left _ rfl), hg, he]
  exact Nat.mul_div_cancel d (Nat.pos_of_ne_zero he0)



theorem unr_sub {F L : Type*} [Field F] [Field L] [NumberField F] [NumberField L] [Algebra F L]
    (ℓ : ℕ) (h : Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(ℓ : ℤ)})) :
    Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span {(ℓ : ℤ)}) := by
  intro P hP hlo
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 L) P ⊥
    (by
      rw [Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L))]
      exact bot_le)
  haveI : Q.LiesOver P := ⟨hQP.symm⟩
  haveI : Q.LiesOver (Ideal.span {(ℓ : ℤ)}) := Ideal.LiesOver.trans Q P _
  have := h Q hQ inferInstance
  exact Algebra.IsUnramifiedAt.of_liesOver ℤ P Q


open scoped TensorProduct in
theorem main {Ω : Type*} [Field Ω] [instA : Algebra ℚ Ω] [IsAlgClosed Ω]
    (q : ℕ) (hq : q.Prime) (d : ℕ) (hd : d ∣ q - 1) :
    ∃ F : IntermediateField ℚ Ω, FiniteDimensional ℚ F ∧ IsAbelianGalois ℚ F ∧
      Module.finrank ℚ F = d ∧
      (Ideal.span {(q : ℤ)}).ramificationIdxIn (𝓞 F) = d ∧
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ q → Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span {(ℓ : ℤ)})) ∧
      Nonempty (F →ₐ[ℚ] CyclotomicField q ℚ) := by
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap ℚ Ω).injective
  obtain rfl : instA = (DivisionRing.toRatAlgebra : Algebra ℚ Ω) := Subsingleton.elim _ _
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : NeZero q := ⟨hq.ne_zero⟩
  let L := CyclotomicField q ℚ
  haveI : IsCyclotomicExtension {q} ℚ L := CyclotomicField.isCyclotomicExtension q ℚ
  haveI : NumberField L := IsCyclotomicExtension.numberField {q} ℚ L
  haveI : IsGalois ℚ L := IsCyclotomicExtension.isGalois {q} ℚ L
  haveI : IsAbelianGalois ℚ L := IsCyclotomicExtension.isAbelianGalois {q} ℚ L
  let e : Gal(L/ℚ) ≃* (ZMod q)ˣ := IsCyclotomicExtension.Rat.galEquivZMod q L
  haveI hcyc : IsCyclic Gal(L/ℚ) := (MulEquiv.isCyclic e).mpr inferInstance
  have hLq : Module.finrank ℚ L = q - 1 := by
    rw [IsCyclotomicExtension.Rat.finrank q L, Nat.totient_prime hq]
  have hcard : Nat.card Gal(L/ℚ) = q - 1 := by rw [IsGalois.card_aut_eq_finrank, hLq]
  have hdpos : 0 < d := Nat.pos_of_ne_zero (by
    rintro rfl
    have := Nat.eq_zero_of_zero_dvd hd
    have := hq.two_le
    omega)
  obtain ⟨m, hm⟩ := hd
  have hmd : (q - 1) / d = m := by rw [hm]; exact Nat.mul_div_cancel_left m hdpos
  obtain ⟨H, hH⟩ := cyc_exists (G := Gal(L/ℚ)) m (by rw [hcard, hm]; exact Dvd.intro_left _ rfl)
  have hdvd : d ∣ q - 1 := ⟨m, hm⟩
  let F0 := IntermediateField.fixedField H
  have hF0 : Module.finrank ℚ F0 = d := by
    have h1 := IntermediateField.finrank_fixedField_eq_card H
    have h2 := Module.finrank_mul_finrank ℚ F0 L
    rw [h1, hH, hLq, hm] at h2
    have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm; have := hq.two_le; omega)
    exact Nat.eq_of_mul_eq_mul_right hm0 h2
  haveI : NumberField F0 := NumberField.of_module_finite ℚ F0
  haveI : IsAbelianGalois ℚ F0 := IsAbelianGalois.tower_bot ℚ F0 L
  let ψ : L →ₐ[ℚ] Ω := IsAlgClosed.lift
  let φ : F0 →ₐ[ℚ] Ω := ψ.comp F0.val
  let F : IntermediateField ℚ Ω := φ.fieldRange
  let eF : F0 ≃ₐ[ℚ] F := AlgEquiv.ofInjectiveField φ
  haveI : Module.Finite ℚ F := Module.Finite.equiv eF.toLinearEquiv
  haveI : NumberField F := NumberField.of_module_finite ℚ F
  haveI : IsAbelianGalois ℚ F := IsAbelianGalois.of_algHom eF.symm.toAlgHom
  have hF : Module.finrank ℚ F = d := by
    rw [← hF0]; exact (LinearEquiv.finrank_eq eF.toLinearEquiv).symm
  let ι : F →ₐ[ℚ] L := F0.val.comp eF.symm.toAlgHom
  letI : Algebra F L := ι.toRingHom.toAlgebra
  haveI : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
  refine ⟨F, inferInstance, inferInstance, hF, ram_aux q hq d hdvd F hF, ?_, ⟨ι⟩⟩
  intro ℓ hℓ hne
  have hcop : ¬ ℓ ∣ q := fun h => hne ((Nat.prime_dvd_prime_iff_eq hℓ hq).mp h)
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have hL : Algebra.IsUnramifiedIn (𝓞 L) (Ideal.span {(ℓ : ℤ)}) := by
    rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
    intro P _ hP
    rw [← Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(ℓ : ℤ)}) P Gal(L/ℚ)]
    have : ¬ ℓ ∣ q ^ 1 := by simpa using hcop
    exact IsCyclotomicExtension.Rat.ramificationIdxIn_eq_of_not_dvd ℓ L (m := q) hcop
  exact unr_sub (F := F) (L := L) ℓ hL

end X1N

theorem solution {Ω : Type*} [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω]
    (q : ℕ) (hq : q.Prime) (d : ℕ) (hd : d ∣ q - 1) :
    ∃ F : IntermediateField ℚ Ω, FiniteDimensional ℚ F ∧ IsAbelianGalois ℚ F ∧
      Module.finrank ℚ F = d ∧
      (Ideal.span {(q : ℤ)}).ramificationIdxIn (𝓞 F) = d ∧
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ q → Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span {(ℓ : ℤ)})) ∧
      Nonempty (F →ₐ[ℚ] CyclotomicField q ℚ) :=
  X1N.main q hq d hd
