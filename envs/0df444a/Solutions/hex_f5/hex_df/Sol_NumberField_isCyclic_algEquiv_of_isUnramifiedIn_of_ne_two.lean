-- Prove2me | solution 1 for NumberField.isCyclic_algEquiv_of_isUnramifiedIn_of_ne_two
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T02:17:02.838352+00:00
-- url     : https://prove2.me/submissions/bbdb770e-bc42-434f-884f-f191cfa086f5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_86.hex_98.Thm_NumberField_exists_algHom_cyclotomicField_sq_of_finrank_eq_prime_of_isUnramifiedIn
set_option autoImplicit false
open NumberField Subgroup

theorem solution
    (K : Type*) [Field K] [NumberField K] [IsAbelianGalois ℚ K] (p k : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) (hK : Module.finrank ℚ K = p ^ k)
    (hunr : ∀ ℓ : ℕ, ℓ.Prime → ℓ ≠ p → Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(ℓ : ℤ)})) :
    IsCyclic (K ≃ₐ[ℚ] K) := by
  have grp_aux : ∀ (G : Type u_1) [CommGroup G] [Finite G], Nat.card G = p ^ k → ¬ IsCyclic G →
      ∃ M1 M2 : Subgroup G, M1 ≠ M2 ∧ M1.index = p ∧ M2.index = p := by
    intro G _ _ hG h
    have hidx : ∀ M : Subgroup G, IsCoatom M → M.index = p := by
      intro M hM
      have hQ : IsSimpleGroup (G ⧸ M) := by
        have : Nontrivial (G ⧸ M) := by
          obtain ⟨g, hg⟩ : ∃ g, g ∉ M := by
            by_contra hh; push Not at hh; exact hM.1 (eq_top_iff.mpr fun x _ => hh x)
          refine ⟨⟨(g : G ⧸ M), 1, fun e => hg ?_⟩⟩
          exact (QuotientGroup.eq_one_iff g).mp e
        refine ⟨fun N hN => ?_⟩
        have hc : M ≤ N.comap (QuotientGroup.mk' M) := by
          intro x hx
          have : QuotientGroup.mk' M x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
          simp only [mem_comap, this]
          exact N.one_mem
        have e1 := Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective M) N
        rcases hM.le_iff.mp hc with h1 | h1
        · right
          have : N = map (QuotientGroup.mk' M) ⊤ := e1.symm.trans (congrArg _ h1)
          rw [this]; exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective M)
        · left
          have : N = map (QuotientGroup.mk' M) M := e1.symm.trans (congrArg _ h1)
          rw [this]; exact QuotientGroup.map_mk'_self M
      have hpr : (Nat.card (G ⧸ M)).Prime := (CommGroup.is_simple_iff_prime_card.mp hQ)
      have hd : M.index ∣ p ^ k := hG ▸ M.index_dvd_card
      have h2 : M.index = Nat.card (G ⧸ M) := rfl
      rw [h2] at hd ⊢
      exact (Nat.prime_dvd_prime_iff_eq hpr hp).mp (hpr.dvd_of_dvd_pow hd)
    by_contra hne
    push Not at hne
    have hex : ∀ g : G, ∃ M : Subgroup G, IsCoatom M ∧ zpowers g ≤ M := by
      intro g
      have : zpowers g ≠ ⊤ := fun e => h ((isCyclic_iff_exists_zpowers_eq_top).mpr ⟨g, e⟩)
      obtain ⟨M, hM, hle⟩ := (eq_top_or_exists_le_coatom (zpowers g)).resolve_left this
      exact ⟨M, hM, hle⟩
    obtain ⟨M0, hM0, -⟩ := hex 1
    apply hM0.1
    rw [eq_top_iff]
    intro g _
    obtain ⟨M, hM, hle⟩ := hex g
    have : M = M0 := by
      by_contra hh; exact hne M M0 hh (hidx M hM) (hidx M0 hM0)
    rw [← this]
    exact hle (mem_zpowers g)
  have cyc_sub_eq : ∀ (Γ : Type) [Group Γ] [Finite Γ] [IsCyclic Γ] (m : ℕ) (hm : 0 < m)
      (H1 H2 : Subgroup Γ), Nat.card H1 = m → Nat.card H2 = m → H1 = H2 := by
    intro Γ _ _ _ m hm H1 H2 h1 h2
    classical
    have : Fintype Γ := Fintype.ofFinite _
    have hS := IsCyclic.card_pow_eq_one_le (α := Γ) hm
    set S : Finset Γ := Finset.univ.filter fun a : Γ => a ^ m = 1
    have key : ∀ H : Subgroup Γ, Nat.card H = m → (H : Set Γ) = (S : Set Γ) := by
      intro H hH
      have hsub : (H : Set Γ) ⊆ (S : Set Γ) := by
        intro x hx
        simp only [S, Finset.coe_filter, Finset.mem_univ, true_and]
        have := orderOf_dvd_natCard (⟨x, hx⟩ : H)
        rw [hH, Subgroup.orderOf_mk] at this
        exact orderOf_dvd_iff_pow_eq_one.mp this
      apply Set.eq_of_subset_of_ncard_le hsub
      · rw [Set.ncard_coe_finset]
        have : Set.ncard (H : Set Γ) = Nat.card H := by rw [← Nat.card_coe_set_eq]; rfl
        omega
    exact SetLike.coe_injective ((key _ h1).trans (key _ h2).symm)
  have cyc_uniq : ∀ (C : Type) [Field C] [Algebra ℚ C] [IsCyclotomicExtension {p ^ 2} ℚ C]
      (E1 E2 : IntermediateField ℚ C), Module.finrank ℚ E1 = p → Module.finrank ℚ E2 = p →
      E1 = E2 := by
    intro C _ _ _ E1 E2 h1 h2
    have := Fact.mk hp
    have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
    have hirr := Polynomial.cyclotomic.irreducible_rat (n := p ^ 2) (NeZero.pos _)
    have : FiniteDimensional ℚ C := IsCyclotomicExtension.finiteDimensional {p ^ 2} ℚ C
    have : IsGalois ℚ C := IsCyclotomicExtension.isGalois {p ^ 2} ℚ C
    have hcyc : IsCyclic (C ≃ₐ[ℚ] C) := by
      have := ZMod.isCyclic_units_of_prime_pow p hp hp2 2
      exact isCyclic_of_surjective (IsCyclotomicExtension.autEquivPow C hirr).symm
        (IsCyclotomicExtension.autEquivPow C hirr).symm.surjective
    have hrank : Module.finrank ℚ C = p * (p - 1) := by
      rw [IsCyclotomicExtension.finrank C hirr, Nat.totient_prime_pow hp (by norm_num)]
      simp [pow_one]
    have hp0 : 0 < p := hp.pos
    have hcard : ∀ E : IntermediateField ℚ C, Module.finrank ℚ E = p →
        Nat.card (E.fixingSubgroup) = p - 1 := by
      intro E hE
      rw [IsGalois.card_fixingSubgroup_eq_finrank]
      have := Module.finrank_mul_finrank ℚ E C
      rw [hE, hrank] at this
      exact (Nat.eq_of_mul_eq_mul_left hp0 this)
    have hp1 : 0 < p - 1 := by have := hp.two_le; omega
    have heq : E1.fixingSubgroup = E2.fixingSubgroup :=
      cyc_sub_eq _ (p - 1) hp1 _ _ (hcard E1 h1) (hcard E2 h2)
    have e1 := IsGalois.fixedField_fixingSubgroup E1
    have e2 := IsGalois.fixedField_fixingSubgroup E2
    rw [← e1, ← e2, heq]
  have unr_sub : ∀ (F : IntermediateField ℚ K) (ℓ : ℕ),
      Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(ℓ : ℤ)}) → ℓ ≠ 0 →
      Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span {(ℓ : ℤ)}) := by
    intro F ℓ h hℓ
    intro P hP hlo
    have hPne : P ≠ ⊥ := by
      intro hb
      subst hb
      have h1 : (ℓ : ℤ) ∈ Ideal.span {(ℓ : ℤ)} := Ideal.mem_span_singleton_self _
      rw [hlo.over] at h1
      simp only [Ideal.under, Ideal.mem_comap, Ideal.mem_bot, eq_intCast, Int.cast_natCast] at h1
      exact hℓ (by exact_mod_cast h1)
    obtain ⟨Q, -, hQp, hQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 K) P ⊥
      (by
        rw [Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _)]
        exact bot_le)
    have hQlo : Q.LiesOver P := ⟨hQ.symm⟩
    have hQlo2 : Q.LiesOver (Ideal.span {(ℓ : ℤ)}) := Ideal.LiesOver.trans Q P _
    have := h Q hQp hQlo2
    exact Algebra.IsUnramifiedAt.of_liesOver ℤ P Q
  have le_of_emb : ∀ (A B : IntermediateField ℚ K) [Normal ℚ A]
      (φA : A →ₐ[ℚ] CyclotomicField (p ^ 2) ℚ) (φB : B →ₐ[ℚ] CyclotomicField (p ^ 2) ℚ),
      φA.fieldRange = φB.fieldRange → A ≤ B := by
    intro A B _ φA φB hE
    let e : A ≃ₐ[ℚ] B :=
      (AlgEquiv.ofInjectiveField φA).trans ((IntermediateField.equivOfEq hE).trans
        (AlgEquiv.ofInjectiveField φB).symm)
    have hr : (B.val.comp e.toAlgHom).fieldRange = A := AlgHom.fieldRange_of_normal _
    rw [← hr]
    rintro x ⟨a, rfl⟩
    exact (e a).2
  by_contra hnc
  have hfd : FiniteDimensional ℚ K := inferInstance
  let _ : CommGroup (K ≃ₐ[ℚ] K) :=
    { (inferInstance : Group (K ≃ₐ[ℚ] K)) with
      mul_comm := fun a b => IsMulCommutative.is_comm.comm a b }
  have hcard : Nat.card (K ≃ₐ[ℚ] K) = p ^ k := by
    rw [IsGalois.card_aut_eq_finrank ℚ K, hK]
  obtain ⟨M1, M2, hne, hi1, hi2⟩ := grp_aux (K ≃ₐ[ℚ] K) hcard hnc
  have hp0 : 0 < p := hp.pos
  have per : ∀ M : Subgroup (K ≃ₐ[ℚ] K), M.index = p →
      Module.finrank ℚ (IntermediateField.fixedField M) = p ∧
      Nonempty ((IntermediateField.fixedField M) →ₐ[ℚ] CyclotomicField (p ^ 2) ℚ) := by
    intro M hM
    have hfix : IntermediateField.fixingSubgroup (IntermediateField.fixedField M) = M :=
      IntermediateField.fixingSubgroup_fixedField M
    have h1 : Nat.card M = Module.finrank (IntermediateField.fixedField M) K := by
      rw [← IsGalois.card_fixingSubgroup_eq_finrank, hfix]
    have h2 := Module.finrank_mul_finrank ℚ (IntermediateField.fixedField M) K
    have h3 := M.card_mul_index
    rw [hcard, hM] at h3
    have hMpos : 0 < Nat.card M := Nat.card_pos
    have hd : Module.finrank ℚ (IntermediateField.fixedField M) = p := by
      rw [← h1, hK, ← h3] at h2
      exact Nat.eq_of_mul_eq_mul_right hMpos (by rw [h2, mul_comm])
    refine ⟨hd, ?_⟩
    have : IsAbelianGalois ℚ (IntermediateField.fixedField M) := IsAbelianGalois.tower_bot ℚ _ K
    exact NumberField.exists_algHom_cyclotomicField_sq_of_finrank_eq_prime_of_isUnramifiedIn
      (IntermediateField.fixedField M) p hp hp2 hd
      (fun ℓ hℓ hℓp => unr_sub _ ℓ (hunr ℓ hℓ hℓp) hℓ.ne_zero)
  obtain ⟨hd1, ⟨φ1⟩⟩ := per M1 hi1
  obtain ⟨hd2, ⟨φ2⟩⟩ := per M2 hi2
  have hCyc : IsCyclotomicExtension {p ^ 2} ℚ (CyclotomicField (p ^ 2) ℚ) := by
    have h : (DivisionRing.toRatAlgebra : Algebra ℚ (CyclotomicField (p ^ 2) ℚ)) =
        CyclotomicField.algebra (p ^ 2) ℚ := Subsingleton.elim _ _
    rw [h]; infer_instance
  have hr1 : Module.finrank ℚ φ1.fieldRange = p := by
    exact (AlgEquiv.ofInjectiveField φ1).toLinearEquiv.finrank_eq.symm.trans hd1
  have hr2 : Module.finrank ℚ φ2.fieldRange = p := by
    exact (AlgEquiv.ofInjectiveField φ2).toLinearEquiv.finrank_eq.symm.trans hd2
  have hE := cyc_uniq (CyclotomicField (p ^ 2) ℚ) _ _ hr1 hr2
  have n1 : Normal ℚ (IntermediateField.fixedField M1) :=
    (IsAbelianGalois.tower_bot ℚ (IntermediateField.fixedField M1) K).toIsGalois.to_normal
  have n2 : Normal ℚ (IntermediateField.fixedField M2) :=
    (IsAbelianGalois.tower_bot ℚ (IntermediateField.fixedField M2) K).toIsGalois.to_normal
  have hl1 := le_of_emb _ _ φ1 φ2 hE
  have hl2 := le_of_emb _ _ φ2 φ1 hE.symm
  have hK12 := le_antisymm hl1 hl2
  apply hne
  rw [← IntermediateField.fixingSubgroup_fixedField M1, ← IntermediateField.fixingSubgroup_fixedField M2,
    hK12]
