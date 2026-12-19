-- Prove2me | solution 1 for RennerSymIndep.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-18T16:09:32.30014+00:00
-- url     : https://prove2.me/submissions/41c0a8bb-fb37-43a1-8f4e-fbb196f15102

import Mathlib
import Definitions.hex_6d.hex_ee.Def_RennerSymIndep_SymSubspace
import Definitions.hex_d2.hex_8c.Def_RennerSymIndep_TypeClasses

set_option autoImplicit false

open scoped Matrix ComplexOrder
open RennerSymIndep

private def prodVec {I : Type*} [Fintype I] {d n : ℕ}
    (ω : Fin d → EuclideanSpace ℂ I) (b : Fin n → Fin d) :
    EuclideanSpace ℂ (Fin n → I) :=
  WithLp.toLp 2 fun x => ∏ i : Fin n, ω (b i) (x i)

private lemma inner_prodVec {I : Type*} [Fintype I] [DecidableEq I] {d n : ℕ}
    (ω : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ I)) (b c : Fin n → Fin d) :
    @inner ℂ _ _ (prodVec ⇑ω b) (prodVec ⇑ω c) = if b = c then 1 else 0 := by
  have h1 : @inner ℂ _ _ (prodVec ⇑ω b) (prodVec ⇑ω c) =
      ∑ x : Fin n → I, ∏ i : Fin n, star ((ω (b i)).ofLp (x i)) * (ω (c i)).ofLp (x i) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, prodVec, Pi.star_apply,
      star_prod]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_comm]
  rw [h1]
  have hprod : (∏ i : Fin n, ∑ y : I, star ((ω (b i)).ofLp y) * (ω (c i)).ofLp y) =
      ∑ x : Fin n → I, ∏ i : Fin n, star ((ω (b i)).ofLp (x i)) * (ω (c i)).ofLp (x i) :=
    Fintype.prod_sum (fun i y => star ((ω (b i)).ofLp y) * (ω (c i)).ofLp y)
  rw [← hprod]
  have h2 : ∀ i : Fin n,
      ∑ y : I, star ((ω (b i)).ofLp y) * (ω (c i)).ofLp y = if b i = c i then 1 else 0 := by
    intro i
    have hi : ∑ y : I, star ((ω (b i)).ofLp y) * (ω (c i)).ofLp y =
        @inner ℂ _ _ (ω (b i)) (ω (c i)) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [hi, orthonormal_iff_ite.mp ω.orthonormal]
  simp_rw [h2]
  by_cases hbc : b = c
  · subst hbc
    simp
  · rw [if_neg hbc]
    have hex : ∃ i : Fin n, b i ≠ c i := by
      by_contra hall
      push_neg at hall
      exact hbc (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)

private lemma orthonormal_prodVec {I : Type*} [Fintype I] [DecidableEq I] {d n : ℕ}
    (ω : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ I)) :
    Orthonormal ℂ (prodVec (n := n) ⇑ω) := by
  rw [orthonormal_iff_ite]
  exact inner_prodVec ω

private lemma permLin_prodVec {I : Type*} [Fintype I] [DecidableEq I] {d n : ℕ}
    (ω : Fin d → EuclideanSpace ℂ I) (π : Equiv.Perm (Fin n)) (b : Fin n → Fin d) :
    permLin π (prodVec ω b) = prodVec ω (b ∘ ⇑π⁻¹) := by
  apply WithLp.ofLp_injective 2
  ext x
  simp only [permLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, permMatrix,
    prodVec, Function.comp_apply]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hcomp := Equiv.prod_comp π (fun i => (ω (b (π⁻¹ i))).ofLp (x i))
  rw [← hcomp]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

private def typeOf {d n : ℕ} (b : Fin n → Fin d) : TypeClass d n :=
  ⟨fun c => (Finset.univ.filter fun i => b i = c).card, by
    have h := Finset.card_eq_sum_card_fiberwise (f := b) (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin d))) (fun _ _ => Finset.mem_univ _)
    simpa [Finset.card_univ, Fintype.card_fin] using h.symm⟩

private lemma mem_typeSet_iff {d n : ℕ} (b : Fin n → Fin d) (lam : TypeClass d n) :
    b ∈ typeSet lam ↔ typeOf b = lam := by
  simp only [typeSet, Finset.mem_filter, Finset.mem_univ, true_and, typeOf]
  constructor
  · intro h
    apply Subtype.ext
    funext c
    exact h c
  · intro h c
    exact congr_fun (congr_arg Subtype.val h) c

private lemma typeSet_nonempty {d n : ℕ} (lam : TypeClass d n) :
    (typeSet lam).Nonempty := by
  have hcard : Fintype.card (Fin n) = Fintype.card (Σ c : Fin d, Fin (lam.1 c)) := by
    simp [Fintype.card_sigma, lam.2]
  let e : Fin n ≃ Σ c : Fin d, Fin (lam.1 c) := Fintype.equivOfCardEq hcard
  let b : Fin n → Fin d := fun i => (e i).1
  refine ⟨b, ?_⟩
  simp only [typeSet, Finset.mem_filter, Finset.mem_univ, true_and]
  intro c
  symm
  have hfin : lam.1 c = (Finset.univ : Finset (Fin (lam.1 c))).card := by simp
  rw [hfin]
  refine Finset.card_bij (fun (k : Fin (lam.1 c)) _ => e.symm ⟨c, k⟩) ?_ ?_ ?_
  · intro k _
    simp [b]
  · intro k₁ _ k₂ _ h
    have h1 := e.symm.injective h
    exact eq_of_heq (Sigma.mk.inj h1).2
  · intro i hi
    have hbi : (e i).1 = c := (Finset.mem_filter.mp hi).2
    cases he : e i with
    | mk a k =>
      have hac : a = c := by simpa [he] using hbi
      subst hac
      refine ⟨k, Finset.mem_univ k, ?_⟩
      rw [← he, Equiv.symm_apply_apply]

private lemma exists_perm_of_mem_typeSet {d n : ℕ} {lam : TypeClass d n}
    {b₁ b₂ : Fin n → Fin d} (h₁ : b₁ ∈ typeSet lam) (h₂ : b₂ ∈ typeSet lam) :
    ∃ π : Equiv.Perm (Fin n), b₂ = b₁ ∘ ⇑π := by
  have hcard : ∀ c : Fin d,
      Fintype.card {i : Fin n // b₂ i = c} = Fintype.card {i : Fin n // b₁ i = c} := by
    intro c
    simp only [Fintype.card_subtype]
    have hc1 := (Finset.mem_filter.mp h₁).2 c
    have hc2 := (Finset.mem_filter.mp h₂).2 c
    rw [hc1, hc2]
  let f : ∀ c : Fin d, {i : Fin n // b₂ i = c} ≃ {i : Fin n // b₁ i = c} :=
    fun c => Fintype.equivOfCardEq (hcard c)
  let π : Equiv.Perm (Fin n) :=
    (Equiv.sigmaFiberEquiv b₂).symm.trans ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv b₁))
  refine ⟨π, ?_⟩
  funext i
  change b₂ i = b₁ (f (b₂ i) ⟨i, rfl⟩).1
  exact (f (b₂ i) ⟨i, rfl⟩).2.symm

private lemma typeVector_eq_smul_sum {I : Type*} [Fintype I] {d n : ℕ}
    (ω : Fin d → EuclideanSpace ℂ I) (lam : TypeClass d n) :
    typeVector ω lam =
      ((Real.sqrt (1 / ((typeSet lam).card : ℝ)) : ℝ) : ℂ) •
        ∑ b ∈ typeSet lam, prodVec ω b := by
  apply WithLp.ofLp_injective 2
  ext x
  simp [typeVector, prodVec, Finset.sum_apply]

private lemma sum_choose_add (d : ℕ) :
    ∀ n : ℕ, ∑ m ∈ Finset.range (n + 1), (m + d).choose m = (n + d + 1).choose n := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have h2 : k + 1 + d = k + d + 1 := by omega
    rw [h2]
    exact (Nat.choose_succ_succ (k + d + 1) k).symm

private lemma card_typeClass :
    ∀ d n : ℕ, Fintype.card (TypeClass d n) = (n + d - 1).choose n := by
  intro d
  induction d with
  | zero =>
    intro n
    cases n with
    | zero =>
      have huniq : Fintype.card (TypeClass 0 0) = 1 := by
        rw [Fintype.card_eq_one_iff]
        refine ⟨⟨Fin.elim0, by simp⟩, fun x => ?_⟩
        apply Subtype.ext
        ext i
        exact Fin.elim0 i
      simpa using huniq
    | succ k =>
      have hemp : IsEmpty (TypeClass 0 (k + 1)) :=
        ⟨fun x => by
          have h := x.2
          simp at h⟩
      rw [Fintype.card_eq_zero]
      have hlt : k + 1 + 0 - 1 < k + 1 := by omega
      exact (Nat.choose_eq_zero_of_lt hlt).symm
  | succ d ih =>
    cases d with
    | zero =>
      intro n
      have huniq : Fintype.card (TypeClass 1 n) = 1 := by
        rw [Fintype.card_eq_one_iff]
        refine ⟨⟨fun _ => n, by simp⟩, fun x => ?_⟩
        apply Subtype.ext
        ext i
        fin_cases i
        simpa using x.2
      simp [huniq]
    | succ d' =>
      intro n
      let e : TypeClass (d' + 2) n ≃ Σ m : Fin (n + 1), TypeClass (d' + 1) m.1 :=
        { toFun := fun lam =>
            ⟨⟨∑ i : Fin (d' + 1), lam.1 i.succ, by
              have hsum : lam.1 0 + ∑ i : Fin (d' + 1), lam.1 i.succ = n := by
                simpa [Fin.sum_univ_succ] using lam.2
              omega⟩,
             ⟨fun i => lam.1 i.succ, rfl⟩⟩
          invFun := fun ⟨m, lam'⟩ =>
            ⟨Fin.cons (n - m.1) lam'.1, by
              rw [Fin.sum_univ_succ, Fin.cons_zero]
              simp only [Fin.cons_succ]
              rw [lam'.2]
              omega⟩
          left_inv := fun lam => by
            apply Subtype.ext
            funext i
            refine Fin.cases ?_ (fun j => by simp) i
            simp only [Fin.cons_zero]
            have hsum : lam.1 0 + ∑ j : Fin (d' + 1), lam.1 j.succ = n := by
              simpa [Fin.sum_univ_succ] using lam.2
            omega
          right_inv := fun ⟨⟨m, hm⟩, ⟨f, hf⟩⟩ => by
            dsimp only at hf ⊢
            subst hf
            rfl }
      rw [Fintype.card_congr e, Fintype.card_sigma]
      simp_rw [ih]
      have hsum : ∑ m : Fin (n + 1), (m.1 + (d' + 1) - 1).choose m.1 =
          ∑ m ∈ Finset.range (n + 1), (m + d').choose m := by
        rw [← Fin.sum_univ_eq_sum_range (fun m => (m + d').choose m) (n + 1)]
        refine Finset.sum_congr rfl fun m _ => ?_
        congr 1
      rw [hsum, sum_choose_add d' n]
      congr 1

theorem solution {I : Type*} [Fintype I] [DecidableEq I]
    (ω : OrthonormalBasis (Fin (Fintype.card I)) ℂ (EuclideanSpace ℂ I)) (n : ℕ) :
    Orthonormal ℂ (typeVector (n := n) ⇑ω) ∧
      Submodule.span ℂ (Set.range (typeVector (n := n) ⇑ω)) = symSubspace I n ∧
      Module.finrank ℂ (symSubspace I n) = Fintype.card (TypeClass (Fintype.card I) n) ∧
      Fintype.card (TypeClass (Fintype.card I) n) = (n + Fintype.card I - 1).choose n := by
  classical
  let d := Fintype.card I
  have horth : Orthonormal ℂ (typeVector (n := n) ⇑ω) := by
    rw [orthonormal_iff_ite]
    intro lam₁ lam₂
    rw [typeVector_eq_smul_sum, typeVector_eq_smul_sum, inner_smul_left, inner_smul_right,
      sum_inner]
    simp only [inner_sum, inner_prodVec, Complex.conj_ofReal]
    by_cases hlam : lam₁ = lam₂
    · subst hlam
      rw [if_pos rfl]
      have hpos : (0 : ℝ) < ((typeSet lam₁).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr (typeSet_nonempty lam₁))
      have hne : ((typeSet lam₁).card : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (typeSet_nonempty lam₁)).ne'
      have hsum : ∑ x ∈ typeSet lam₁, ∑ y ∈ typeSet lam₁, (if x = y then (1 : ℂ) else 0) =
          ((typeSet lam₁).card : ℂ) := by
        simp [Finset.sum_ite_eq]
      rw [hsum, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      push_cast
      field_simp [hne]
    · rw [if_neg hlam]
      have hsum : ∑ x ∈ typeSet lam₁, ∑ y ∈ typeSet lam₂, (if x = y then (1 : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
        have hxy : x ≠ y := by
          intro h
          subst h
          exact hlam (((mem_typeSet_iff x lam₁).mp hx).symm.trans ((mem_typeSet_iff x lam₂).mp hy))
        exact if_neg hxy
      rw [hsum, mul_zero, mul_zero]
  have hspan : Submodule.span ℂ (Set.range (typeVector (n := n) ⇑ω)) = symSubspace I n := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨lam, rfl⟩
      simp only [SetLike.mem_coe, symSubspace, Submodule.mem_iInf, LinearMap.mem_eqLocus,
        LinearMap.id_apply]
      intro π
      rw [typeVector_eq_smul_sum, map_smul, map_sum]
      congr 1
      simp_rw [permLin_prodVec]
      refine Finset.sum_bij (fun b _ => b ∘ ⇑π⁻¹) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro b hb
        simp only [typeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        intro c
        rw [← hb c]
        have heq : {i : Fin n // b (π⁻¹ i) = c} ≃ {i : Fin n // b i = c} :=
          { toFun := fun i => ⟨π⁻¹ i.1, i.2⟩
            invFun := fun i => ⟨π i.1, by simpa using i.2⟩
            left_inv := fun i => by apply Subtype.ext; simp
            right_inv := fun i => by apply Subtype.ext; simp }
        simpa [Fintype.card_subtype] using Fintype.card_congr heq
      · intro b₁ _ b₂ _ h
        funext i
        have := congr_fun h (π i)
        simpa using this
      · intro b hb
        refine ⟨b ∘ ⇑π, ?_, by funext i; simp⟩
        simp only [typeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        intro c
        rw [← hb c]
        have heq : {i : Fin n // b (π i) = c} ≃ {i : Fin n // b i = c} :=
          { toFun := fun i => ⟨π i.1, i.2⟩
            invFun := fun i => ⟨π⁻¹ i.1, by simpa using i.2⟩
            left_inv := fun i => by apply Subtype.ext; simp
            right_inv := fun i => by apply Subtype.ext; simp }
        simpa [Fintype.card_subtype] using Fintype.card_congr heq
    · intro Ψ hΨ
      by_cases hne : Nonempty (Fin n → Fin d)
      · have hcard_prod : Fintype.card (Fin n → Fin d) =
            Module.finrank ℂ (EuclideanSpace ℂ (Fin n → I)) := by
          simp [d, finrank_euclideanSpace]
        let bProd : OrthonormalBasis (Fin n → Fin d) ℂ (EuclideanSpace ℂ (Fin n → I)) :=
          (basisOfLinearIndependentOfCardEqFinrank (orthonormal_prodVec ω).linearIndependent
            hcard_prod).toOrthonormalBasis
            (by simpa [coe_basisOfLinearIndependentOfCardEqFinrank] using orthonormal_prodVec ω)
        have hbProd : ∀ b, bProd b = prodVec ⇑ω b := by
          intro b
          simp [bProd]
        have hcoeff_perm : ∀ (π : Equiv.Perm (Fin n)) (b : Fin n → Fin d),
            @inner ℂ _ _ (prodVec ⇑ω (b ∘ ⇑π)) Ψ = @inner ℂ _ _ (prodVec ⇑ω b) Ψ := by
          intro π b
          have hΨπ : permLin π⁻¹ Ψ = Ψ := by
            simp only [symSubspace, Submodule.mem_iInf, LinearMap.mem_eqLocus,
              LinearMap.id_apply] at hΨ
            exact hΨ π⁻¹
          have h1 : @inner ℂ _ _ (prodVec ⇑ω (b ∘ ⇑π)) Ψ =
              @inner ℂ _ _ (permLin π⁻¹ (prodVec ⇑ω b)) (permLin π⁻¹ Ψ) := by
            rw [permLin_prodVec, inv_inv, hΨπ]
          rw [h1]
          simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, permLin,
            Matrix.toLpLin_apply, Matrix.mulVec, permMatrix, Pi.star_apply]
          simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          exact Equiv.sum_comp (Equiv.arrowCongr π (Equiv.refl I))
            (fun x => Ψ.ofLp x * star ((prodVec ⇑ω b).ofLp x))
        have hdecomp : Ψ = ∑ b : Fin n → Fin d, @inner ℂ _ _ (prodVec ⇑ω b) Ψ • prodVec ⇑ω b := by
          have h := (bProd.sum_repr' Ψ).symm
          simpa [hbProd] using h
        rw [hdecomp]
        have hgroup : ∑ b : Fin n → Fin d, @inner ℂ _ _ (prodVec ⇑ω b) Ψ • prodVec ⇑ω b =
            ∑ lam : TypeClass d n,
              ∑ b ∈ typeSet lam, @inner ℂ _ _ (prodVec ⇑ω b) Ψ • prodVec ⇑ω b := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := typeOf) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun lam _ => ?_
          congr 1
          ext b
          simp [mem_typeSet_iff]
        rw [hgroup]
        refine Submodule.sum_mem _ fun lam _ => ?_
        obtain ⟨b₀, hb₀⟩ := typeSet_nonempty lam
        have hconst : ∑ b ∈ typeSet lam, @inner ℂ _ _ (prodVec ⇑ω b) Ψ • prodVec ⇑ω b =
            @inner ℂ _ _ (prodVec ⇑ω b₀) Ψ • ∑ b ∈ typeSet lam, prodVec ⇑ω b := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun b hb => ?_
          obtain ⟨π, rfl⟩ := exists_perm_of_mem_typeSet hb₀ hb
          rw [hcoeff_perm π b₀]
        rw [hconst]
        have hpos : (0 : ℝ) < ((typeSet lam).card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr (typeSet_nonempty lam))
        have hsqrt_pos : 0 < Real.sqrt (1 / ((typeSet lam).card : ℝ)) :=
          Real.sqrt_pos.mpr (div_pos one_pos hpos)
        have hsqrt_ne : ((Real.sqrt (1 / ((typeSet lam).card : ℝ)) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
        have hsum_eq : ∑ b ∈ typeSet lam, prodVec ⇑ω b =
            ((Real.sqrt (1 / ((typeSet lam).card : ℝ)) : ℝ) : ℂ)⁻¹ • typeVector ⇑ω lam := by
          rw [typeVector_eq_smul_sum, smul_smul, inv_mul_cancel₀ hsqrt_ne, one_smul]
        rw [hsum_eq, smul_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨lam, rfl⟩)
      · have hemp : IsEmpty (Fin n → I) := by
          have hcard : Fintype.card (Fin n → I) = Fintype.card (Fin n → Fin d) := by
            simp [d]
          have h0 : Fintype.card (Fin n → Fin d) = 0 :=
            @Fintype.card_eq_zero _ _ (not_nonempty_iff.mp hne)
          rw [h0] at hcard
          exact Fintype.card_eq_zero_iff.mp hcard
        have hΨ0 : Ψ = 0 := by
          apply WithLp.ofLp_injective 2
          ext x
          exact hemp.elim x
        rw [hΨ0]
        exact Submodule.zero_mem _
  have hdim : Module.finrank ℂ (symSubspace I n) = Fintype.card (TypeClass d n) := by
    rw [← hspan]
    exact finrank_span_eq_card horth.linearIndependent
  exact ⟨horth, hspan, hdim, card_typeClass d n⟩
