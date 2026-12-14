-- Prove2me | solution 1 for TrDegJac.subclaim_4_8
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:40:58.639878+00:00
-- url     : https://prove2.me/submissions/fe889c26-61aa-41b0-bb83-4938df25b87e

import Mathlib
import Definitions.hex_2f.hex_ef.Def_TrDegJac_trDeg

set_option autoImplicit false

open TrDegJac

namespace P2M_c0c84151

universe u

open MvPolynomial

/-- coefficient of a `p`-th power in characteristic `p` -/
lemma coeff_pow_char {F : Type*} [Field F] {σ : Type*} (p : ℕ) [hp : Fact p.Prime] [CharP F p]
    (w : MvPolynomial σ F) (d : σ →₀ ℕ) :
    coeff (p • d) (w ^ p) = (coeff d w) ^ p := by
  rw [← map_frobenius_expand p, coeff_map, coeff_expand_smul p hp.out.ne_zero]
  rfl

/-- `p`-th powers of linearly independent polynomials are linearly independent
(characteristic `p`). -/
lemma linearIndependent_pow {F : Type*} [Field F] {σ ι : Type*} [Fintype ι] (p : ℕ)
    [hp : Fact p.Prime] [CharP F p]
    (v : ι → MvPolynomial σ F) (hv : LinearIndependent F v) :
    LinearIndependent F (fun i => v i ^ p) := by
  classical
  have hinj : LinearMap.ker (Fintype.linearCombination F v) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact linearIndependent_iff_injective_fintypeLinearCombination.1 hv
  obtain ⟨h, hh⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  have hhv : ∀ j, h (v j) = Pi.single j 1 := by
    intro j
    have := congrArg (fun φ => φ (Pi.single j 1)) hh
    simpa [Fintype.linearCombination_apply, Pi.single_apply] using this
  rw [Fintype.linearIndependent_iff]
  intro c hc i₀
  let ℓ : MvPolynomial σ F →ₗ[F] F := (LinearMap.proj i₀).comp h
  let S : Finset (σ →₀ ℕ) := Finset.univ.biUnion (fun i => (v i).support)
  have hℓ : ∀ w : MvPolynomial σ F, w.support ⊆ S →
      ℓ w = ∑ d ∈ S, coeff d w * ℓ (monomial d 1) := by
    intro w hw
    conv_lhs => rw [w.as_sum]
    rw [map_sum, Finset.sum_subset hw]
    · apply Finset.sum_congr rfl
      intro d _
      rw [← smul_eq_mul, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
    · intro d _ hd
      rw [MvPolynomial.notMem_support_iff.1 hd, monomial_zero, map_zero]
  have hcoef : ∀ d, ∑ i, c i * (coeff d (v i)) ^ p = 0 := by
    intro d
    have := congrArg (coeff (p • d)) hc
    simpa [coeff_sum, coeff_smul, coeff_pow_char] using this
  have key : ∑ i, c i * (ℓ (v i)) ^ p = 0 := by
    calc ∑ i, c i * (ℓ (v i)) ^ p
        = ∑ i, c i * (∑ d ∈ S, coeff d (v i) * ℓ (monomial d 1)) ^ p := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hℓ]
          intro d hd
          exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hd⟩
      _ = ∑ i, c i * ∑ d ∈ S, (coeff d (v i)) ^ p * (ℓ (monomial d 1)) ^ p := by
          apply Finset.sum_congr rfl
          intro i _
          rw [sum_pow_char]
          simp only [mul_pow]
      _ = ∑ d ∈ S, (ℓ (monomial d 1)) ^ p * ∑ i, c i * (coeff d (v i)) ^ p := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro d _
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = 0 := by simp [hcoef]
  have hℓv : ∀ i, ℓ (v i) = if i = i₀ then 1 else 0 := by
    intro i
    simp only [ℓ, LinearMap.comp_apply, LinearMap.proj_apply, hhv, Pi.single_apply]
    by_cases hi : i = i₀
    · subst hi; simp
    · simp [hi, Ne.symm hi]
  simp only [hℓv] at key
  rw [Finset.sum_eq_single i₀] at key
  · simpa [hp.out.ne_zero] using key
  · intro i _ hi
    simp [hi, hp.out.ne_zero]
  · intro h; exact absurd (Finset.mem_univ i₀) h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Adapted from Mathlib's `MvPolynomial.exists_mem_support_not_dvd_of_forall_totalDegree_le`
(there for a field `K`); here `K` is any domain. -/
theorem exists_not_dvd {k : Type*} [Field k] {ι : Type u} {K : Type*} [CommRing K] [IsDomain K]
    [Algebra k K] (p : ℕ) (hp : p.Prime)
    (H : ∀ (ι' : Type u) [Fintype ι'] (v : ι' → K), LinearIndependent k v →
      LinearIndependent k (v · ^ p))
    {a : ι → K} {F : MvPolynomial ι k}
    (HF : ∀ F' : MvPolynomial ι k, F' ≠ 0 → F'.aeval a = 0 → F.totalDegree ≤ F'.totalDegree)
    (hF0 : F ≠ 0) (hFa : F.aeval a = 0) :
    ∃ i, ∃ σ ∈ F.support, ¬ p ∣ σ i := by
  by_contra!
  have (σ) (hσ : σ ∈ F.support) : ∃ σ', σ = p • σ' := by
    choose σ' hσ' using (this · σ hσ)
    exact ⟨⟨σ.support, σ', by simp [hσ', hp.ne_zero]⟩, Finsupp.ext hσ'⟩
  choose! σ' hσ' using this
  have hσ'' (σ : F.support) : σ.1 = p • σ' σ := hσ' σ.1 σ.2
  classical
  have := mt (H F.support (fun s ↦ aeval a (monomial (σ' s) (1 : k)))) (by
    simp_rw [← map_pow, monomial_pow, ← hσ'', one_pow, not_linearIndependent_iff]
    refine ⟨.univ, (F.coeff ·), ?_, by simpa [MvPolynomial.eq_zero_iff] using! hF0⟩
    simp only [← map_smul, ← map_sum, Finset.univ_eq_attach, smul_eq_mul, mul_one]
    rw [F.support.sum_attach (fun i ↦ monomial i (F.coeff i)), support_sum_monomial_coeff, hFa])
  simp only [LinearIndependent, injective_iff_map_eq_zero, not_forall] at this
  obtain ⟨F', hF', hF'0⟩ := this
  let F'' : MvPolynomial ι k := .ofCoeff <| F'.mapDomain fun s ↦ σ' s.1
  have hF''0 : F'' ≠ 0 := ne_of_ne_of_eq (AddMonoidAlgebra.ofCoeff_eq_zero.ne.2 <|
    (Finsupp.mapDomain_injective fun s t h ↦ Subtype.ext
    (Finsupp.ext fun i ↦ by rw [hσ' _ s.2, hσ' _ t.2, h])).ne hF'0) (by simp)
  have hF'' : aeval a F'' = 0 := by
    have : (aeval a).toLinearMap ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv _).symm.toLinearMap ∘ₗ
      Finsupp.lmapDomain k k (fun s : F.support ↦ σ' s) =
        (Finsupp.linearCombination k fun s : F.support ↦ aeval a (monomial (σ' s) (1 : k))) := by
      ext v; simp [monomial]
    simp only [← hF', F'', ← this]; rfl
  suffices hpm : p * F''.totalDegree ≤ F.totalDegree by
    have hF''0' : F''.totalDegree ≠ 0 := by
      contrapose hF''0
      rw [totalDegree_eq_zero_iff_eq_C.mp hF''0, aeval_C, map_eq_zero] at hF''
      rw [totalDegree_eq_zero_iff_eq_C.mp hF''0, hF'', map_zero]
    replace this := hpm.trans ((HF F'' hF''0 hF'').trans_eq (one_mul _).symm)
    exact hp.one_lt.not_ge ((mul_le_mul_iff_of_pos_right hF''0'.bot_lt).mp this)
  rw [totalDegree, Finset.mul_sup₀, Finset.sup_le_iff]
  intro σ hσ
  obtain ⟨σ, hσ₂, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hσ)
  refine le_trans ?_ (Finset.le_sup σ.2)
  conv_rhs => rw [hσ' _ σ.2, Finsupp.sum_smul_index (fun _ ↦ rfl), ← Finsupp.mul_sum]

end P2M_c0c84151

open P2M_c0c84151 in
theorem solution {F : Type*} [Field F] {n s : ℕ} (f : Fin (s + 1) → MvPolynomial (Fin n) F)
    (hf : trDeg f = s) (A : MvPolynomial (Fin (s + 1)) F)
    (hA : RingHom.ker (MvPolynomial.aeval f) = Ideal.span {A}) :
    ∃ j, MvPolynomial.pderiv j A ≠ 0 := by
  classical
  -- `f` is not algebraically independent
  have hnot : ¬ AlgebraicIndependent F f := by
    intro hind
    have hmem : s + 1 ∈ {k : ℕ | ∃ S : Finset (Fin (s + 1)), S.card = k ∧
        AlgebraicIndependent F (fun i : S => f i)} := by
      refine ⟨Finset.univ, by simp, ?_⟩
      exact hind.comp (fun i : (Finset.univ : Finset (Fin (s + 1))) => (i : Fin (s + 1)))
        Subtype.val_injective
    have hbdd : BddAbove {k : ℕ | ∃ S : Finset (Fin (s + 1)), S.card = k ∧
        AlgebraicIndependent F (fun i : S => f i)} := by
      refine ⟨s + 1, ?_⟩
      rintro k ⟨S, rfl, -⟩
      simpa using S.card_le_univ
    have := le_csSup hbdd hmem
    unfold trDeg at hf
    omega
  have hA0 : A ≠ 0 := by
    intro h0
    apply hnot
    have hker : RingHom.ker (MvPolynomial.aeval (R := F) f) = ⊥ := by
      rw [hA, h0, Ideal.span_singleton_eq_bot.2 rfl]
    exact (RingHom.injective_iff_ker_eq_bot _).2 hker
  have hAf : MvPolynomial.aeval f A = 0 := by
    have : A ∈ RingHom.ker (MvPolynomial.aeval f) := by
      rw [hA]; exact Ideal.subset_span (Set.mem_singleton A)
    simpa using this
  have HF : ∀ G : MvPolynomial (Fin (s + 1)) F, G ≠ 0 → MvPolynomial.aeval f G = 0 →
      A.totalDegree ≤ G.totalDegree := by
    intro G hG hGf
    have : G ∈ Ideal.span {A} := by rw [← hA]; simpa using hGf
    obtain ⟨Q, rfl⟩ := Ideal.mem_span_singleton'.1 this |>.imp fun Q h => h.symm.trans (mul_comm _ _)
    have hQ : Q ≠ 0 := by rintro rfl; simp at hG
    rw [MvPolynomial.totalDegree_mul_of_isDomain hA0 hQ]
    omega
  by_contra hcon
  push Not at hcon
  have hcoeff : ∀ σ ∈ A.support, ∀ j, ((σ j : ℕ) : F) = 0 := by
    intro σ hσ j
    by_cases hj : σ j = 0
    · simp [hj]
    have h1 := MvPolynomial.coeff_pderiv (i := j) A (σ - Finsupp.single j 1)
    rw [hcon j, MvPolynomial.coeff_zero] at h1
    have h2 : σ - Finsupp.single j 1 + Finsupp.single j 1 = σ := by
      ext i
      by_cases hij : i = j
      · subst hij; simp; omega
      · simp [Finsupp.single_apply, Ne.symm hij]
    have h3 : (((σ - Finsupp.single j 1 : Fin (s + 1) →₀ ℕ) j : ℕ) : F) + 1 = (σ j : F) := by
      have : (σ - Finsupp.single j 1 : Fin (s + 1) →₀ ℕ) j + 1 = σ j := by simp; omega
      rw [← this, Nat.cast_add, Nat.cast_one]
    rw [h2, h3] at h1
    rcases mul_eq_zero.1 h1.symm with h | h
    · exact absurd h (MvPolynomial.mem_support_iff.1 hσ)
    · exact h
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | hp
  · haveI : Fact (ringChar F).Prime := ⟨hp⟩
    obtain ⟨i, σ, hσ, hndvd⟩ := exists_not_dvd (k := F) (K := MvPolynomial (Fin n) F)
      (ringChar F) hp (fun ι' _ v hv => linearIndependent_pow (ringChar F) v hv) HF hA0 hAf
    have := hcoeff σ hσ i
    rw [CharP.cast_eq_zero_iff F (ringChar F)] at this
    exact hndvd this
  · haveI : CharZero F := charZero_of_inj_zero (fun n hn => by
      have := (CharP.cast_eq_zero_iff F (ringChar F) n).1 hn
      rw [hp] at this
      exact Nat.eq_zero_of_zero_dvd this)
    have hsupp : ∀ σ ∈ A.support, σ = 0 := by
      intro σ hσ
      ext j
      exact_mod_cast hcoeff σ hσ j
    have hdeg : A.totalDegree = 0 := by
      apply Nat.eq_zero_of_le_zero
      rw [MvPolynomial.totalDegree]
      apply Finset.sup_le
      intro σ hσ
      simp [hsupp σ hσ]
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdeg
    rw [hdeg, MvPolynomial.aeval_C, map_eq_zero] at hAf
    apply hA0
    rw [hdeg, hAf, map_zero]
