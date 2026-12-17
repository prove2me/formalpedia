-- Prove2me | solution 1 for PathRecording.epr_isometry
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:55:55.193508+00:00
-- url     : https://prove2.me/submissions/39a1b483-77bd-437d-91a6-ee788bd98b52

import Mathlib
import Definitions.hex_21.hex_a9.Def_PathRecording_Gamma

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open PathRecording
open Matrix

section epr

variable {G : Type*} [Group G] [TopologicalSpace G] {N : ℕ} {ρ : UnitaryRep G N} {t : ℕ}
  (S : SchurWeylData ρ t)

/-- The double Schur index `|λ,X,T⟩ ⊗ |λ,Y,T⟩` attached to `(λ, X, Y)` and `T`. -/
private def emb (b : S.TabIdx) (T : Fin (S.dA b.1)) : S.SchurIdx × S.SchurIdx :=
  (⟨b.1, (b.2.1, T)⟩, ⟨b.1, (b.2.2, T)⟩)

private lemma tab_ext (b b' : S.TabIdx) :
    (b.1 = b'.1 ∧ (b.2.1 : ℕ) = b'.2.1 ∧ (b.2.2 : ℕ) = b'.2.2) ↔ b = b' := by
  constructor
  · rcases b with ⟨m, Y1, Y2⟩
    rcases b' with ⟨m', Y1', Y2'⟩
    rintro ⟨h0, h1, h2⟩
    simp only at h0 h1 h2
    subst h0
    rw [Fin.ext h1, Fin.ext h2]
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩

private lemma supp_iff (a : S.SchurIdx × S.SchurIdx) (b : S.TabIdx) :
    (a.1.1 = b.1 ∧ a.2.1 = b.1 ∧ (a.1.2.1 : ℕ) = b.2.1 ∧ (a.2.2.1 : ℕ) = b.2.2 ∧
      (a.1.2.2 : ℕ) = a.2.2.2) ↔ ∃ T, a = emb S b T := by
  constructor
  · rcases a with ⟨⟨l1, X1, T1⟩, ⟨l2, X2, T2⟩⟩
    rcases b with ⟨m, Y1, Y2⟩
    rintro ⟨h1, h2, h3, h4, h5⟩
    simp only at h1 h2 h3 h4 h5
    subst h1
    subst h2
    refine ⟨T1, ?_⟩
    simp only [emb]
    rw [Fin.ext h3, Fin.ext h4, Fin.ext h5.symm]
  · rintro ⟨T, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma epr_emb (b b' : S.TabIdx) (T : Fin (S.dA b.1)) :
    S.eprIsometry (emb S b T) b' =
      if b = b' then ((Real.sqrt (S.dA b.1 : ℝ) : ℝ) : ℂ)⁻¹ else 0 := by
  unfold SchurWeylData.eprIsometry
  simp only [Matrix.of_apply, emb]
  by_cases h : b = b'
  · subst h; simp
  · rw [if_neg h, if_neg]
    rintro ⟨h1, -, h3, h4, -⟩
    exact h ((tab_ext S b b').1 ⟨h1, h3, h4⟩)

private lemma epr_zero (a : S.SchurIdx × S.SchurIdx) (b : S.TabIdx) (h : ¬ ∃ T, a = emb S b T) :
    S.eprIsometry a b = 0 := by
  unfold SchurWeylData.eprIsometry
  simp only [Matrix.of_apply]
  rw [if_neg]
  intro hc
  exact h ((supp_iff S a b).1 hc)

private lemma emb_inj (b : S.TabIdx) : Function.Injective (emb S b) := by
  intro T T' h
  have := congrArg (fun p : S.SchurIdx × S.SchurIdx => (p.1.2.2 : ℕ)) h
  simp only [emb] at this
  exact Fin.ext this

private lemma coef_sq (n : ℕ) (hn : 0 < n) :
    star (((Real.sqrt (n : ℝ) : ℝ) : ℂ)⁻¹) * ((Real.sqrt (n : ℝ) : ℝ) : ℂ)⁻¹ = ((n : ℂ))⁻¹ := by
  have hs : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  rw [show star (((Real.sqrt (n : ℝ) : ℝ) : ℂ)⁻¹) = ((Real.sqrt (n : ℝ) : ℝ) : ℂ)⁻¹ by
    simp [Complex.conj_ofReal]]
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  simp

private lemma eprH_epr : S.eprIsometryᴴ * S.eprIsometry = 1 := by
  ext b b'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (emb S b)))]
  · rw [Finset.sum_image (fun x _ y _ hxy => emb_inj S b hxy)]
    simp only [epr_emb, if_true]
    by_cases h : b = b'
    · subst h
      simp only [if_true, Matrix.one_apply_eq]
      rw [coef_sq _ (S.dA_pos b.1), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have : (S.dA b.1 : ℂ) ≠ 0 := by exact_mod_cast (S.dA_pos b.1).ne'
      field_simp
    · simp [h, Matrix.one_apply_ne h]
  · intro a _ ha
    have : ¬ ∃ T, a = emb S b T := by
      rintro ⟨T, rfl⟩
      exact ha (Finset.mem_image_of_mem _ (Finset.mem_univ T))
    rw [epr_zero S a b this]
    simp

private lemma epr_eprH : S.eprIsometry * S.eprIsometryᴴ = S.eprProjHat := by
  ext a a'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  by_cases ha : ∃ b T, a = emb S b T
  · obtain ⟨b, T, rfl⟩ := ha
    rw [Finset.sum_eq_single b]
    · rw [epr_emb, if_pos rfl]
      unfold SchurWeylData.eprIsometry SchurWeylData.eprProjHat
      simp only [Matrix.of_apply]
      by_cases hc : a'.1.1 = b.1 ∧ a'.2.1 = b.1 ∧ (a'.1.2.1 : ℕ) = b.2.1 ∧
          (a'.2.2.1 : ℕ) = b.2.2 ∧ (a'.1.2.2 : ℕ) = a'.2.2.2
      · rw [if_pos hc, if_pos ⟨rfl, hc.1.trans hc.2.1.symm, hc.1.symm, hc.2.2.1.symm,
          hc.2.2.2.1.symm, rfl, hc.2.2.2.2⟩]
        rw [mul_comm]
        exact coef_sq _ (S.dA_pos b.1)
      · rw [if_neg hc, if_neg]
        · simp
        · rintro ⟨-, h2, h3, h4, h5, -, h7⟩
          exact hc ⟨h3.symm, h2.symm.trans h3.symm, h4.symm, h5.symm, h7⟩
    · intro b' _ hb'
      rw [epr_emb, if_neg (Ne.symm hb')]
      simp
    · simp
  · push Not at ha
    have hz : ∀ b, S.eprIsometry a b = 0 := fun b => epr_zero S a b (by
      push Not; exact ha b)
    simp only [hz, zero_mul, Finset.sum_const_zero]
    unfold SchurWeylData.eprProjHat
    simp only [Matrix.of_apply]
    rw [if_neg]
    rintro ⟨h1, -, -, -, -, h6, -⟩
    obtain ⟨T, hT⟩ := (supp_iff S a ⟨a.1.1, (a.1.2.1, ⟨(a.2.2.1 : ℕ), by
      rw [h1]; exact a.2.2.1.isLt⟩)⟩).1 ⟨rfl, h1.symm, rfl, rfl, h6⟩
    exact ha _ T hT

end epr

/-- Foxman, Lombardi, Ma, Nehoran, Wright, *Quantum Lazy Sampling and Path Recording for Any Group*,
arXiv:2606.30281v2, p.64: "it follows directly that `E_t† E_t = Π_{Tab_t}`,
`E_t E_t† = Π̂^{𝒜_t}_{EPR,t}`".

**Formalization Note.** `E_t` is defined on `Tab_t` itself, so `Π_{Tab_t}` is the identity of
`Tab_t`. -/
theorem solution {G : Type*} [Group G] [TopologicalSpace G] {N : ℕ}
    {ρ : UnitaryRep G N} {t : ℕ} (S : SchurWeylData ρ t) :
    S.eprIsometryᴴ * S.eprIsometry = 1 ∧
    S.eprIsometry * S.eprIsometryᴴ = S.eprProjHat :=
  ⟨eprH_epr S, epr_eprH S⟩
