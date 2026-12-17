-- Prove2me | solution 1 for PathRecording.reweight_identities
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:57:00.389041+00:00
-- url     : https://prove2.me/submissions/7a26d23a-7837-4996-b3fb-392c3a248382

import Mathlib
import Definitions.hex_17.hex_b2.Def_PathRecording_reweight
import Definitions.hex_21.hex_a9.Def_PathRecording_Gamma

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open PathRecording
open Matrix
open scoped ComplexOrder

section aux

variable {G : Type*} [Group G] [TopologicalSpace G] {N : ℕ} {ρ : UnitaryRep G N} {t : ℕ}
  (S : SchurWeylData ρ t)

private lemma dS_mul_dSH : S.doubleSchur * S.doubleSchurᴴ = 1 := by
  unfold SchurWeylData.doubleSchur
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, S.schur_coisometry]
  have h2 : S.schur.map star * (S.schur.map star)ᴴ = 1 := by
    ext i j
    have h := congrFun (congrFun S.schur_coisometry i) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply] at h ⊢
    have e : ∑ k, star (S.schur i k) * star (star (S.schur j k)) =
        star (∑ k, S.schur i k * star (S.schur j k)) := by
      rw [star_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [star_mul, star_star]
      ring
    rw [e, h]
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  rw [h2, Matrix.one_kronecker_one]

/-- The diagonal weight attached to a label function. -/
private def dg (f : S.ι → ℂ) : S.SchurIdx × S.SchurIdx → ℂ :=
  fun p => if p.1.1 = p.2.1 then f p.1.1 else 0

private lemma blockProj2_eq (l : S.ι) : S.blockProj2 l = S.doubleSchurᴴ *
    diagonal (fun p : S.SchurIdx × S.SchurIdx => if p.1.1 = l ∧ p.2.1 = l then (1 : ℂ) else 0) *
    S.doubleSchur := by
  unfold SchurWeylData.blockProj2 SchurWeylData.blockProjHat
  congr 2
  rw [Matrix.diagonal_kronecker_diagonal]
  congr 1
  funext p
  by_cases h1 : p.1.1 = l <;> by_cases h2 : p.2.1 = l <;> simp [h1, h2]

private lemma sum_smul_blockProj2 (c : S.ι → ℂ) :
    ∑ l, c l • S.blockProj2 l = S.doubleSchurᴴ * diagonal (dg S c) * S.doubleSchur := by
  have key : ∑ l, c l • diagonal (fun p : S.SchurIdx × S.SchurIdx =>
      if p.1.1 = l ∧ p.2.1 = l then (1 : ℂ) else 0) = diagonal (dg S c) := by
    ext p q
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, dg]
    by_cases hpq : p = q
    · subst hpq
      simp only [if_true]
      by_cases h : p.1.1 = p.2.1
      · rw [if_pos h, Finset.sum_eq_single p.1.1]
        · simp [h]
        · intro b _ hb
          have : ¬ (p.1.1 = b ∧ p.2.1 = b) := fun hh => hb hh.1.symm
          simp [this]
        · simp
      · rw [if_neg h]
        apply Finset.sum_eq_zero
        intro l _
        have : ¬ (p.1.1 = l ∧ p.2.1 = l) := fun hh => h (hh.1.trans hh.2.symm)
        simp [this]
    · simp [hpq]
  simp_rw [blockProj2_eq]
  rw [← key, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]

private lemma conj_mul_conj (a b : S.SchurIdx × S.SchurIdx → ℂ) :
    (S.doubleSchurᴴ * diagonal a * S.doubleSchur) * (S.doubleSchurᴴ * diagonal b * S.doubleSchur) =
      S.doubleSchurᴴ * diagonal (fun p => a p * b p) * S.doubleSchur := by
  calc (S.doubleSchurᴴ * diagonal a * S.doubleSchur) * (S.doubleSchurᴴ * diagonal b * S.doubleSchur)
      = S.doubleSchurᴴ * diagonal a * (S.doubleSchur * S.doubleSchurᴴ) * diagonal b *
          S.doubleSchur := by simp only [Matrix.mul_assoc]
    _ = S.doubleSchurᴴ * diagonal (fun p => a p * b p) * S.doubleSchur := by
          rw [dS_mul_dSH, Matrix.mul_one, Matrix.mul_assoc (S.doubleSchurᴴ),
            Matrix.diagonal_mul_diagonal]

private lemma reweight_eq : S.reweight = S.doubleSchurᴴ *
    diagonal (dg S fun l => ((Real.sqrt ((S.dA l : ℝ) / (S.dG l : ℝ)) : ℝ) : ℂ)) * S.doubleSchur := by
  unfold SchurWeylData.reweight
  exact sum_smul_blockProj2 S _

private lemma reweightPlus_eq : S.reweightPlus = S.doubleSchurᴴ *
    diagonal (dg S fun l => ((Real.sqrt ((S.dG l : ℝ) / (S.dA l : ℝ)) : ℝ) : ℂ)) * S.doubleSchur := by
  unfold SchurWeylData.reweightPlus
  exact sum_smul_blockProj2 S _

private lemma projDiag_eq : S.projDiag = S.doubleSchurᴴ * diagonal (dg S fun _ => 1) * S.doubleSchur := by
  unfold SchurWeylData.projDiag
  rw [← sum_smul_blockProj2]
  simp

private lemma sqrt_prod (p : S.SchurIdx × S.SchurIdx) :
    dg S (fun l => ((Real.sqrt ((S.dG l : ℝ) / (S.dA l : ℝ)) : ℝ) : ℂ)) p *
      dg S (fun l => ((Real.sqrt ((S.dA l : ℝ) / (S.dG l : ℝ)) : ℝ) : ℂ)) p = dg S (fun _ => 1) p := by
  unfold dg
  split_ifs with h
  · have hG : (0 : ℝ) < S.dG p.1.1 := by exact_mod_cast p.1.2.1.pos
    have hA : (0 : ℝ) < S.dA p.1.1 := by exact_mod_cast S.dA_pos p.1.1
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (div_nonneg hG.le hA.le)]
    rw [div_mul_div_comm, mul_comm (S.dG p.1.1 : ℝ), div_self (by positivity)]
    simp
  · simp

private lemma sqrt_prod' (p : S.SchurIdx × S.SchurIdx) :
    dg S (fun l => ((Real.sqrt ((S.dA l : ℝ) / (S.dG l : ℝ)) : ℝ) : ℂ)) p *
      dg S (fun l => ((Real.sqrt ((S.dG l : ℝ) / (S.dA l : ℝ)) : ℝ) : ℂ)) p = dg S (fun _ => 1) p := by
  rw [mul_comm]; exact sqrt_prod S p

private lemma rP_mul_r : S.reweightPlus * S.reweight = S.projDiag := by
  rw [reweightPlus_eq, reweight_eq, conj_mul_conj, projDiag_eq, funext (sqrt_prod S)]

private lemma r_mul_rP : S.reweight * S.reweightPlus = S.projDiag := by
  rw [reweightPlus_eq, reweight_eq, conj_mul_conj, projDiag_eq, funext (sqrt_prod' S)]

/-- `Ω̂ · diag(dg f) = diag(dg f) · Ω̂`, both equal to `Ω̂_{ab} f(λ_a)`. -/
private lemma epr_mul_diag (f : S.ι → ℂ) :
    S.eprProjHat * diagonal (dg S f) = Matrix.of fun a b => S.eprProjHat a b * f a.1.1 := by
  ext a b
  rw [Matrix.mul_diagonal]
  simp only [SchurWeylData.eprProjHat, Matrix.of_apply, dg]
  split_ifs with h1 h2
  · rw [← h1.2.2.1]
  · exact absurd h1.2.1 h2
  · simp
  · simp

private lemma diag_mul_epr (f : S.ι → ℂ) :
    diagonal (dg S f) * S.eprProjHat = Matrix.of fun a b => S.eprProjHat a b * f a.1.1 := by
  ext a b
  rw [Matrix.diagonal_mul]
  simp only [SchurWeylData.eprProjHat, Matrix.of_apply, dg]
  split_ifs with h1 h2 h2
  · ring
  · simp
  · exact absurd h2.1 h1
  · simp

private lemma omega_rP_comm : S.omega * S.reweightPlus = S.reweightPlus * S.omega := by
  rw [reweightPlus_eq]
  unfold SchurWeylData.omega
  calc S.doubleSchurᴴ * S.eprProjHat * S.doubleSchur *
        (S.doubleSchurᴴ * diagonal (dg S fun l => ((Real.sqrt ((S.dG l : ℝ) / (S.dA l : ℝ)) : ℝ) : ℂ)) *
          S.doubleSchur)
      = S.doubleSchurᴴ * (S.eprProjHat * (S.doubleSchur * S.doubleSchurᴴ) *
          diagonal (dg S fun l => ((Real.sqrt ((S.dG l : ℝ) / (S.dA l : ℝ)) : ℝ) : ℂ))) *
          S.doubleSchur := by simp only [Matrix.mul_assoc]
    _ = S.doubleSchurᴴ * (diagonal (dg S fun l => ((Real.sqrt ((S.dG l : ℝ) / (S.dA l : ℝ)) : ℝ) : ℂ)) *
          (S.doubleSchur * S.doubleSchurᴴ) * S.eprProjHat) * S.doubleSchur := by
          rw [dS_mul_dSH, Matrix.mul_one, Matrix.mul_one, epr_mul_diag, diag_mul_epr]
    _ = _ := by simp only [Matrix.mul_assoc]

private lemma projDiag_omega : S.projDiag * S.omega = S.omega := by
  rw [projDiag_eq]
  unfold SchurWeylData.omega
  calc S.doubleSchurᴴ * diagonal (dg S fun _ => 1) * S.doubleSchur *
        (S.doubleSchurᴴ * S.eprProjHat * S.doubleSchur)
      = S.doubleSchurᴴ * (diagonal (dg S fun _ => 1) * (S.doubleSchur * S.doubleSchurᴴ) *
          S.eprProjHat) * S.doubleSchur := by simp only [Matrix.mul_assoc]
    _ = S.doubleSchurᴴ * S.eprProjHat * S.doubleSchur := by
          rw [dS_mul_dSH, Matrix.mul_one, diag_mul_epr]
          congr 2
          ext a b
          simp

end aux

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

section final

variable {G : Type*} [Group G] [TopologicalSpace G] {N : ℕ} {ρ : UnitaryRep G N} {t : ℕ}
  (S : SchurWeylData ρ t)

private lemma eprHat_eq : S.eprProjHat = S.eprIsometry * S.eprIsometryᴴ := (epr_eprH S).symm

private lemma eprHat_herm : S.eprProjHatᴴ = S.eprProjHat := by
  rw [eprHat_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

private lemma eprHat_idem : S.eprProjHat * S.eprProjHat = S.eprProjHat := by
  rw [eprHat_eq]
  calc S.eprIsometry * S.eprIsometryᴴ * (S.eprIsometry * S.eprIsometryᴴ)
      = S.eprIsometry * (S.eprIsometryᴴ * S.eprIsometry) * S.eprIsometryᴴ := by
        simp only [Matrix.mul_assoc]
    _ = S.eprIsometry * S.eprIsometryᴴ := by rw [eprH_epr, Matrix.mul_one]

private lemma dg_one_idem : diagonal (dg S fun _ => (1 : ℂ)) * diagonal (dg S fun _ => (1 : ℂ)) =
    diagonal (dg S fun _ => (1 : ℂ)) := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext p
  unfold dg
  split_ifs <;> simp

private lemma dg_one_herm : (diagonal (dg S fun _ => (1 : ℂ)))ᴴ = diagonal (dg S fun _ => (1 : ℂ)) := by
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext p
  unfold dg
  simp only [Pi.star_apply]
  split_ifs with h <;> simp [h]

private lemma diag_one_epr : diagonal (dg S fun _ => (1 : ℂ)) * S.eprProjHat = S.eprProjHat := by
  rw [diag_mul_epr]; ext a b; simp

private lemma epr_diag_one : S.eprProjHat * diagonal (dg S fun _ => (1 : ℂ)) = S.eprProjHat := by
  rw [epr_mul_diag]; ext a b; simp

private lemma projDiag_sub_omega_psd : (S.projDiag - S.omega).PosSemidef := by
  set Q := diagonal (dg S fun _ => (1 : ℂ)) - S.eprProjHat with hQ
  have hQh : Qᴴ = Q := by
    rw [hQ, Matrix.conjTranspose_sub, dg_one_herm, eprHat_herm]
  have hQQ : Q * Q = Q := by
    rw [hQ, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, dg_one_idem, diag_one_epr,
      epr_diag_one, eprHat_idem]
    abel
  have hQpsd : Q.PosSemidef := by
    have : Q = Qᴴ * Q := by rw [hQh, hQQ]
    rw [this]
    exact Matrix.posSemidef_conjTranspose_mul_self Q
  have heq : S.projDiag - S.omega = S.doubleSchurᴴ * Q * S.doubleSchur := by
    rw [projDiag_eq, hQ, Matrix.mul_sub, Matrix.sub_mul]
    rfl
  rw [heq]
  exact hQpsd.conjTranspose_mul_mul_same S.doubleSchur

end final

/-- Foxman, Lombardi, Ma, Nehoran, Wright, *Quantum Lazy Sampling and Path Recording for Any Group*,
arXiv:2606.30281v2, p.62 (after Eq. (5.7)): for every Schur–Weyl data of `ρ^{⊗t}`,
`W_t^+ W_t = W_t W_t^+ = Π_{diag,t}` and `Ω_{𝒜_t} ⪯ Π_{diag,t}` (Loewner order:
`Π_{diag,t} − Ω_{𝒜_t}` is positive semidefinite). -/
theorem solution {G : Type*} [Group G] [TopologicalSpace G] {N : ℕ}
    {ρ : UnitaryRep G N} {t : ℕ} (S : SchurWeylData ρ t) :
    S.reweightPlus * S.reweight = S.projDiag ∧
    S.reweight * S.reweightPlus = S.projDiag ∧
    (S.projDiag - S.omega).PosSemidef :=
  ⟨rP_mul_r S, r_mul_rP S, projDiag_sub_omega_psd S⟩
