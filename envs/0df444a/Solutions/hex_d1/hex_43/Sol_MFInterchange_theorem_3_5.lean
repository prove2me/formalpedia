-- Prove2me | solution 1 for MFInterchange.theorem_3_5
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-10T23:01:44.406904+00:00
-- url     : https://prove2.me/submissions/b2e9695f-adf1-41bd-81ab-c83d9c7f33dd

import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy
import Theorems.hex_29.hex_dd.Thm_KWSpectrum_Estimator_eq_2_4_projections
import Theorems.hex_ea.hex_3c.Thm_MFInterchange_lemma_C_2
import Theorems.hex_e9.hex_7f.Thm_MFInterchange_proposition_B_4

/-! Transition weights between orthogonal subprojections of energy eigenspaces.
The two energies are allowed to coincide. -/
namespace InterchangePort
open Matrix MFHeisGibbs DaviesMFHeis
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {H P Q : Matrix ι ι ℂ} {s t : ℝ}

private theorem diagonal_rows (hH : H.IsHermitian) (hp : H * P = (s : ℂ) • P) :
    ∀ i j, (hH.eigenvalues i : ℂ) * ((hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * P) i j =
      (s : ℂ) * ((hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * P) i j := by
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hh := hH.spectral_theorem
  have hu : Uᴴ * U = 1 := hH.eigenvectorUnitary.property.1
  have eq := congrArg (fun X : Matrix ι ι ℂ ↦ Uᴴ * X) hp
  change Uᴴ * (H * P) = Uᴴ * ((s : ℂ) • P) at eq
  conv at eq => lhs; arg 2; arg 1; rw [hh]
  change Uᴴ * ((U * diagonal _ * Uᴴ) * P) = _ at eq
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hu, one_mul, mul_assoc, Matrix.mul_smul] at eq
  intro i j
  simpa [Matrix.diagonal_mul] using congrArg (fun X : Matrix ι ι ℂ ↦ X i j) eq

private theorem row_zero (hH : H.IsHermitian) (hp : H * P = (s : ℂ) • P)
    {i : ι} (h : hH.eigenvalues i ≠ s) (j : ι) :
    ((hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * P) i j = 0 := by
  have he := diagonal_rows hH hp i j
  have hn : (hH.eigenvalues i : ℂ) - s ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
  exact (mul_eq_zero.mp (show ((hH.eigenvalues i : ℂ) - s) * _ = 0 by rw [sub_mul, he, sub_self])).resolve_left hn

private theorem energy_mem (hH : H.IsHermitian) (hp : H * P = (s : ℂ) • P) (hne : P ≠ 0) :
    s ∈ specFinset hH := by
  classical
  by_contra hs
  have hz : (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ * P = 0 := by
    ext i j
    apply row_zero hH hp
    intro h
    exact hs (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
  have h := congrArg (fun X : Matrix ι ι ℂ ↦ (hH.eigenvectorUnitary : Matrix ι ι ℂ) * X) hz
  have hu : (hH.eigenvectorUnitary : Matrix ι ι ℂ) * (hH.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ = 1 := hH.eigenvectorUnitary.property.2
  rw [← mul_assoc, hu, one_mul, mul_zero] at h
  exact hne h

private theorem spec_mul (hH : H.IsHermitian) (hp : H * P = (s : ℂ) • P) (E : ℝ) :
    specProj hH E * P = if E = s then P else 0 := by
  classical
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have aux : diagonal (fun i ↦ if hH.eigenvalues i = E then (1 : ℂ) else 0) * (Uᴴ * P) =
      if E = s then Uᴴ * P else 0 := by
    ext i j
    by_cases hi : hH.eigenvalues i = s
    · by_cases he : E = s <;> simp [Matrix.diagonal_mul, hi, he, Ne.symm]
    · have hz := row_zero hH hp hi j
      change (Uᴴ * P) i j = 0 at hz
      by_cases he : E = s <;> simp [Matrix.diagonal_mul, he, hz]
  change (U * _ * Uᴴ) * P = _
  rw [mul_assoc, mul_assoc, aux]
  have hu : U * Uᴴ = 1 := hH.eigenvectorUnitary.property.2
  split_ifs <;> simp [← mul_assoc, hu]

private theorem block_bohr (hH : H.IsHermitian)
    (hp : H * P = (s : ℂ) • P) (hq : H * Q = (t : ℂ) • Q)
    (hqH : Q.IsHermitian) (hpn : P ≠ 0) (hqn : Q ≠ 0) (A : Matrix ι ι ℂ) (w : ℝ) :
    Q * bohrComp hH A w * P = if t - s = w then Q * A * P else 0 := by
  classical
  have left (e : ℝ) : Q * specProj hH e = if e = t then Q else 0 := by
    have he := congrArg Matrix.conjTranspose (spec_mul hH hq e)
    have hsp : (specProj hH e)ᴴ = specProj hH e := by
      have hr : star (fun k ↦ if hH.eigenvalues k = e then (1 : ℂ) else 0) =
          (fun k ↦ if hH.eigenvalues k = e then (1 : ℂ) else 0) := by
        funext k
        by_cases h : hH.eigenvalues k = e <;> simp [Pi.star_apply, h]
      simp [specProj, Matrix.conjTranspose_mul, Matrix.mul_assoc, hr]
    split_ifs at he ⊢ <;> simpa [Matrix.conjTranspose_mul, hsp, hqH.eq] using he
  have hs := energy_mem hH hp hpn
  have ht := energy_mem hH hq hqn
  simp only [bohrComp, Finset.mul_sum, Finset.sum_mul]
  have entry (a b : ℝ) :
      Q * (if a - b = w then specProj hH a * A * specProj hH b else 0) * P =
        if a = t then (if b = s then (if t - s = w then Q * A * P else 0) else 0) else 0 := by
    by_cases hab : a - b = w
    · rw [if_pos hab, ← mul_assoc Q, ← mul_assoc Q, mul_assoc (_ * A), left, spec_mul hH hp]
      split_ifs <;> simp_all
    · rw [if_neg hab, mul_zero, zero_mul]
      split_ifs <;> simp_all
  simp_rw [entry]
  simp [hs, ht]

private theorem block_trace (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (hp : P * P = P) (hq : Q * Q = Q) (B : Matrix ι ι ℂ) :
    ((Q * B * P)ᴴ * (Q * B * P)).trace = (P * (Bᴴ * Q * B)).trace := by
  have e : (Q * B * P)ᴴ * (Q * B * P) = (P * (Bᴴ * Q * B)) * P := by
    simp only [Matrix.conjTranspose_mul, hP.eq, hQ.eq]
    simp only [mul_assoc]
    rw [← mul_assoc Q Q, hq]
  rw [e, Matrix.trace_mul_comm, ← mul_assoc, hp]

private theorem dissipator_trace (hPQ : P * Q = 0) (hQP : Q * P = 0)
    (B : Matrix ι ι ℂ) :
    (P * dissipator B Q).trace = (P * (Bᴴ * Q * B)).trace := by
  have hz : (P * (Bᴴ * B * Q)).trace = 0 := by
    rw [← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc, hQP, zero_mul, Matrix.trace_zero]
  change (P * (Bᴴ * (Q * B) - (1 / 2 : ℂ) • ((Bᴴ * B) * Q + Q * (Bᴴ * B)))).trace = _
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_add, hz, ← mul_assoc P Q, hPQ, zero_mul, Matrix.trace_zero]
  simp [mul_assoc]

/-- Off-diagonal traces select a single Bohr frequency, even between blocks of equal energy. -/
theorem davies_offdiag_trace (hH : H.IsHermitian) (γ : ℝ → ℝ) {κ : Type} [Fintype κ]
    (A : κ → Matrix ι ι ℂ) (hp : H * P = (s : ℂ) • P) (hq : H * Q = (t : ℂ) • Q)
    (hP : P.IsHermitian) (hQ : Q.IsHermitian) (ip : P * P = P) (iq : Q * Q = Q)
    (opq : P * Q = 0) (oqp : Q * P = 0) (np : P ≠ 0) (nq : Q ≠ 0) :
    (P * daviesGen hH γ A Q).trace = (γ (t - s) : ℂ) * (P * jumpTwirl A Q).trace := by
  classical
  have hw : t - s ∈ bohrFreqs hH := Finset.mem_image.mpr
    ⟨(t, s), Finset.mem_product.mpr ⟨energy_mem hH hq nq, energy_mem hH hp np⟩, rfl⟩
  have term (a : κ) (w : ℝ) :
      (P * dissipator (bohrComp hH (A a) w) Q).trace =
        if t - s = w then (P * ((A a)ᴴ * Q * A a)).trace else 0 := by
    rw [dissipator_trace opq oqp, ← block_trace hP hQ ip iq, block_bohr hH hp hq hQ np nq]
    split_ifs
    · exact block_trace hP hQ ip iq _
    · simp
  simp only [daviesGen, LinearMap.sum_apply, LinearMap.smul_apply, Finset.mul_sum, Matrix.mul_smul,
    Matrix.trace_sum, Matrix.trace_smul, term, jumpTwirl, smul_eq_mul]
  rw [Finset.sum_eq_single (t - s)]
  · simp
  · intro w _ h
    simp [Ne.symm h]
  · exact fun h ↦ (h hw).elim

end InterchangePort


namespace InterchangePort
open MFInterchange Matrix
attribute [local instance] Classical.propDecidable
variable {d n : ℕ}

/-- Distinct diagrams of the same size have at most one common one-box predecessor. -/
theorem removal_unique {lam μ : Omega d n} {ν ν' : Omega d (n - 1)}
    (h : lam ≠ μ) (hl : IsRemoval ν lam) (hm : IsRemoval ν μ)
    (hl' : IsRemoval ν' lam) (hm' : IsRemoval ν' μ) : ν = ν' := by
  classical
  let I := lam.val.cells ∩ μ.val.cells
  have sub : I ⊆ lam.val.cells := Finset.inter_subset_left
  have lt : I.card < n := by
    by_contra! e
    have he := Finset.eq_of_subset_of_card_le sub (lam.property.1.le.trans e)
    have hsub : lam.val.cells ⊆ μ.val.cells := by
      rw [← he]
      exact Finset.inter_subset_right
    apply h
    exact Subtype.ext (YoungDiagram.ext (Finset.eq_of_subset_of_card_le hsub
      (μ.property.1.trans lam.property.1.symm).le))
  have eqI (v : Omega d (n - 1)) (a : IsRemoval v lam) (b : IsRemoval v μ) :
      v.val.cells = I :=
    Finset.eq_of_subset_of_card_le (Finset.subset_inter a b) (by
      change I.card ≤ v.val.card
      rw [v.property.1]
      omega)
  exact Subtype.ext (YoungDiagram.ext ((eqI ν hl hm).trans (eqI ν' hl' hm').symm))

private theorem site_scalar (i : Fin n) (c : ℂ) :
    siteOp i (c • (1 : Matrix (Fin d) (Fin d) ℂ)) = c • (1 : Op d n) := by
  classical
  ext x y
  by_cases h : x = y
  · subst y
    simp [siteOp, Matrix.one_apply]
  · by_cases ho : ∀ j, j ≠ i → x j = y j
    · have hi : x i ≠ y i := fun e ↦ h (funext fun j ↦ by
        by_cases hj : j = i
        · simpa [hj] using e
        · exact ho j hj)
      simp [siteOp, Matrix.one_apply, h, ho, hi]
    · simp [siteOp, Matrix.one_apply, h, ho]

/-- The scalar jump used to define the completed twirl has vanishing off-diagonal block. -/
theorem twirl_offdiag (G : GellMann d) {X Y : Op d n} (h : X * Y = 0) :
    X * twirl G Y = X * DaviesMFHeis.jumpTwirl
      (fun p : Fin n × Fin (d ^ 2 - 1) ↦ J G p.1 p.2) Y := by
  classical
  simp only [twirl, DaviesMFHeis.jumpTwirl, Fintype.sum_prod_type, Fintype.sum_option,
    Finset.mul_sum, Matrix.mul_add, site_scalar, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, h, smul_zero, zero_add, add_zero]

/-- Coefficient of a single projector in an arbitrary linear combination of orthogonal projectors. -/
theorem projected_sum (lam : Omega d n) (c : Omega d n → ℂ)
    (hPi : ∀ y : Omega d n, Pi lam * Pi y = if y = lam then Pi lam else 0) :
    Pi lam * (∑ y, c y • Pi y) = c lam • Pi lam := by
  classical
  simp [Finset.mul_sum, Matrix.mul_smul, hPi, smul_ite]

/-- Project the two branching sums onto the source diagram. -/
theorem twirl_block (G : GellMann d) (lam μ : Omega d n)
    (hPi : ∀ y : Omega d n, Pi lam * Pi y = if y = lam then Pi lam else 0)
    (branch : twirl G (Pi μ) = ((n : ℂ) / d) • ∑ v ∈ minusSet μ,
      ((dimV μ : ℂ) / dimV v) • ∑ y ∈ plusSet n v, ((dimW v : ℂ) / dimW y) • Pi y) :
    Pi lam * twirl G (Pi μ) = ((n : ℂ) / d) • ∑ v ∈ minusSet μ,
      (if IsRemoval v lam then (((dimV μ : ℂ) / dimV v) * ((dimW v : ℂ) / dimW lam)) • Pi lam
       else 0) := by
  classical
  rw [branch, Matrix.mul_smul, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  rw [Matrix.mul_smul, Finset.mul_sum]
  simp only [Matrix.mul_smul, hPi, smul_ite, smul_zero, Finset.sum_ite_eq']
  by_cases hv : IsRemoval v lam <;> simp [plusSet, hv, smul_smul]

theorem one_box_block (G : GellMann d) {lam μ : Omega d n} (ν : Omega d (n-1))
    (hne : lam ≠ μ) (hl : IsRemoval ν lam) (hm : IsRemoval ν μ)
    (expand : Pi lam * twirl G (Pi μ) = ((n : ℂ) / d) • ∑ v ∈ minusSet μ,
      (if IsRemoval v lam then (((dimV μ : ℂ) / dimV v) * ((dimW v : ℂ) / dimW lam)) • Pi lam
       else 0)) :
    Pi lam * twirl G (Pi μ) =
      (((n : ℂ) / d) * ((dimV μ : ℂ) / dimV ν) * ((dimW ν : ℂ) / dimW lam)) • Pi lam := by
  classical
  rw [expand, Finset.sum_eq_single ν, if_pos hl, smul_smul, mul_assoc]
  · intro v hv hvn
    have hvm : IsRemoval v μ := (Finset.mem_filter.mp hv).2
    exact if_neg (fun hvl ↦ hvn (removal_unique hne hvl hvm hl hm))
  · simp [minusSet, hm]

end InterchangePort


namespace InterchangePort
open Matrix MFInterchange
variable {d n : ℕ}
private theorem projector_mul (lam μ : Omega d n) :
    Pi lam * Pi μ = if μ = lam then Pi lam else 0 := by
  classical
  have h := KWSpectrum.Estimator.eq_2_4_projections lam
  split_ifs with he
  · subst μ
    exact h.2.2.1
  · exact h.2.2.2.1 μ he

private theorem chain_offdiag (hd : 2 ≤ d) (hn : 2 ≤ n) (G : GellMann d) (γ : ℝ → ℝ)
    {lam μ : Omega d n} (hne : lam ≠ μ) :
    chainW G γ n lam μ = (γ (energy μ - energy lam) : ℂ) * (Pi lam * twirl G (Pi μ)).trace /
      (Pi lam).trace := by
  have hl := KWSpectrum.Estimator.eq_2_4_projections lam
  have hm := KWSpectrum.Estimator.eq_2_4_projections μ
  have ho : Pi lam * Pi μ = 0 := hl.2.2.2.1 μ hne.symm
  unfold chainW LlocW
  rw [davies_offdiag_trace _ γ _ (lemma_C_2 d n hd hn lam) (lemma_C_2 d n hd hn μ)
    hl.2.1 hm.2.1 hl.2.2.1 hm.2.2.1 ho (hm.2.2.2.1 lam hne) hl.1 hm.1,
    twirl_offdiag G ho]

private theorem row_sum (G : GellMann d) (γ : ℝ → ℝ) (lam : Omega d n) :
    ∑ μ : Omega d n, chainW G γ n lam μ = 0 := by
  classical
  have hs : ∑ μ : Omega d n, Pi μ = 1 := (KWSpectrum.Estimator.eq_2_4_projections lam).2.2.2.2.1
  have h1 (A : Op d n) : DaviesMFHeis.dissipator A 1 = 0 := by
    change Aᴴ * (1 * A) - (1 / 2 : ℂ) • ((Aᴴ * A) * 1 + 1 * (Aᴴ * A)) = 0
    simp only [one_mul, mul_one, ← two_smul ℂ, smul_smul]
    norm_num
  simp only [chainW, ← Finset.sum_div, ← Matrix.trace_sum, ← Finset.mul_sum, ← map_sum, hs]
  simp [LlocW, DaviesMFHeis.daviesGen, LinearMap.sum_apply, LinearMap.smul_apply, h1]

end InterchangePort

open MFInterchange InterchangePort Matrix
open scoped ComplexOrder

theorem solution (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) (G : GellMann d) (γ : ℝ → ℝ) :
    (∀ (lam μ : Omega d n) (ν ν' : Omega d (n - 1)), lam ≠ μ → IsRemoval ν lam → IsRemoval ν μ →
      IsRemoval ν' lam → IsRemoval ν' μ → ν = ν') ∧
    (∀ (lam μ : Omega d n) (ν : Omega d (n - 1)), lam ≠ μ → IsRemoval ν lam → IsRemoval ν μ →
      chainW G γ n lam μ = ((γ (energy μ - energy lam) * ((n : ℝ) / d) *
        ((dimV μ : ℝ) / (dimV ν : ℝ)) * ((dimW ν : ℝ) / (dimW lam : ℝ)) : ℝ) : ℂ)) ∧
    (∀ lam μ : Omega d n, lam ≠ μ → ¬ Adj lam μ → chainW G γ n lam μ = 0) ∧
    ∀ lam : Omega d n,
      chainW G γ n lam lam = -∑ η ∈ Finset.univ.erase lam, chainW G γ n lam η := by
  classical
  have expand (lam μ : Omega d n) := twirl_block G lam μ (projector_mul lam)
    (proposition_B_4 d n hd hn G μ)
  refine ⟨fun _ _ _ _ ↦ removal_unique, ?_, ?_, ?_⟩
  · intro lam μ ν hne hl hm
    have hp := KWSpectrum.Estimator.eq_2_4_projections lam
    have ht : (Pi lam).trace ≠ 0 := by
      have e : (Pi lam)ᴴ * Pi lam = Pi lam := by rw [show (Pi lam)ᴴ = Pi lam from hp.2.1]; exact hp.2.2.1
      rw [← e, ne_eq, Matrix.trace_conjTranspose_mul_self_eq_zero_iff]
      exact hp.1
    rw [chain_offdiag hd hn G γ hne, one_box_block G ν hne hl hm (expand lam μ),
      Matrix.trace_smul, smul_eq_mul]
    push_cast
    field_simp [ht]
  · intro lam μ hne hno
    have hz (v : Omega d (n - 1)) (hv : v ∈ minusSet μ) : ¬ IsRemoval v lam :=
      fun hl ↦ hno ⟨v, hl, (Finset.mem_filter.mp hv).2⟩
    rw [chain_offdiag hd hn G γ hne, expand lam μ, Finset.sum_eq_zero (fun v hv ↦ if_neg (hz v hv))]
    simp
  · intro lam
    apply eq_neg_of_add_eq_zero_left
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ lam)]
    exact row_sum G γ lam
