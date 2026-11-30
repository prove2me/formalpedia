-- Prove2me | solution 1 for CliffordCert.Optimal.Tools.rademacher_matrix_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:52:15.840906+00:00
-- url     : https://prove2.me/submissions/b437f92a-fe1c-43f0-bdd5-224c7bddec13

import Definitions.hex_b2.hex_43.Def_CliffordCert_Optimal_spectral_protocol
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix ComplexOrder
open CliffordCert.Optimal
namespace RMAux
variable {I : Type} [Fintype I] [DecidableEq I]
set_option linter.unusedSectionVars false
lemma nsq_toLp (v : I → ℂ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℂ I)‖ ^ 2 = (star v ⬝ᵥ v).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rfl
lemma nsq_nonneg (v : I → ℂ) : 0 ≤ (star v ⬝ᵥ v).re := by
  rw [← nsq_toLp]; positivity
lemma dot_conj (A : Matrix I I ℂ) (x y : I → ℂ) :
    star x ⬝ᵥ (A *ᵥ y) = star (Aᴴ *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]
lemma rayleigh [Nonempty I] (M : Matrix I I ℂ) (hM : M.IsHermitian) :
    ∃ (c : ℝ) (e : I → ℂ), (star e ⬝ᵥ e).re = 1 ∧ M *ᵥ e = (c : ℂ) • e ∧
      ∀ v, |(star v ⬝ᵥ (M *ᵥ v)).re| ≤ |c| * (star v ⬝ᵥ v).re := by
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => |hM.eigenvalues i|)
    Finset.univ_nonempty
  refine ⟨hM.eigenvalues i0, ⇑(hM.eigenvectorBasis i0), ?_, ?_, ?_⟩
  · have h1 := hM.eigenvectorBasis.orthonormal.1 i0
    have := nsq_toLp (I := I) (⇑(hM.eigenvectorBasis i0))
    rw [← this]
    simp [h1]
  · rw [hM.mulVec_eigenvectorBasis]
    ext j; simp [Complex.real_smul]
  · intro v
    set U : Matrix I I ℂ := (hM.eigenvectorUnitary : Matrix I I ℂ)
    have hspec := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    set w := star U *ᵥ v
    have hq : star v ⬝ᵥ (M *ᵥ v) = star w ⬝ᵥ ((Matrix.diagonal (RCLike.ofReal ∘ hM.eigenvalues)) *ᵥ w) := by
      conv_lhs => rw [hspec]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dot_conj]
      simp [w, U, Matrix.star_eq_conjTranspose]
    have hn : star v ⬝ᵥ v = star w ⬝ᵥ w := by
      simp only [w]
      rw [show star U = Uᴴ from rfl, ← dot_conj, Matrix.mulVec_mulVec]
      have : U * Uᴴ = 1 := by
        simp only [U, ← Matrix.star_eq_conjTranspose]; exact Unitary.coe_mul_star_self _
      rw [this, Matrix.one_mulVec]
    rw [hq, hn]
    simp only [Matrix.mulVec_diagonal, dotProduct, Function.comp_apply]
    rw [Complex.re_sum, Complex.re_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have hre : (star (w i) * ((hM.eigenvalues i : ℂ) * w i)).re = hM.eigenvalues i * ‖w i‖ ^ 2 := by
      rw [mul_left_comm, Complex.re_ofReal_mul]
      congr 1
      simp [Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]
    have hre2 : (star (w i) * w i).re = ‖w i‖ ^ 2 := by
      simp [Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]
    simp only [Pi.star_apply]
    erw [hre]; rw [hre2,
      abs_mul, abs_of_nonneg (sq_nonneg ‖w i‖)]
    exact mul_le_mul_of_nonneg_right (hi0 i (Finset.mem_univ _)) (sq_nonneg _)
lemma nsq_eq_sum {J : Type} [Fintype J] (v : J → ℂ) : (star v ⬝ᵥ v).re = ∑ j, ‖v j‖ ^ 2 := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]
lemma near_eig (M : Matrix I I ℂ) (hM : M.IsHermitian) (c : ℝ) (e : I → ℂ)
    (he : (star e ⬝ᵥ e).re = 1) (hMe : M *ᵥ e = (c : ℂ) • e)
    (hb : ∀ v, |(star v ⬝ᵥ (M *ᵥ v)).re| ≤ |c| * (star v ⬝ᵥ v).re)
    (u : I → ℂ) (hu : (star u ⬝ᵥ u).re = 1) (hw : (star (u - e) ⬝ᵥ (u - e)).re < 1 / 4) :
    |c| / 2 ≤ |(star u ⬝ᵥ (M *ᵥ u)).re| := by
  set w := u - e with hwdef
  have hue : u = e + w := by simp [w]
  have hMe' : star e ⬝ᵥ (M *ᵥ w) = (c : ℂ) * (star e ⬝ᵥ w) := by
    rw [dot_conj, hM.eq, hMe, star_smul, smul_dotProduct]
    simp [Complex.conj_ofReal]
  have hq : star u ⬝ᵥ (M *ᵥ u) = (c : ℂ) * (star e ⬝ᵥ e) + (c : ℂ) * (star e ⬝ᵥ w)
      + (c : ℂ) * (star w ⬝ᵥ e) + star w ⬝ᵥ (M *ᵥ w) := by
    rw [hue, star_add, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hMe,
      hMe', dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hn : star u ⬝ᵥ u = star e ⬝ᵥ e + star e ⬝ᵥ w + star w ⬝ᵥ e + star w ⬝ᵥ w := by
    rw [hue, star_add, dotProduct_add, add_dotProduct, add_dotProduct]; ring
  have hqre : (star u ⬝ᵥ (M *ᵥ u)).re = c * (star e ⬝ᵥ e).re + c * ((star e ⬝ᵥ w).re
      + (star w ⬝ᵥ e).re) + (star w ⬝ᵥ (M *ᵥ w)).re := by
    rw [hq]; simp only [Complex.add_re, Complex.re_ofReal_mul]; ring
  have hnre := congrArg Complex.re hn
  simp only [Complex.add_re] at hnre
  have hww := hb w
  have hw0 : 0 ≤ (star w ⬝ᵥ w).re := nsq_nonneg w
  rw [hqre, he]
  rw [hu, he] at hnre
  have hc := abs_nonneg c
  have key : c * ((star e ⬝ᵥ w).re + (star w ⬝ᵥ e).re) = -(c * (star w ⬝ᵥ w).re) := by
    have : (star e ⬝ᵥ w).re + (star w ⬝ᵥ e).re = -(star w ⬝ᵥ w).re := by linarith
    rw [this]; ring
  rw [key]
  have h1 : |c * (star w ⬝ᵥ w).re| ≤ |c| * (1/4) := by
    rw [abs_mul, abs_of_nonneg hw0]; exact mul_le_mul_of_nonneg_left hw.le hc
  have := abs_le.mp h1
  have := abs_le.mp hww
  rcases le_or_gt 0 c with h | h
  · rw [abs_of_nonneg h] at *
    rw [abs_of_nonneg (by nlinarith)]; nlinarith
  · rw [abs_of_neg h] at *
    rw [abs_of_neg (by nlinarith)]; nlinarith
lemma det_bound [Nonempty I] (M : Matrix I I ℂ) (hM : M.IsHermitian) (N : Finset (I → ℂ))
    (hN1 : ∀ u ∈ N, (star u ⬝ᵥ u).re = 1)
    (hN : ∀ e : I → ℂ, (star e ⬝ᵥ e).re = 1 → ∃ u ∈ N, (star (u - e) ⬝ᵥ (u - e)).re < 1 / 4)
    (t : ℝ) (ht : ∀ u ∈ N, |(star u ⬝ᵥ (M *ᵥ u)).re| ≤ t) :
    ∀ v, |(star v ⬝ᵥ (M *ᵥ v)).re| ≤ 2 * t * (star v ⬝ᵥ v).re := by
  obtain ⟨c, e, he, hMe, hb⟩ := rayleigh M hM
  obtain ⟨u, huN, hue⟩ := hN e he
  have h := near_eig M hM c e he hMe hb u (hN1 u huN) hue
  have := ht u huN
  intro v
  refine (hb v).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (nsq_nonneg v)
end RMAux
namespace RMAux
lemma nsq_toLp' {I : Type} [Fintype I] (v : I → ℂ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℂ I)‖ ^ 2 = (star v ⬝ᵥ v).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rfl
lemma sep_card_le {I : Type} [Fintype I] (s : Finset (EuclideanSpace ℂ I))
    (hs : ∀ x ∈ s, ‖x‖ = 1) (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 / 2 ≤ ‖x - y‖) :
    s.card ≤ 25 ^ Fintype.card I := by
  have hinj : Function.Injective (fun x : EuclideanSpace ℂ I => (2 : ℝ) • x) := by
    intro x y h; simpa using h
  have h := Besicovitch.card_le_of_separated (s.image (fun x => (2 : ℝ) • x))
    (by
      intro c hc
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
      rw [norm_smul, hs x hx]; norm_num)
    (by
      intro c hc c' hc' hne
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc'
      have hxy : x ≠ y := fun h => hne (by rw [h])
      rw [← smul_sub, norm_smul]
      have := hsep x hx y hy hxy
      norm_num; linarith)
  rw [Finset.card_image_of_injective _ hinj] at h
  have hdim : Module.finrank ℝ (EuclideanSpace ℂ I) = 2 * Fintype.card I := by
    rw [finrank_real_of_complex, finrank_euclideanSpace]
  rw [hdim, pow_mul] at h
  simpa using h
lemma exists_net (I : Type) [Fintype I] :
    ∃ N : Finset (I → ℂ), (N.card : ℝ) ≤ 25 ^ Fintype.card I ∧
      (∀ u ∈ N, (star u ⬝ᵥ u).re = 1) ∧
      ∀ e : I → ℂ, (star e ⬝ᵥ e).re = 1 → ∃ u ∈ N, (star (u - e) ⬝ᵥ (u - e)).re < 1 / 4 := by
  classical
  let P : ℕ → Prop := fun k => ∃ s : Finset (EuclideanSpace ℂ I), (∀ x ∈ s, ‖x‖ = 1) ∧
    (∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 / 2 ≤ ‖x - y‖) ∧ s.card = k
  have hP0 : P 0 := ⟨∅, by simp, by simp, rfl⟩
  have hk := Nat.findGreatest_spec (P := P) (Nat.zero_le (25 ^ Fintype.card I)) hP0
  obtain ⟨s, hs1, hsep, hcard⟩ := hk
  refine ⟨s.image WithLp.ofLp, ?_, ?_, ?_⟩
  · have := Finset.card_image_le (s := s) (f := WithLp.ofLp)
    have h2 := sep_card_le s hs1 hsep
    exact_mod_cast this.trans h2
  · intro u hu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    rw [← nsq_toLp']; simp [hs1 x hx]
  · intro e he
    have hx : ‖(WithLp.toLp 2 e : EuclideanSpace ℂ I)‖ = 1 := by
      have := nsq_toLp' e
      rw [he] at this
      have h0 : 0 ≤ ‖(WithLp.toLp 2 e : EuclideanSpace ℂ I)‖ := norm_nonneg _
      nlinarith
    by_contra hcon
    push Not at hcon
    have hfar : ∀ y ∈ s, 1 / 2 ≤ ‖(WithLp.toLp 2 e : EuclideanSpace ℂ I) - y‖ := by
      intro y hy
      have h := hcon (WithLp.ofLp y) (Finset.mem_image_of_mem _ hy)
      rw [← nsq_toLp'] at h
      have : WithLp.toLp 2 (WithLp.ofLp y - e) = y - WithLp.toLp 2 e := by
        rfl
      rw [this, norm_sub_rev] at h
      nlinarith [norm_nonneg ((WithLp.toLp 2 e : EuclideanSpace ℂ I) - y)]
    have hnot : (WithLp.toLp 2 e : EuclideanSpace ℂ I) ∉ s := by
      intro hm
      have := hfar _ hm
      simp at this; linarith
    have hPk : P (s.card + 1) := by
      refine ⟨insert (WithLp.toLp 2 e) s, ?_, ?_, by rw [Finset.card_insert_of_notMem hnot]⟩
      · intro x hx'
        rcases Finset.mem_insert.mp hx' with rfl | h
        · exact hx
        · exact hs1 x h
      · intro x hx' y hy' hxy
        rcases Finset.mem_insert.mp hx' with rfl | hx'' <;>
          rcases Finset.mem_insert.mp hy' with rfl | hy''
        · exact absurd rfl hxy
        · exact hfar y hy''
        · rw [norm_sub_rev]; exact hfar x hx''
        · exact hsep x hx'' y hy'' hxy
    have hle : s.card + 1 ≤ 25 ^ Fintype.card I := by
      obtain ⟨t, ht1, htsep, htc⟩ := hPk
      rw [← htc]; exact sep_card_le t ht1 htsep
    have := Nat.le_findGreatest hle hPk
    omega
end RMAux
namespace RMAux
lemma nsq_toLp'' {I : Type} [Fintype I] (v : I → ℂ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℂ I)‖ ^ 2 = (star v ⬝ᵥ v).re := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rfl
lemma nsq_eq_sum' {J : Type} [Fintype J] (v : J → ℂ) : (star v ⬝ᵥ v).re = ∑ j, ‖v j‖ ^ 2 := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re, Complex.sq_norm, Complex.normSq_apply]
def vecM {I : Type} (A : Mat I) : EuclideanSpace ℂ (I × I) :=
  WithLp.toLp 2 (fun p => A p.1 p.2)
lemma inner_vecM {I : Type} [Fintype I] (A B : Mat I) (hA : A.IsHermitian) :
    inner ℂ (vecM A) (vecM B) = Matrix.trace (B * A) := by
  rw [vecM, vecM, EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, Matrix.trace, Matrix.diag,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hA.apply]
lemma bessel {I L : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L]
    (V : L → Mat I) (hV : ∀ i, (V i).IsHermitian)
    (hON : ∀ i k, Matrix.trace (V i * V k) = if i = k then 1 else 0)
    (u : I → ℂ) (hu : (star u ⬝ᵥ u).re = 1) :
    ∑ i, ((star u ⬝ᵥ (V i *ᵥ u)).re) ^ 2 ≤ 1 := by
  have hort : Orthonormal ℂ (fun i => vecM (V i)) := by
    rw [orthonormal_iff_ite]
    intro i k
    rw [inner_vecM _ _ (hV i), hON k i]
    by_cases h : i = k
    · subst h; simp
    · simp [h, Ne.symm h]
  let X : Mat I := fun a b => u a * star (u b)
  have hX : ∀ i, inner ℂ (vecM (V i)) (vecM X) = star u ⬝ᵥ (V i *ᵥ u) := by
    intro i
    rw [vecM, vecM, EuclideanSpace.inner_toLp_toLp]
    simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, Matrix.mulVec, X,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [(hV i).apply]; ring
  have hXn : ‖vecM X‖ ^ 2 = 1 := by
    rw [vecM, nsq_toLp'', nsq_eq_sum', Fintype.sum_prod_type]
    have : ∀ a b, ‖X a b‖ ^ 2 = ‖u a‖ ^ 2 * ‖u b‖ ^ 2 := by
      intro a b; simp [X, norm_mul, mul_pow]
    simp only [this, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← nsq_eq_sum', hu]; ring
  have hb := hort.sum_inner_products_le (s := Finset.univ) (x := vecM X)
  rw [hXn] at hb
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hb
  rw [hX i, Complex.sq_norm, Complex.normSq_apply]
  nlinarith [sq_nonneg (star u ⬝ᵥ (V i *ᵥ u)).im]
lemma hoeff1 {L : Type} [Fintype L] [DecidableEq L] (a : L → ℝ) (ha : ∑ i, a i ^ 2 ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    ((Finset.univ.filter fun z : L → Bool =>
        t < ∑ i, (if z i then (1 : ℝ) else -1) * a i).card : ℝ) ≤
      2 ^ Fintype.card L * Real.exp (-(t ^ 2 / 2)) := by
  classical
  set S : (L → Bool) → ℝ := fun z => ∑ i, (if z i then (1 : ℝ) else -1) * a i
  have hsum : ∑ z : L → Bool, Real.exp (t * S z) ≤ 2 ^ Fintype.card L * Real.exp (t ^ 2 / 2) := by
    have h1 : ∑ z : L → Bool, Real.exp (t * S z) =
        ∏ i, ∑ b : Bool, Real.exp (t * ((if b then (1 : ℝ) else -1) * a i)) := by
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [S, Finset.mul_sum, Real.exp_sum]
    rw [h1]
    have h2 : ∀ i, ∑ b : Bool, Real.exp (t * ((if b then (1 : ℝ) else -1) * a i)) ≤
        2 * Real.exp ((t * a i) ^ 2 / 2) := by
      intro i
      rw [Fintype.sum_bool]
      simp only [ite_true, Bool.false_eq_true, ite_false, one_mul, neg_one_mul, mul_neg]
      have := Real.cosh_le_exp_half_sq (t * a i)
      rw [Real.cosh_eq] at this
      linarith
    calc ∏ i, ∑ b : Bool, Real.exp (t * ((if b then (1 : ℝ) else -1) * a i))
        ≤ ∏ i, (2 * Real.exp ((t * a i) ^ 2 / 2)) :=
          Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun b _ => (Real.exp_pos _).le)
            fun i _ => h2 i
      _ = 2 ^ Fintype.card L * Real.exp (t ^ 2 * (∑ i, a i ^ 2) / 2) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
          congr 2
          rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      _ ≤ 2 ^ Fintype.card L * Real.exp (t ^ 2 / 2) := by
          gcongr
          nlinarith [sq_nonneg t]
  have hmk : ((Finset.univ.filter fun z : L → Bool => t < S z).card : ℝ) * Real.exp (t ^ 2) ≤
      ∑ z : L → Bool, Real.exp (t * S z) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    calc ∑ _z ∈ Finset.univ.filter (fun z : L → Bool => t < S z), Real.exp (t ^ 2)
        ≤ ∑ z ∈ Finset.univ.filter (fun z : L → Bool => t < S z), Real.exp (t * S z) := by
          refine Finset.sum_le_sum fun z hz => ?_
          rw [Finset.mem_filter] at hz
          apply Real.exp_le_exp.mpr
          nlinarith [hz.2]
      _ ≤ ∑ z : L → Bool, Real.exp (t * S z) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun z _ _ => (Real.exp_pos _).le
  have hpos := Real.exp_pos (t ^ 2)
  have : ((Finset.univ.filter fun z : L → Bool => t < S z).card : ℝ) ≤
      2 ^ Fintype.card L * Real.exp (t ^ 2 / 2) / Real.exp (t ^ 2) := by
    rw [le_div_iff₀ hpos]; linarith
  refine this.trans (le_of_eq ?_)
  rw [mul_div_assoc, ← Real.exp_sub]
  congr 2; ring
lemma hoeff2 {L : Type} [Fintype L] [DecidableEq L] (a : L → ℝ) (ha : ∑ i, a i ^ 2 ≤ 1) (t : ℝ) (ht : 0 ≤ t) :
    ((Finset.univ.filter fun z : L → Bool =>
        t < |∑ i, (if z i then (1 : ℝ) else -1) * a i|).card : ℝ) ≤
      2 * (2 ^ Fintype.card L * Real.exp (-(t ^ 2 / 2))) := by
  classical
  have h1 := hoeff1 a ha t ht
  have h2 := hoeff1 (fun i => -a i) (by simpa using ha) t ht
  have hsub : (Finset.univ.filter fun z : L → Bool =>
        t < |∑ i, (if z i then (1 : ℝ) else -1) * a i|) ⊆
      (Finset.univ.filter fun z : L → Bool => t < ∑ i, (if z i then (1 : ℝ) else -1) * a i) ∪
      (Finset.univ.filter fun z : L → Bool =>
        t < ∑ i, (if z i then (1 : ℝ) else -1) * -a i) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hz ⊢
    rcases lt_abs.mp hz with h | h
    · exact Or.inl h
    · right; simpa [Finset.sum_neg_distrib] using h
  have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h4 := (Nat.cast_le (α := ℝ)).mpr h3
  push_cast at h4
  linarith
end RMAux
namespace RMAux
lemma expand {I L : Type} [Fintype I] [Fintype L] (V : L → Mat I) (z : L → Bool) (u : I → ℂ) :
    (star u ⬝ᵥ ((∑ i, (if z i then (1 : ℂ) else -1) • V i) *ᵥ u)).re =
      ∑ i, (if z i then (1 : ℝ) else -1) * (star u ⬝ᵥ (V i *ᵥ u)).re := by
  rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mulVec, dotProduct_smul]
  split_ifs <;> simp
lemma herm_sum {I L : Type} [Fintype I] [Fintype L] (V : L → Mat I)
    (hV : ∀ i, (V i).IsHermitian) (z : L → Bool) :
    (∑ i, (if z i then (1 : ℂ) else -1) • V i).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_smul, (hV i).eq]
  split_ifs <;> simp
lemma numeric (d : ℕ) (hd : 1 ≤ d) : (2000 : ℝ) * 25 ^ d * Real.exp (-(18 * d)) ≤ 1 := by
  have he : (50000 : ℝ) ≤ Real.exp 18 := by
    have h1 := Real.exp_one_gt_d9
    have : Real.exp 18 = Real.exp 1 ^ 18 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    calc (50000 : ℝ) ≤ 2.7182818283 ^ 18 := by norm_num
      _ ≤ Real.exp 1 ^ 18 := by gcongr
  have h2 : Real.exp (18 * d) = Real.exp 18 ^ d := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [Real.exp_neg, h2, ← div_eq_mul_inv, div_le_one (by positivity)]
  calc (2000 : ℝ) * 25 ^ d ≤ 2000 ^ d * 25 ^ d := by
        gcongr; exact le_self_pow₀ (by norm_num) (by omega)
    _ = 50000 ^ d := by rw [← mul_pow]; norm_num
    _ ≤ Real.exp 18 ^ d := by gcongr
end RMAux
open Classical in
theorem solution {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    {L : Type} [Fintype L] [DecidableEq L] (V : L → Mat I) (hV : ∀ i, (V i).IsHermitian)
    (hON : ∀ i k, Matrix.trace (V i * V k) = if i = k then 1 else 0) :
    ((Finset.univ.filter fun z : L → Bool => ∃ v : I → ℂ,
        12 * Real.sqrt (Fintype.card I) * (star v ⬝ᵥ v).re <
          |(star v ⬝ᵥ ((∑ i, (if z i then (1 : ℂ) else -1) • V i) *ᵥ v)).re|).card : ℝ) ≤
      (2 : ℝ) ^ Fintype.card L / 1000 := by
  obtain ⟨N, hNc, hN1, hN⟩ := RMAux.exists_net I
  have hd : 1 ≤ Fintype.card I := Fintype.card_pos
  set T : ℝ := 6 * Real.sqrt (Fintype.card I) with hT
  have hT0 : 0 ≤ T := by positivity
  let a : (I → ℂ) → L → ℝ := fun u i => (star u ⬝ᵥ (V i *ᵥ u)).re
  have hsub : (Finset.univ.filter fun z : L → Bool => ∃ v : I → ℂ,
        12 * Real.sqrt (Fintype.card I) * (star v ⬝ᵥ v).re <
          |(star v ⬝ᵥ ((∑ i, (if z i then (1 : ℂ) else -1) • V i) *ᵥ v)).re|) ⊆
      N.biUnion (fun u => Finset.univ.filter
        (fun z : L → Bool => T < |∑ i, (if z i then (1 : ℝ) else -1) * a u i|)) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    obtain ⟨v, hv⟩ := hz
    rw [Finset.mem_biUnion]
    by_contra hcon
    push Not at hcon
    have hdet := RMAux.det_bound _ (RMAux.herm_sum V hV z) N hN1 hN T (fun u hu => by
      have := hcon u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
      rw [RMAux.expand]; exact this)
    have := hdet v
    rw [hT] at this
    linarith
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hcardR := (Nat.cast_le (α := ℝ)).mpr hcard
  push_cast at hcardR
  refine hcardR.trans ?_
  have hu : ∀ u ∈ N, ((Finset.univ.filter
        (fun z : L → Bool => T < |∑ i, (if z i then (1 : ℝ) else -1) * a u i|)).card : ℝ) ≤
      2 * (2 ^ Fintype.card L * Real.exp (-(18 * (Fintype.card I : ℝ)))) := by
    intro u hu
    have h := RMAux.hoeff2 (a u) (RMAux.bessel V hV hON u (hN1 u hu)) T hT0
    have hT2 : T ^ 2 / 2 = 18 * (Fintype.card I : ℝ) := by
      rw [hT, mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [hT2] at h
    convert h using 3
  refine (Finset.sum_le_sum hu).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hnum := RMAux.numeric (Fintype.card I) hd
  have h2 : (0 : ℝ) ≤ 2 ^ Fintype.card L := by positivity
  have hE : 0 ≤ Real.exp (-(18 * (Fintype.card I : ℝ))) := (Real.exp_pos _).le
  calc (N.card : ℝ) * (2 * (2 ^ Fintype.card L * Real.exp (-(18 * (Fintype.card I : ℝ)))))
      ≤ 25 ^ Fintype.card I * (2 * (2 ^ Fintype.card L * Real.exp (-(18 * (Fintype.card I : ℝ))))) := by
        gcongr
    _ = 2 ^ Fintype.card L / 1000 * (2000 * 25 ^ Fintype.card I * Real.exp (-(18 * (Fintype.card I : ℝ)))) := by
        ring
    _ ≤ 2 ^ Fintype.card L / 1000 * 1 := by gcongr
    _ = 2 ^ Fintype.card L / 1000 := mul_one _
