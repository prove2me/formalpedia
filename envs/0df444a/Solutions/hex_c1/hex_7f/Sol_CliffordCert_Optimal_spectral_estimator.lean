-- Prove2me | solution 1 for CliffordCert.Optimal.spectral_estimator
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:21:21.73929+00:00
-- url     : https://prove2.me/submissions/e66acf61-960c-4769-8a31-eb9df525b47c

import Definitions.hex_b2.hex_43.Def_CliffordCert_Optimal_spectral_protocol
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix ComplexOrder
namespace SEaux
open CliffordCert.Optimal Matrix
variable {I : Type} [Fintype I] [DecidableEq I]
lemma proj_apply (A : Mat I) (h : A.IsHermitian) (j : I) :
    spectralProjection A j =
      vecMulVec (⇑(h.eigenvectorBasis j)) (star ⇑(h.eigenvectorBasis j)) := by
  ext a b
  simp [spectralProjection, h, vecMulVec_apply]
lemma value_apply (A : Mat I) (h : A.IsHermitian) (j : I) :
    CliffordCert.Optimal.spectralValue A j = h.eigenvalues j := by
  unfold CliffordCert.Optimal.spectralValue; rw [dif_pos h]
lemma proj_psd (A : Mat I) (h : A.IsHermitian) (j : I) :
    (spectralProjection A j).PosSemidef := by
  rw [proj_apply A h]; exact posSemidef_vecMulVec_self_star _
lemma eig_complete (A : Mat I) (h : A.IsHermitian) (a b : I) :
    ∑ j, (h.eigenvectorBasis j) a * star ((h.eigenvectorBasis j) b) = if a = b then 1 else 0 := by
  have hU := Unitary.mul_star_self_of_mem (h.eigenvectorUnitary).2
  have := congrFun (congrFun hU a) b
  simp only [Matrix.mul_apply, Matrix.star_apply, IsHermitian.eigenvectorUnitary_apply,
    Matrix.one_apply] at this
  exact this
lemma proj_sum (A : Mat I) (h : A.IsHermitian) : ∑ j, spectralProjection A j = 1 := by
  ext a b
  simp_rw [proj_apply A h, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply]
  rw [eig_complete A h a b, Matrix.one_apply]
lemma mul_proj (A : Mat I) (h : A.IsHermitian) (j : I) :
    A * spectralProjection A j = ((h.eigenvalues j : ℝ) : ℂ) • spectralProjection A j := by
  rw [proj_apply A h, mul_vecMulVec, h.mulVec_eigenvectorBasis]
  ext a b
  simp [vecMulVec_apply, mul_assoc]
lemma decomp (A : Mat I) (h : A.IsHermitian) :
    A = ∑ j, ((h.eigenvalues j : ℝ) : ℂ) • spectralProjection A j := by
  conv_lhs => rw [← mul_one A, ← proj_sum A h]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => mul_proj A h j
lemma decomp_sq (A : Mat I) (h : A.IsHermitian) :
    A * A = ∑ j, (((h.eigenvalues j) ^ 2 : ℝ) : ℂ) • spectralProjection A j := by
  conv_lhs => arg 2; rw [decomp A h]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, mul_proj A h, smul_smul]
  congr 1; push_cast; ring
lemma born_sum {ι : Type} (ρ : Mat I) (s : Finset ι) (c : ι → ℝ) (X : ι → Mat I) :
    born ρ (∑ j ∈ s, ((c j : ℝ) : ℂ) • X j) = ∑ j ∈ s, c j * born ρ (X j) := by
  unfold born
  rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
lemma born_one (ρ : Mat I) (hρ : IsState ρ) : born ρ 1 = 1 := by
  unfold born; rw [mul_one, hρ.2]; simp
lemma born_vec (ρ : Mat I) (v : I → ℂ) :
    born ρ (vecMulVec v (star v)) = (star v ⬝ᵥ (ρ *ᵥ v)).re := by
  unfold born
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, dotProduct,
    mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring
lemma weight_nonneg (A ρ : Mat I) (h : A.IsHermitian) (hρ : ρ.PosSemidef) (j : I) :
    0 ≤ spectralWeight A ρ j := by
  unfold spectralWeight
  rw [proj_apply A h, born_vec]
  have := hρ.dotProduct_mulVec_nonneg (⇑(h.eigenvectorBasis j))
  exact (Complex.nonneg_iff.mp this).1
lemma weight_sum (A ρ : Mat I) (h : A.IsHermitian) (hρ : IsState ρ) :
    ∑ j, spectralWeight A ρ j = 1 := by
  unfold spectralWeight
  have : ∑ j, born ρ (spectralProjection A j) = born ρ (∑ j, ((1 : ℝ) : ℂ) • spectralProjection A j) := by
    rw [born_sum]; simp
  rw [this]; simp only [Complex.ofReal_one, one_smul]; rw [proj_sum A h, born_one ρ hρ]
lemma mean_eq (A ρ : Mat I) (h : A.IsHermitian) : spectralMean A ρ = born ρ A := by
  unfold spectralMean spectralWeight
  conv_rhs => rw [decomp A h, born_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [value_apply A h]; ring
lemma sq_eq (A ρ : Mat I) (h : A.IsHermitian) :
    ∑ j, spectralWeight A ρ j * CliffordCert.Optimal.spectralValue A j ^ 2 = born ρ (A * A) := by
  unfold spectralWeight
  conv_rhs => rw [decomp_sq A h, born_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [value_apply A h]; ring
lemma variance_eq (A ρ : Mat I) (h : A.IsHermitian) (hρ : IsState ρ) :
    spectralVariance A ρ = born ρ (A * A) - (born ρ A) ^ 2 := by
  unfold spectralVariance
  have h1 := weight_sum A ρ h hρ
  have h2 := mean_eq A ρ h
  have h3 := sq_eq A ρ h
  unfold spectralMean at h2
  rw [← h2, ← h3]
  have : ∀ j, spectralWeight A ρ j * (CliffordCert.Optimal.spectralValue A j - spectralMean A ρ) ^ 2 =
      spectralWeight A ρ j * CliffordCert.Optimal.spectralValue A j ^ 2
        - 2 * spectralMean A ρ * (spectralWeight A ρ j * CliffordCert.Optimal.spectralValue A j)
        + spectralMean A ρ ^ 2 * spectralWeight A ρ j := by intro j; ring
  simp_rw [this]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1]
  unfold spectralMean; ring
lemma trace_psd_le (X Y : Mat I) (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ born X Y ∧ born X Y ≤ (Matrix.trace X).re * (Matrix.trace Y).re := by
  have h := hX.isHermitian
  have hd : X = ∑ j, ((h.eigenvalues j : ℝ) : ℂ) • spectralProjection X j := decomp X h
  have hb : born X Y = ∑ j, h.eigenvalues j * born Y (spectralProjection X j) := by
    unfold born
    conv_lhs => rw [hd]
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, Matrix.trace_mul_comm]
  have hw : ∀ j, 0 ≤ born Y (spectralProjection X j) := fun j => by
    have := weight_nonneg X Y h hY j; unfold spectralWeight at this; exact this
  have hsum : ∑ j, born Y (spectralProjection X j) = (Matrix.trace Y).re := by
    have : ∑ j, born Y (spectralProjection X j) = born Y (∑ j, ((1 : ℝ) : ℂ) • spectralProjection X j) := by
      rw [born_sum]; simp
    rw [this]; simp only [Complex.ofReal_one, one_smul]; rw [proj_sum X h]; unfold born; simp
  have hl : ∀ j, 0 ≤ h.eigenvalues j := hX.eigenvalues_nonneg
  have htr : (Matrix.trace X).re = ∑ j, h.eigenvalues j := by
    rw [h.trace_eq_sum_eigenvalues]; simp
  constructor
  · rw [hb]; exact Finset.sum_nonneg fun j _ => mul_nonneg (hl j) (hw j)
  · rw [hb, htr, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hl j)
    rw [← hsum]; exact Finset.single_le_sum (fun k _ => hw k) (Finset.mem_univ j)
variable {s : ℕ}
def mono (A : Fin s → Mat I) (σ : Equiv.Perm (Fin s)) : Mat (Fin s → I) :=
  fun x y => ∏ k, A k (x k) (y (σ k))
lemma sum_comp_perm (σ : Equiv.Perm (Fin s)) (G : (Fin s → I) → ℂ) :
    ∑ y : Fin s → I, G (fun k => y (σ k)) = ∑ y, G y := by
  exact Equiv.sum_comp (Equiv.arrowCongr σ.symm (Equiv.refl I)) G
lemma mono_mul (A B : Fin s → Mat I) (σ π : Equiv.Perm (Fin s)) :
    mono A σ * mono B π = mono (fun k => A k * B (σ k)) (σ.trans π) := by
  ext x z
  simp only [mono, Matrix.mul_apply, Equiv.trans_apply]
  have h1 : ∀ y : Fin s → I, (∏ k, B k (y k) (z (π k))) =
      ∏ k, B (σ k) (y (σ k)) (z (π (σ k))) := fun y =>
    (Equiv.prod_comp σ (fun k => B k (y k) (z (π k)))).symm
  simp_rw [h1, ← Finset.prod_mul_distrib]
  rw [sum_comp_perm σ (fun y => ∏ k, A k (x k) (y k) * B (σ k) (y k) (z (π (σ k))))]
  exact (Fintype.prod_sum (fun k j => A k (x k) j * B (σ k) j (z (π (σ k))))).symm
lemma trace_mono (A : Fin s → Mat I) (σ : Equiv.Perm (Fin s)) :
    Matrix.trace (mono A σ) = ∑ x : Fin s → I, ∏ k, A k (x k) (x (σ k)) := by
  simp [Matrix.trace, mono]
lemma trace_mono_one (A : Fin s → Mat I) :
    Matrix.trace (mono A 1) = ∏ k, Matrix.trace (A k) := by
  rw [trace_mono]
  simp only [Equiv.Perm.one_apply, Matrix.trace, Matrix.diag]
  rw [Fintype.prod_sum]
lemma sum_indep (i : Fin s) (F : (Fin s → I) → I → ℂ)
    (hF : ∀ x w u, F (Function.update x i w) u = F x u) :
    ∑ x, ∑ u, F x u = (Fintype.card I : ℂ) * ∑ x, F x (x i) := by
  have key : ∀ u w : I, ∑ x : Fin s → I, (if x i = w then F x u else 0) =
      ∑ x : Fin s → I, (if x i = u then F x u else 0) := by
    intro u w
    let e : Equiv.Perm (Fin s → I) := Function.Involutive.toPerm
      (fun x => Function.update x i (Equiv.swap w u (x i))) (by
        intro x; ext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [Function.update_of_ne hk])
    have hex : ∀ x, e x = Function.update x i (Equiv.swap w u (x i)) := fun x => rfl
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hex]
    simp only [Function.update_self, hF, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
  have h3 : ∀ u, ∑ x : Fin s → I, F x u =
      ∑ w, ∑ x : Fin s → I, (if x i = w then F x u else 0) := by
    intro u
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_ite_eq]; simp
  calc ∑ x, ∑ u, F x u = ∑ u, ∑ x, F x u := Finset.sum_comm
    _ = ∑ u, ∑ w : I, ∑ x : Fin s → I, (if x i = u then F x u else 0) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [h3 u]; simp_rw [key u]
    _ = ∑ u, (Fintype.card I : ℂ) * ∑ x : Fin s → I, (if x i = u then F x u else 0) := by
        simp [Finset.sum_const]
    _ = (Fintype.card I : ℂ) * ∑ x, ∑ u, (if x i = u then F x u else 0) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (Fintype.card I : ℂ) * ∑ x, F x (x i) := by
        simp [Finset.sum_ite_eq]
def kap (I : Type) [Fintype I] [DecidableEq I] : Mat I := ((Fintype.card I : ℂ)⁻¹) • 1
lemma trace_kap [Nonempty I] : Matrix.trace (kap I) = 1 := by
  have : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [kap, Matrix.trace_smul, Matrix.trace_one, this]
lemma contract [Nonempty I] (i p : Fin s) (hpi : p ≠ i) (σ σ' : Equiv.Perm (Fin s))
    (hσp : σ p = i)
    (h1 : σ' p = σ i) (h2 : σ' i = i) (h3 : ∀ k, k ≠ p → k ≠ i → σ' k = σ k)
    (A A' : Fin s → Mat I) (hA1 : A' p = A p * A i) (hA2 : A' i = kap I)
    (hA3 : ∀ k, k ≠ p → k ≠ i → A' k = A k) :
    Matrix.trace (mono A σ) = Matrix.trace (mono A' σ') := by
  have hcard : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hσi : σ i ≠ i := by
    intro h; apply hpi; exact σ.injective (hσp.trans h.symm)
  have hσk : ∀ k, k ≠ p → σ k ≠ i := by
    intro k hk h; exact hk (σ.injective (h.trans hσp.symm))
  rw [trace_mono, trace_mono]
  set S := (Finset.univ.erase p).erase i with hS
  have hmem : ∀ k ∈ S, k ≠ p ∧ k ≠ i := by
    intro k hk; rw [hS, Finset.mem_erase, Finset.mem_erase] at hk; exact ⟨hk.2.1, hk.1⟩
  have hp : p ∈ Finset.univ := Finset.mem_univ p
  have hi : i ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpi.symm, Finset.mem_univ i⟩
  have split : ∀ (f : Fin s → ℂ), ∏ k, f k = f p * (f i * ∏ k ∈ S, f k) := by
    intro f
    rw [← Finset.mul_prod_erase Finset.univ f hp, ← Finset.mul_prod_erase _ f hi]
  set R : (Fin s → I) → ℂ := fun x => ∏ k ∈ S, A k (x k) (x (σ k)) with hR
  have lhs : ∀ x : Fin s → I, ∏ k, A k (x k) (x (σ k)) =
      A p (x p) (x i) * A i (x i) (x (σ i)) * R x := by
    intro x; rw [split, hσp]; ring
  have rhs : ∀ x : Fin s → I, ∏ k, A' k (x k) (x (σ' k)) =
      (Fintype.card I : ℂ)⁻¹ * ∑ u, A p (x p) u * A i u (x (σ i)) * R x := by
    intro x
    have hR2 : ∏ k ∈ S, A' k (x k) (x (σ' k)) = R x := by
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [hA3 k (hmem k hk).1 (hmem k hk).2, h3 k (hmem k hk).1 (hmem k hk).2]
    rw [split, h1, h2, hA1, hA2, hR2, kap, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    ring
  simp_rw [lhs, rhs]
  rw [← Finset.mul_sum, sum_indep i (fun x u => A p (x p) u * A i u (x (σ i)) * R x)]
  · rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
  intro x w u
  have hR' : R (Function.update x i w) = R x := by
    simp only [hR]
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (hmem k hk).2, Function.update_of_ne (hσk k (hmem k hk).1)]
  simp only [hR', Function.update_of_ne hpi, Function.update_of_ne hσi]
lemma trace_one_supp (A : Fin s → Mat I) (S : Finset (Fin s))
    (h : ∀ m, m ∉ S → Matrix.trace (A m) = 1) :
    Matrix.trace (mono A 1) = ∏ m ∈ S, Matrix.trace (A m) := by
  rw [trace_mono_one]
  exact (Finset.prod_subset (Finset.subset_univ S) (fun m _ hm => h m hm)).symm
def cA (A : Fin s → Mat I) (a b : Fin s) : Fin s → Mat I :=
  Function.update (Function.update A b (A b * A a)) a (kap I)
lemma cA_a (A : Fin s → Mat I) (a b : Fin s) : cA A a b a = kap I := by
  simp [cA]
lemma cA_b (A : Fin s → Mat I) (a b : Fin s) (h : b ≠ a) : cA A a b b = A b * A a := by
  simp [cA, Function.update_of_ne h]
lemma cA_o (A : Fin s → Mat I) (a b k : Fin s) (h1 : k ≠ b) (h2 : k ≠ a) : cA A a b k = A k := by
  simp [cA, Function.update_of_ne h1, Function.update_of_ne h2]
lemma contract_swap [Nonempty I] (A : Fin s → Mat I) (a b : Fin s) (hab : a ≠ b)
    (σ' : Equiv.Perm (Fin s)) (σ : Equiv.Perm (Fin s)) (hσ : σ = (Equiv.swap a b).trans σ')
    (hσ'a : σ' a = a) (hσ'b : σ' b = b) :
    Matrix.trace (mono A σ) = Matrix.trace (mono (cA A a b) σ') := by
  subst hσ
  have hσ'k : ∀ k, k ≠ b → k ≠ a → σ' k ≠ a ∧ σ' k ≠ b := by
    intro k h1 h2
    exact ⟨fun h => h2 (σ'.injective (h.trans hσ'a.symm)),
      fun h => h1 (σ'.injective (h.trans hσ'b.symm))⟩
  refine contract a b hab.symm _ σ' (by simp [hσ'a]) (by simp [hσ'b]) hσ'a ?_ A (cA A a b)
    (cA_b A a b hab.symm) (cA_a A a b) (fun k h1 h2 => cA_o A a b k h1 h2)
  intro k h1 h2
  simp [Equiv.swap_apply_of_ne_of_ne h2 h1]
lemma T_swap [Nonempty I] (A : Fin s → Mat I) (a b : Fin s) (hab : a ≠ b)
    (h : ∀ m, m ≠ a → m ≠ b → Matrix.trace (A m) = 1) :
    Matrix.trace (mono A (Equiv.swap a b)) = Matrix.trace (A b * A a) := by
  rw [contract_swap A a b hab 1 _ (by ext; simp) rfl rfl, trace_one_supp _ {b}]
  · rw [Finset.prod_singleton, cA_b A a b hab.symm]
  intro m hm
  rw [Finset.mem_singleton] at hm
  by_cases hma : m = a
  · subst hma; rw [cA_a, trace_kap]
  · rw [cA_o A a b m hm hma, h m hma hm]
lemma T_cyc [Nonempty I] (A : Fin s → Mat I) (a b c : Fin s) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c)
    (h : ∀ m, m ≠ a → m ≠ b → m ≠ c → Matrix.trace (A m) = 1) :
    Matrix.trace (mono A ((Equiv.swap a b).trans (Equiv.swap b c))) =
      Matrix.trace (A c * (A b * A a)) := by
  have hσa : Equiv.swap b c a = a := Equiv.swap_apply_of_ne_of_ne hab hac
  rw [contract a b hab.symm _ (Equiv.swap b c) (by simp [hσa]) (by simp) hσa
    (fun k h1 h2 => by simp [Equiv.swap_apply_of_ne_of_ne h2 h1]) A (cA A a b)
    (cA_b A a b hab.symm) (cA_a A a b) (fun k h1 h2 => cA_o A a b k h1 h2)]
  rw [T_swap _ b c hbc]
  · rw [cA_o A a b c hbc.symm hac.symm, cA_b A a b hab.symm]
  intro m hmb hmc
  by_cases hma : m = a
  · subst hma; rw [cA_a, trace_kap]
  · rw [cA_o A a b m hmb hma, h m hma hmb hmc]
lemma T_dis [Nonempty I] (A : Fin s → Mat I) (a b c d : Fin s) (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h : ∀ m, m ≠ a → m ≠ b → m ≠ c → m ≠ d → Matrix.trace (A m) = 1) :
    Matrix.trace (mono A ((Equiv.swap a b).trans (Equiv.swap c d))) =
      Matrix.trace (A b * A a) * Matrix.trace (A d * A c) := by
  rw [contract_swap A a b hab (Equiv.swap c d) _ rfl
    (Equiv.swap_apply_of_ne_of_ne hac had) (Equiv.swap_apply_of_ne_of_ne hbc hbd)]
  rw [contract_swap _ c d hcd 1 _ (by ext; simp) rfl rfl, trace_one_supp _ {b, d}]
  · rw [Finset.prod_pair hbd, cA_o _ c d b hbd hbc, cA_b A a b hab.symm, cA_b _ c d hcd.symm,
      cA_o A a b d hbd.symm had.symm, cA_o A a b c hbc.symm hac.symm]
  intro m hm
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  by_cases hmc : m = c
  · subst hmc; rw [cA_a, trace_kap]
  rw [cA_o _ c d m hm.2 hmc]
  by_cases hma : m = a
  · subst hma; rw [cA_a, trace_kap]
  rw [cA_o A a b m hm.1 hma, h m hma hm.1 hmc hm.2]
def B0 (I : Type) [Fintype I] [DecidableEq I] (s : ℕ) : Fin s → Mat I := fun _ => 1
def Bt {I : Type} [Fintype I] [DecidableEq I] {s : ℕ} (τ : Mat I) (a : Fin s) : Fin s → Mat I :=
  Function.update (fun _ => 1) a τ
def Hm (τ : Mat I) (a b : Fin s) : Mat (Fin s → I) :=
  mono (B0 I s) (Equiv.swap a b) - mono (Bt τ a) 1 - mono (Bt τ b) 1 +
    Matrix.trace (τ * τ) • mono (B0 I s) 1
lemma trans_one' (σ : Equiv.Perm (Fin s)) : σ.trans (1 : Equiv.Perm (Fin s)) = σ := by
  ext; simp
lemma one_trans' (σ : Equiv.Perm (Fin s)) : (1 : Equiv.Perm (Fin s)).trans σ = σ := by
  ext; simp
lemma swsw (a b : Fin s) : (Equiv.swap a b).trans (Equiv.swap a b) = 1 := by
  ext; simp
lemma E1m (ω : Mat I) (B : Fin s → Mat I) (σ : Equiv.Perm (Fin s)) :
    Matrix.trace (mono (fun _ => ω) 1 * mono B σ) =
      Matrix.trace (mono (fun k => ω * B k) σ) := by
  rw [mono_mul, one_trans']; rfl
lemma E2m (ω : Mat I) (B C : Fin s → Mat I) (σ π : Equiv.Perm (Fin s)) :
    Matrix.trace (mono (fun _ => ω) 1 * (mono B σ * mono C π)) =
      Matrix.trace (mono (fun k => ω * B k * C (σ k)) (σ.trans π)) := by
  rw [← Matrix.mul_assoc, mono_mul, one_trans', mono_mul]; rfl
lemma T_swapS [Nonempty I] (A : Fin s → Mat I) (a b : Fin s) (hab : a ≠ b) (S : Finset (Fin s))
    (haS : a ∉ S) (hbS : b ∉ S)
    (h : ∀ m, m ∉ insert a (insert b S) → Matrix.trace (A m) = 1) :
    Matrix.trace (mono A (Equiv.swap a b)) =
      Matrix.trace (A b * A a) * ∏ m ∈ S, Matrix.trace (A m) := by
  rw [contract_swap A a b hab 1 _ (by ext; simp) rfl rfl, trace_one_supp _ (insert b S)]
  · rw [Finset.prod_insert hbS, cA_b A a b hab.symm]
    congr 1
    refine Finset.prod_congr rfl fun m hm => ?_
    rw [cA_o A a b m (fun h => hbS (h ▸ hm)) (fun h => haS (h ▸ hm))]
  intro m hm
  by_cases hma : m = a
  · subst hma; rw [cA_a, trace_kap]
  · have hm' : m ∉ insert a (insert b S) := by
      simp only [Finset.mem_insert, not_or] at hm ⊢; exact ⟨hma, hm⟩
    rw [cA_o A a b m (fun h => hm (h ▸ Finset.mem_insert_self _ _)) hma, h m hm']
section Ecomp
variable (ω τ : Mat I)
lemma nw1 : Matrix.trace (τ * ω) = Matrix.trace (ω * τ) := Matrix.trace_mul_comm _ _
lemma nw2 : Matrix.trace (ω * (τ * ω)) = Matrix.trace (ω * (ω * τ)) := by
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
lemma nw3 : Matrix.trace (τ * (ω * ω)) = Matrix.trace (ω * (ω * τ)) := by
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
lemma nw4 : Matrix.trace (τ * (ω * τ)) = Matrix.trace (ω * (τ * τ)) := by
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
lemma nw5 : Matrix.trace (τ * (τ * ω)) = Matrix.trace (ω * (τ * τ)) := by
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc, nw4]
variable [Nonempty I]
lemma EH1 (hω1 : Matrix.trace ω = 1) (a b : Fin s) (hab : a ≠ b) :
    Matrix.trace (mono (fun _ => ω) 1 * Hm τ a b) =
      Matrix.trace (ω * ω) - 2 * Matrix.trace (ω * τ) + Matrix.trace (τ * τ) := by
  have hba := hab.symm
  simp only [Hm, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_smul, E1m]
  simp (disch := (intros; simp_all [Bt, B0, Function.update_apply, Equiv.swap_apply_def]))
    only [T_swapS (a := a) (b := b) (S := ∅) _ hab, trace_one_supp (S := {a, b})]
  simp (disch := simp_all) only [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]
  simp [Bt, B0, Function.update_apply, Equiv.swap_apply_def, hab, hba, hω1, Matrix.mul_assoc,
    nw1, nw2, nw3, nw4, nw5]
  ring
lemma EH2 (hω1 : Matrix.trace ω = 1) (a b : Fin s) (hab : a ≠ b) :
    Matrix.trace (mono (fun _ => ω) 1 * (Hm τ a b * Hm τ a b)) =
      1 - 4 * Matrix.trace (ω * (ω * τ)) + 2 * Matrix.trace (τ * τ) * Matrix.trace (ω * ω)
      + 2 * Matrix.trace (ω * (τ * τ)) + 2 * Matrix.trace (ω * τ) ^ 2
      - 4 * Matrix.trace (τ * τ) * Matrix.trace (ω * τ) + Matrix.trace (τ * τ) ^ 2 := by
  have hba := hab.symm
  simp only [Hm, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_smul, E2m, trans_one', one_trans', swsw]
  simp (disch := (intros; simp_all [Bt, B0, Function.update_apply, Equiv.swap_apply_def]))
    only [T_swapS (a := a) (b := b) (S := ∅) _ hab, trace_one_supp (S := {a, b})]
  simp (disch := simp_all) only [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]
  simp [Bt, B0, Function.update_apply, Equiv.swap_apply_def, hab, hba, hω1, Matrix.mul_assoc,
    nw1, nw2, nw3, nw4, nw5]
  ring
lemma EH3 (hω1 : Matrix.trace ω = 1) (a b c : Fin s) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    Matrix.trace (mono (fun _ => ω) 1 * (Hm τ a b * Hm τ b c)) =
      Matrix.trace (ω * (ω * ω)) - 2 * Matrix.trace (ω * (ω * τ)) + Matrix.trace (ω * (τ * τ))
      - 2 * Matrix.trace (ω * ω) * Matrix.trace (ω * τ) + 3 * Matrix.trace (ω * τ) ^ 2
      + 2 * Matrix.trace (τ * τ) * Matrix.trace (ω * ω)
      - 4 * Matrix.trace (τ * τ) * Matrix.trace (ω * τ) + Matrix.trace (τ * τ) ^ 2 := by
  have hba := hab.symm
  have hca := hac.symm
  have hcb := hbc.symm
  simp only [Hm, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_smul, E2m, trans_one', one_trans']
  simp (disch := (intros; simp_all [Bt, B0, Function.update_apply, Equiv.swap_apply_def]))
    only [T_cyc (a := a) (b := b) (c := c) _ hab hac hbc,
      T_swapS (a := a) (b := b) (S := {c}) _ hab, T_swapS (a := b) (b := c) (S := {a}) _ hbc,
      trace_one_supp (S := {a, b, c})]
  simp (disch := simp_all) only [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]
  simp [Bt, B0, Function.update_apply, Equiv.swap_apply_def, hab, hba, hac, hca, hbc, hcb, hω1,
    Matrix.mul_assoc, nw1, nw2, nw3, nw4, nw5]
  ring
lemma EH4 (hω1 : Matrix.trace ω = 1) (a b c d : Fin s) (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Matrix.trace (mono (fun _ => ω) 1 * (Hm τ a b * Hm τ c d)) =
      (Matrix.trace (ω * ω) - 2 * Matrix.trace (ω * τ) + Matrix.trace (τ * τ)) ^ 2 := by
  have hba := hab.symm
  have hca := hac.symm
  have hcb := hbc.symm
  have hda := had.symm
  have hdb := hbd.symm
  have hdc := hcd.symm
  simp only [Hm, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_sub, Matrix.trace_smul, E2m, trans_one', one_trans']
  simp (disch := (intros; simp_all [Bt, B0, Function.update_apply, Equiv.swap_apply_def]))
    only [T_dis (a := a) (b := b) (c := c) (d := d) _ hab hac had hbc hbd hcd,
      T_swapS (a := a) (b := b) (S := {c, d}) _ hab, T_swapS (a := c) (b := d) (S := {a, b}) _ hcd,
      trace_one_supp (S := {a, b, c, d})]
  simp (disch := simp_all) only [Finset.prod_insert, Finset.prod_singleton, Finset.prod_empty]
  simp [Bt, B0, Function.update_apply, Equiv.swap_apply_def, hab, hba, hac, hca, hbc, hcb,
    had, hda, hbd, hdb, hcd, hdc, hω1, Matrix.mul_assoc, nw1, nw2, nw3, nw4, nw5]
  ring
end Ecomp
section Reps
lemma tp_mono (ω : Mat I) : tensorPower ω s = mono (fun _ => ω) 1 := by
  ext a b; simp [tensorPower, tensorStates, mono]
lemma one_mono : (1 : Mat (Fin s → I)) = mono (B0 I s) 1 := by
  ext x y
  rw [Matrix.one_apply]
  simp only [mono, B0]
  by_cases h : x = y
  · subst h; rw [if_pos rfl]; symm
    exact Finset.prod_eq_one fun k _ => Matrix.one_apply_eq (x k)
  · rw [if_neg h]
    obtain ⟨k, hk⟩ : ∃ k, x k ≠ y k := by
      by_contra hc; exact h (funext fun k => not_not.mp fun hk => hc ⟨k, hk⟩)
    symm; exact Finset.prod_eq_zero (Finset.mem_univ k) (Matrix.one_apply_ne hk)
lemma sw_mono (a b : Fin s) :
    swapRegisters (I := I) a b = mono (B0 I s) (Equiv.swap a b) := by
  ext x y
  simp only [swapRegisters, mono, B0, Matrix.one_apply]
  rw [Finset.prod_boole]
  by_cases h : x = y ∘ Equiv.swap a b
  · rw [if_pos h, if_pos]; intro k _; rw [h]; rfl
  · rw [if_neg h, if_neg]; intro h'; exact h (funext fun k => h' k (Finset.mem_univ k))
lemma on_mono (a : Fin s) (τ : Mat I) : onRegister a τ = mono (Bt τ a) 1 := by
  ext x y
  simp only [onRegister, mono, Bt, Equiv.Perm.one_apply]
  rw [Fintype.prod_eq_mul_prod_compl a, Function.update_self]
  congr 1
  rw [Finset.prod_congr rfl (g := fun k => if x k = y k then (1:ℂ) else 0), Finset.prod_boole]
  · by_cases h : ∀ j, j ≠ a → x j = y j
    · rw [if_pos h, if_pos]; intro k hk; exact h k (by simpa using hk)
    · rw [if_neg h, if_neg]; intro h'; exact h fun j hj => h' j (by simpa using hj)
  · intro k hk
    rw [Function.update_of_ne (by simpa using hk), Matrix.one_apply]
lemma tp_psd (ω : Mat I) (hω : ω.PosSemidef) : (tensorPower ω s).PosSemidef := by
  set h := hω.isHermitian
  set W : (Fin s → I) → (Fin s → I) → ℂ :=
    fun κ a => ∏ j, (h.eigenvectorBasis (κ j)) (a j) with hW
  have hd : ∀ a' b', ω a' b' = ∑ k, ((h.eigenvalues k : ℝ) : ℂ) *
      ((h.eigenvectorBasis k) a' * star ((h.eigenvectorBasis k) b')) := by
    intro a' b'
    conv_lhs => rw [decomp ω h]
    simp [Matrix.sum_apply, proj_apply ω h, vecMulVec_apply]
  have key : tensorPower ω s = ∑ κ : Fin s → I,
      (((∏ j, h.eigenvalues (κ j) : ℝ)) : ℂ) • Matrix.vecMulVec (W κ) (star (W κ)) := by
    ext a b
    simp only [tensorPower, tensorStates, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, hW, smul_eq_mul]
    simp only [hd]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl; intro κ _
    rw [star_prod, Complex.ofReal_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  rw [key]
  apply Matrix.posSemidef_sum
  intro κ _
  apply Matrix.PosSemidef.smul (Matrix.posSemidef_vecMulVec_self_star _)
  have : (0 : ℝ) ≤ ∏ j, h.eigenvalues (κ j) :=
    Finset.prod_nonneg fun j _ => hω.eigenvalues_nonneg _
  exact_mod_cast this
lemma tp_state (ω : Mat I) (hω : IsState ω) : IsState (tensorPower ω s) := by
  refine ⟨tp_psd ω hω.1, ?_⟩
  rw [tp_mono, trace_mono_one]; simp [hω.2]
lemma sw_herm (a b : Fin s) : (swapRegisters (I := I) a b)ᴴ = swapRegisters a b := by
  ext x y
  simp only [Matrix.conjTranspose_apply, swapRegisters]
  have hiff : (y = x ∘ Equiv.swap a b) ↔ (x = y ∘ Equiv.swap a b) := by
    constructor
    · intro h; subst h; ext k; simp
    · intro h; subst h; ext k; simp
  by_cases h : x = y ∘ Equiv.swap a b
  · rw [if_pos (hiff.mpr h), if_pos h]; simp
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]; simp
lemma on_herm (a : Fin s) (τ : Mat I) (hτ : τᴴ = τ) : (onRegister a τ)ᴴ = onRegister a τ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, onRegister, star_mul']
  have h1 : star (τ (y a) (x a)) = τ (x a) (y a) := by
    have := congrFun (congrFun hτ (x a)) (y a)
    simpa [Matrix.conjTranspose_apply] using this
  rw [h1]
  congr 1
  have hiff : (∀ j, j ≠ a → y j = x j) ↔ (∀ j, j ≠ a → x j = y j) :=
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  by_cases h : ∀ j, j ≠ a → x j = y j
  · rw [if_pos (hiff.mpr h), if_pos h]; simp
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]; simp
end Reps
section Pairs
lemma pair_sum {M : Type} [AddCommMonoid M] (g : Fin s → M) :
    ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), (g i + g j) = (s - 1) • ∑ i, g i := by
  have h1 : ∀ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j => i < j), (g i + g j)
      = ∑ j, ((if i < j then g i else 0) + (if i < j then g j else 0)) := by
    intro i; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  simp_rw [h1, Finset.sum_add_distrib]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  have : ∀ j, ((if i < j then g i else 0) + (if j < i then g i else 0)) =
      if j ≠ i then g i else 0 := by
    intro j; rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne', not_lt.mpr h.le]
    · subst h; simp
    · simp [h, h.ne, not_lt.mpr h.le]
  rw [Finset.sum_congr rfl (fun j _ => this j), ← Finset.sum_filter, Finset.sum_const]
  congr 1
  rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fin]
lemma choose_two_mul (s : ℕ) : s.choose 2 * 2 = s * (s - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.div_mul_cancel (Nat.even_mul_pred_self s).two_dvd
lemma pair_count_nat :
    ∑ i : Fin s, (Finset.univ.filter (fun j => i < j)).card = s.choose 2 := by
  have h := pair_sum (s := s) (fun _ => (1 : ℕ))
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_univ, Fintype.card_fin] at h
  have h2 := choose_two_mul s
  have : (∑ i : Fin s, (Finset.univ.filter (fun j => i < j)).card) * 2 = s.choose 2 * 2 := by
    rw [h2, mul_two, h, mul_comm]
  omega
lemma pair_count (R : Type) [Semiring R] :
    ∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j => i < j), (1 : R) = (s.choose 2 : R) := by
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← Nat.cast_sum, pair_count_nat]
end Pairs
section Reals
lemma tr_real (X Y : Mat I) (hX : Xᴴ = X) (hY : Yᴴ = Y) :
    Matrix.trace (X * Y) = (((Matrix.trace (X * Y)).re : ℝ) : ℂ) := by
  have hs : star (Matrix.trace (X * Y)) = Matrix.trace (X * Y) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX, hY, Matrix.trace_mul_comm]
  apply Complex.ext
  · simp
  · simp only [Complex.ofReal_im]
    have := congrArg Complex.im hs
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
lemma herm_sq (X : Mat I) (hX : Xᴴ = X) : (X * X)ᴴ = X * X := by
  rw [Matrix.conjTranspose_mul, hX]
lemma psd_sq (X : Mat I) (hX : Xᴴ = X) : (X * X).PosSemidef := by
  have := Matrix.posSemidef_conjTranspose_mul_self X
  rwa [hX] at this
lemma real_facts (ω τ : Mat I) (hω : IsState ω) (hτ : IsState τ) :
    ∃ ra rb rc r3 rf re_ : ℝ,
      Matrix.trace (ω * ω) = ra ∧ Matrix.trace (ω * τ) = rb ∧ Matrix.trace (τ * τ) = rc ∧
      Matrix.trace (ω * (ω * ω)) = r3 ∧ Matrix.trace (ω * (ω * τ)) = rf ∧
      Matrix.trace (ω * (τ * τ)) = re_ ∧
      0 ≤ ra ∧ ra ≤ 1 ∧ 0 ≤ rb ∧ rb ≤ 1 ∧ 0 ≤ rc ∧ rc ≤ 1 ∧ re_ ≤ 1 ∧ 0 ≤ rf ∧
      hsSq (ω - τ) = ra - 2 * rb + rc ∧ 0 ≤ r3 - 2 * rf + re_ ∧
      r3 - 2 * rf + re_ ≤ ra - 2 * rb + rc := by
  have hωH : ωᴴ = ω := hω.1.isHermitian
  have hτH : τᴴ = τ := hτ.1.isHermitian
  have hω1 : (Matrix.trace ω).re = 1 := by rw [hω.2]; simp
  have hτ1 : (Matrix.trace τ).re = 1 := by rw [hτ.2]; simp
  have ha := tr_real ω ω hωH hωH
  have hb := tr_real ω τ hωH hτH
  have hc := tr_real τ τ hτH hτH
  have h3 := tr_real ω (ω * ω) hωH (herm_sq ω hωH)
  have hf : Matrix.trace (ω * (ω * τ)) = (((Matrix.trace ((ω * ω) * τ)).re : ℝ) : ℂ) := by
    rw [← Matrix.mul_assoc]; exact tr_real (ω * ω) τ (herm_sq ω hωH) hτH
  have he := tr_real ω (τ * τ) hωH (herm_sq τ hτH)
  refine ⟨_, _, _, _, _, _, ha, hb, hc, h3, hf, he, ?_⟩
  have pa := trace_psd_le ω ω hω.1 hω.1
  have pb := trace_psd_le ω τ hω.1 hτ.1
  have pc := trace_psd_le τ τ hτ.1 hτ.1
  have pe := trace_psd_le ω (τ * τ) hω.1 (psd_sq τ hτH)
  have pf := trace_psd_le (ω * ω) τ (psd_sq ω hωH) hτ.1
  set Δ := ω - τ with hΔ
  have hΔH : Δᴴ = Δ := by rw [hΔ, Matrix.conjTranspose_sub, hωH, hτH]
  have pd := trace_psd_le ω (Δ * Δ) hω.1 (psd_sq Δ hΔH)
  unfold born at pa pb pc pe pf pd
  rw [hω1, hτ1] at *
  have hD : (Matrix.trace (Δ * Δ)).re = (Matrix.trace (ω * ω)).re - 2 * (Matrix.trace (ω * τ)).re
      + (Matrix.trace (τ * τ)).re := by
    rw [hΔ, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_sub, nw1 ω τ]
    simp only [Complex.sub_re]; ring
  have hX : (Matrix.trace (ω * (Δ * Δ))).re = (Matrix.trace (ω * (ω * ω))).re
      - 2 * (Matrix.trace ((ω * ω) * τ)).re + (Matrix.trace (ω * (τ * τ))).re := by
    rw [hΔ]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, nw2 ω τ,
      Matrix.mul_assoc]
    ring
  have hsq : hsSq Δ = (Matrix.trace (Δ * Δ)).re := by unfold hsSq; rw [hΔH]
  refine ⟨pa.1, by linarith [pa.2], pb.1, by linarith [pb.2], pc.1, by linarith [pc.2],
    by nlinarith [pe.2, pc.2], pf.1, by rw [hsq, hD], by rw [← hX]; exact pd.1, ?_⟩
  rw [← hX, ← hD]; linarith [pd.2]
end Reals
section Assembly
lemma Hm_comm (τ : Mat I) (a b : Fin s) : Hm τ a b = Hm τ b a := by
  unfold Hm; rw [Equiv.swap_comm]; abel
lemma S_eq (τ : Mat I) :
    ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), Hm τ i j =
      (∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), swapRegisters (I := I) i j)
      - ((s - 1 : ℕ) : ℂ) • ∑ i, onRegister (I := I) i τ
      + ((s.choose 2 : ℂ) * Matrix.trace (τ * τ)) • (1 : Mat (Fin s → I)) := by
  have hT := pair_sum (fun i : Fin s => onRegister (I := I) i τ)
  have e : ∀ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j => i < j), Hm τ i j =
      ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (swapRegisters i j + Matrix.trace (τ * τ) • (1 : Mat (Fin s → I)))
      - ∑ j ∈ Finset.univ.filter (fun j => i < j), (onRegister i τ + onRegister j τ) := by
    intro i
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Hm, sw_mono, on_mono, on_mono, one_mono]; abel
  rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib, hT]
  have hc : ∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j => i < j),
      Matrix.trace (τ * τ) • (1 : Mat (Fin s → I)) =
        ((s.choose 2 : ℂ) * Matrix.trace (τ * τ)) • (1 : Mat (Fin s → I)) := by
    simp only [← Finset.sum_smul]
    congr 1
    rw [← pair_count ℂ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]; simp
  simp only [Finset.sum_add_distrib]
  rw [hc, Nat.cast_smul_eq_nsmul]
  abel
lemma A_eq (τ : Mat I) (hs : 2 ≤ s) :
    distanceObservable τ s = ((s.choose 2 : ℂ)⁻¹) •
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), Hm τ i j := by
  have hM : (s.choose 2 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hs).ne'
  have hM2 : (s.choose 2 : ℂ) * 2 = s * ((s - 1 : ℕ) : ℂ) := by exact_mod_cast choose_two_mul s
  have hs0 : (s : ℂ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  have e1 : (s.choose 2 : ℂ)⁻¹ * ((s - 1 : ℕ) : ℂ) = 2 / s := by
    field_simp
    linear_combination -hM2
  have e2 : (s.choose 2 : ℂ)⁻¹ * ((s.choose 2 : ℂ) * Matrix.trace (τ * τ)) =
      Matrix.trace (τ * τ) := inv_mul_cancel_left₀ hM _
  rw [S_eq, smul_add, smul_sub, smul_smul, smul_smul, e1, e2]
  unfold distanceObservable
  simp only [Finset.filter_congr_decidable]
lemma A_herm (τ : Mat I) (hτH : τᴴ = τ) : (distanceObservable τ s).IsHermitian := by
  have hc := tr_real τ τ hτH hτH
  unfold distanceObservable Matrix.IsHermitian
  rw [hc]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sum, sw_herm, on_herm _ τ hτH, Matrix.conjTranspose_one]
  congr 2
  · congr 1; simp
  · congr 1; simp
  · simp
end Assembly
section Final
variable [Nonempty I]
lemma EA (ω τ : Mat I) (hω1 : Matrix.trace ω = 1) (hs : 2 ≤ s) :
    Matrix.trace (tensorPower ω s * distanceObservable τ s) =
      Matrix.trace (ω * ω) - 2 * Matrix.trace (ω * τ) + Matrix.trace (τ * τ) := by
  have hM : (s.choose 2 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hs).ne'
  rw [A_eq τ hs, tp_mono, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum]
  have : ∀ i : Fin s, Matrix.trace (mono (fun _ => ω) 1 *
      ∑ j ∈ Finset.univ.filter (fun j => i < j), Hm τ i j) =
      ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (Matrix.trace (ω * ω) - 2 * Matrix.trace (ω * τ) + Matrix.trace (τ * τ)) := by
    intro i; rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    exact EH1 ω τ hω1 i j (ne_of_lt (by simpa using hj))
  rw [Finset.sum_congr rfl fun i _ => this i]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [← Finset.sum_mul, ← Nat.cast_sum, pair_count_nat, smul_eq_mul, inv_mul_cancel_left₀ hM]
lemma EAA (ω τ : Mat I) (hs : 2 ≤ s) :
    Matrix.trace (tensorPower ω s * (distanceObservable τ s * distanceObservable τ s)) =
      ((s.choose 2 : ℂ)⁻¹ * (s.choose 2 : ℂ)⁻¹) *
        ∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j => i < j), ∑ k : Fin s,
          ∑ l ∈ Finset.univ.filter (fun l => k < l),
          Matrix.trace (mono (fun _ => ω) 1 * (Hm τ i j * Hm τ k l)) := by
  rw [A_eq τ hs, tp_mono]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  simp_rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, Matrix.trace_sum]
lemma ind_nn (p : Prop) [Decidable p] : (0 : ℝ) ≤ if p then 1 else 0 := by
  split_ifs <;> norm_num
lemma pt_bound (ω τ : Mat I) (hω : IsState ω) (hτ : IsState τ) (i j k l : Fin s)
    (hij : i < j) (hkl : k < l) :
    (Matrix.trace (mono (fun _ => ω) 1 * (Hm τ i j * Hm τ k l))).re ≤
      hsSq (ω - τ) ^ 2 + 16 * (if k = i then (if l = j then (1 : ℝ) else 0) else 0) +
      hsSq (ω - τ) * (((if k = i then (1 : ℝ) else 0) + (if l = i then 1 else 0)) +
        ((if k = j then (1 : ℝ) else 0) + (if l = j then 1 else 0))) := by
  obtain ⟨ra, rb, rc, r3, rf, re_, ha, hb, hc, h3, hf, he, a0, a1, b0, b1, c0, c1, e1, f0, hD,
    X0, XD⟩ := real_facts ω τ hω hτ
  have hω1 := hω.2
  rw [hD]
  have hD0 : 0 ≤ ra - 2 * rb + rc := by linarith
  have v2 : ∀ a b : Fin s, a ≠ b →
      (Matrix.trace (mono (fun _ => ω) 1 * (Hm τ a b * Hm τ a b))).re ≤ 8 := by
    intro a b hab
    rw [EH2 ω τ hω1 a b hab, ha, hb, hc, hf, he]
    rw [show (1 - 4 * (rf : ℂ) + 2 * (rc : ℂ) * (ra : ℂ) + 2 * (re_ : ℂ) + 2 * (rb : ℂ) ^ 2
        - 4 * (rc : ℂ) * (rb : ℂ) + (rc : ℂ) ^ 2 : ℂ) =
        ((1 - 4 * rf + 2 * rc * ra + 2 * re_ + 2 * rb ^ 2 - 4 * rc * rb + rc ^ 2 : ℝ) : ℂ) by
        push_cast; ring, Complex.ofReal_re]
    nlinarith [mul_nonneg c0 a0, mul_le_one₀ c1 a0 a1, mul_le_one₀ b1 b0 b1,
      mul_le_one₀ c1 c0 c1, mul_nonneg c0 b0]
  have v3 : ∀ a b c : Fin s, a ≠ b → a ≠ c → b ≠ c →
      (Matrix.trace (mono (fun _ => ω) 1 * (Hm τ a b * Hm τ b c))).re ≤
        (ra - 2 * rb + rc) ^ 2 + (ra - 2 * rb + rc) := by
    intro a b c hab hac hbc
    rw [EH3 ω τ hω1 a b c hab hac hbc, ha, hb, hc, h3, hf, he]
    rw [show ((r3 : ℂ) - 2 * (rf : ℂ) + (re_ : ℂ) - 2 * (ra : ℂ) * (rb : ℂ) + 3 * (rb : ℂ) ^ 2
        + 2 * (rc : ℂ) * (ra : ℂ) - 4 * (rc : ℂ) * (rb : ℂ) + (rc : ℂ) ^ 2 : ℂ) =
        ((r3 - 2 * rf + re_ - 2 * ra * rb + 3 * rb ^ 2 + 2 * rc * ra - 4 * rc * rb + rc ^ 2
          : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    nlinarith [sq_nonneg (ra - rb)]
  have v4 : ∀ a b c d : Fin s, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      (Matrix.trace (mono (fun _ => ω) 1 * (Hm τ a b * Hm τ c d))).re =
        (ra - 2 * rb + rc) ^ 2 := by
    intro a b c d hab hac had hbc hbd hcd
    rw [EH4 ω τ hω1 a b c d hab hac had hbc hbd hcd, ha, hb, hc]
    rw [show ((ra : ℂ) - 2 * (rb : ℂ) + (rc : ℂ)) ^ 2 = (((ra - 2 * rb + rc) ^ 2 : ℝ) : ℂ) by
      push_cast; ring, Complex.ofReal_re]
  have n1 := ind_nn (k = i)
  have n2 := ind_nn (l = i)
  have n3 := ind_nn (k = j)
  have n4 := ind_nn (l = j)
  have nδ : (0 : ℝ) ≤ (if k = i then (if l = j then (1 : ℝ) else 0) else 0) := by
    split_ifs <;> norm_num
  have hsq := sq_nonneg (ra - 2 * rb + rc)
  by_cases hki : k = i
  · subst hki
    by_cases hlj : l = j
    · subst hlj
      have hv := v2 k l hij.ne
      have hδ : (if k = k then (if l = l then (1 : ℝ) else 0) else 0) = 1 := by simp
      rw [hδ]
      nlinarith [mul_nonneg hD0 (add_nonneg (add_nonneg n1 n2) (add_nonneg n3 n4))]
    · rw [Hm_comm τ k j]
      have hv := v3 j k l hij.ne' (fun h => hlj h.symm) hkl.ne
      have h1 : (if k = k then (1 : ℝ) else 0) = 1 := if_pos rfl
      have hI : (1 : ℝ) ≤ ((if k = k then (1 : ℝ) else 0) + (if l = k then 1 else 0)) +
          ((if k = j then (1 : ℝ) else 0) + (if l = j then 1 else 0)) := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hI hD0]
  · by_cases hkj : k = j
    · subst hkj
      have hv := v3 i k l hij.ne (ne_of_lt (hij.trans hkl)) hkl.ne
      have h1 : (if k = k then (1 : ℝ) else 0) = 1 := if_pos rfl
      have hI : (1 : ℝ) ≤ ((if k = i then (1 : ℝ) else 0) + (if l = i then 1 else 0)) +
          ((if k = k then (1 : ℝ) else 0) + (if l = k then 1 else 0)) := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hI hD0]
    · by_cases hli : l = i
      · subst hli
        rw [Hm_comm τ l j, Hm_comm τ k l]
        have hv := v3 j l k hij.ne' (fun h => hkj h.symm) (fun h => hki h.symm)
        have h1 : (if l = l then (1 : ℝ) else 0) = 1 := if_pos rfl
        have hI : (1 : ℝ) ≤ ((if k = l then (1 : ℝ) else 0) + (if l = l then 1 else 0)) +
            ((if k = j then (1 : ℝ) else 0) + (if l = j then 1 else 0)) := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hI hD0]
      · by_cases hlj : l = j
        · subst hlj
          rw [Hm_comm τ k l]
          have hv := v3 i l k hij.ne (fun h => hki h.symm) (fun h => hkj h.symm)
          have h1 : (if l = l then (1 : ℝ) else 0) = 1 := if_pos rfl
          have hI : (1 : ℝ) ≤ ((if k = i then (1 : ℝ) else 0) + (if l = i then 1 else 0)) +
              ((if k = l then (1 : ℝ) else 0) + (if l = l then 1 else 0)) := by linarith
          nlinarith [mul_le_mul_of_nonneg_left hI hD0]
        · have hv := v4 i j k l hij.ne (fun h => hki h.symm) (fun h => hli h.symm)
            (fun h => hkj h.symm) (fun h => hlj h.symm) hkl.ne
          nlinarith [mul_nonneg hD0 (add_nonneg (add_nonneg n1 n2) (add_nonneg n3 n4))]
end Final
section Main
variable [Nonempty I]
lemma inner_bound (ω τ : Mat I) (hω : IsState ω) (hτ : IsState τ) (i j : Fin s) (hij : i < j) :
    ∑ k : Fin s, ∑ l ∈ Finset.univ.filter (fun l => k < l),
      (Matrix.trace (mono (fun _ => ω) 1 * (Hm τ i j * Hm τ k l))).re ≤
      (s.choose 2 : ℝ) * hsSq (ω - τ) ^ 2 + 16 + hsSq (ω - τ) * (2 * ((s - 1 : ℕ) : ℝ)) := by
  set D := hsSq (ω - τ) with hD
  calc _ ≤ ∑ k : Fin s, ∑ l ∈ Finset.univ.filter (fun l => k < l),
        (D ^ 2 + 16 * (if k = i then (if l = j then (1 : ℝ) else 0) else 0) +
          D * (((if k = i then (1 : ℝ) else 0) + (if l = i then 1 else 0)) +
            ((if k = j then (1 : ℝ) else 0) + (if l = j then 1 else 0)))) := by
        refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l hl => ?_
        exact pt_bound ω τ hω hτ i j k l hij (by simpa using hl)
    _ = ∑ k : Fin s, ∑ l ∈ Finset.univ.filter (fun l => k < l), D ^ 2 +
        16 * ∑ k : Fin s, ∑ l ∈ Finset.univ.filter (fun l => k < l),
          (if k = i then (if l = j then (1 : ℝ) else 0) else 0) +
        D * (∑ k : Fin s, ∑ l ∈ Finset.univ.filter (fun l => k < l),
            ((if k = i then (1 : ℝ) else 0) + (if l = i then 1 else 0)) +
          ∑ k : Fin s, ∑ l ∈ Finset.univ.filter (fun l => k < l),
            ((if k = j then (1 : ℝ) else 0) + (if l = j then 1 else 0))) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_add]
    _ = _ := by
        have q1 : ∑ k : Fin s, ∑ l ∈ Finset.univ.filter (fun l => k < l), D ^ 2 =
            (s.choose 2 : ℝ) * D ^ 2 := by
          rw [← pair_count ℝ, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]; simp
        have q2 : ∑ k : Fin s, ∑ l ∈ Finset.univ.filter (fun l => k < l),
            (if k = i then (if l = j then (1 : ℝ) else 0) else 0) = 1 := by
          rw [Finset.sum_eq_single i]
          · simp [hij]
          · intro k _ hk; simp [hk]
          · intro h; exact absurd (Finset.mem_univ i) h
        have q3 : ∀ x : Fin s, ∑ k : Fin s, ∑ l ∈ Finset.univ.filter (fun l => k < l),
            ((if k = x then (1 : ℝ) else 0) + (if l = x then 1 else 0)) = ((s - 1 : ℕ) : ℝ) := by
          intro x
          have := pair_sum (fun y : Fin s => if y = x then (1 : ℝ) else 0)
          rw [this]; simp
        rw [q1, q2, q3, q3]; ring
lemma total_bound (ω τ : Mat I) (hω : IsState ω) (hτ : IsState τ) :
    ∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j => i < j), ∑ k : Fin s,
      ∑ l ∈ Finset.univ.filter (fun l => k < l),
        (Matrix.trace (mono (fun _ => ω) 1 * (Hm τ i j * Hm τ k l))).re ≤
      (s.choose 2 : ℝ) * ((s.choose 2 : ℝ) * hsSq (ω - τ) ^ 2 + 16 +
        hsSq (ω - τ) * (2 * ((s - 1 : ℕ) : ℝ))) := by
  calc _ ≤ ∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        ((s.choose 2 : ℝ) * hsSq (ω - τ) ^ 2 + 16 + hsSq (ω - τ) * (2 * ((s - 1 : ℕ) : ℝ))) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
        exact inner_bound ω τ hω hτ i j (by simpa using hj)
    _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        rw [← Finset.sum_mul, ← Nat.cast_sum, pair_count_nat]
theorem main (s : ℕ) (hs : 2 ≤ s) (ω τ : Mat I) (hω : IsState ω) (hτ : IsState τ) :
    let A := distanceObservable τ s
    let ρ := tensorPower ω s
    let D := hsSq (ω - τ)
    A.IsHermitian ∧
    (∀ j, (spectralProjection A j).PosSemidef) ∧
    (∑ j, spectralProjection A j) = 1 ∧
    (∀ j, 0 ≤ spectralWeight A ρ j) ∧
    (∑ j, spectralWeight A ρ j) = 1 ∧
    spectralMean A ρ = D ∧
    spectralVariance A ρ ≤ 4*D/(s : ℝ) + 32/((s : ℝ)*(s-1 : ℕ)) ∧
    4*D/(s : ℝ) + 32/((s : ℝ)*(s-1 : ℕ)) ≤ 4*D/(s : ℝ) + 64/(s : ℝ)^2 := by
  intro A ρ D
  have hA : A.IsHermitian := A_herm τ hτ.1.isHermitian
  have hρ : IsState ρ := tp_state ω hω
  obtain ⟨ra, rb, rc, r3, rf, re_, ha, hb, hc, h3, hf, he, a0, a1, b0, b1, c0, c1, e1, f0, hD,
    X0, XD⟩ := real_facts ω τ hω hτ
  have hD0 : 0 ≤ D := by rw [show D = hsSq (ω - τ) from rfl, hD]; linarith
  have hmean : born ρ A = D := by
    unfold born
    rw [EA ω τ hω.2 hs, ha, hb, hc,
      show (ra : ℂ) - 2 * (rb : ℂ) + (rc : ℂ) = ((ra - 2 * rb + rc : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re, show D = hsSq (ω - τ) from rfl, hD]
  have hM0 : (0 : ℝ) < s.choose 2 := by exact_mod_cast Nat.choose_pos hs
  have hm : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ s)]; simp
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hM2 : (s.choose 2 : ℝ) * 2 = s * ((s - 1 : ℕ) : ℝ) := by exact_mod_cast choose_two_mul s
  have hAA : born ρ (A * A) = ((s.choose 2 : ℝ)⁻¹ * (s.choose 2 : ℝ)⁻¹) *
      ∑ i : Fin s, ∑ j ∈ Finset.univ.filter (fun j => i < j), ∑ k : Fin s,
        ∑ l ∈ Finset.univ.filter (fun l => k < l),
          (Matrix.trace (mono (fun _ => ω) 1 * (Hm τ i j * Hm τ k l))).re := by
    unfold born
    rw [EAA ω τ hs, show ((s.choose 2 : ℂ)⁻¹ * (s.choose 2 : ℂ)⁻¹) =
      (((s.choose 2 : ℝ)⁻¹ * (s.choose 2 : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul]
    simp only [Complex.re_sum]
  have hT := total_bound (s := s) ω τ hω hτ
  have hvar : born ρ (A * A) - D ^ 2 ≤ 4*D/(s : ℝ) + 32/((s : ℝ)*(s-1 : ℕ)) := by
    rw [hAA]
    have hc0 : 0 ≤ (s.choose 2 : ℝ)⁻¹ * (s.choose 2 : ℝ)⁻¹ := by positivity
    have := mul_le_mul_of_nonneg_left hT hc0
    have key : (s.choose 2 : ℝ)⁻¹ * (s.choose 2 : ℝ)⁻¹ * ((s.choose 2 : ℝ) *
        ((s.choose 2 : ℝ) * D ^ 2 + 16 + D * (2 * ((s - 1 : ℕ) : ℝ)))) - D ^ 2 =
        4*D/(s : ℝ) + 32/((s : ℝ)*(s-1 : ℕ)) := by
      have hM : (s.choose 2 : ℝ) = s * ((s - 1 : ℕ) : ℝ) / 2 := by linarith
      have hm0 : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := by rw [hm]; linarith
      rw [hM]
      field_simp
      ring
    linarith
  refine ⟨hA, proj_psd A hA, proj_sum A hA, weight_nonneg A ρ hA hρ.1, weight_sum A ρ hA hρ,
    by rw [mean_eq A ρ hA, hmean], by rw [variance_eq A ρ hA hρ, hmean]; exact hvar, ?_⟩
  have hs0 : (0 : ℝ) < s := by linarith
  have hm0 : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := by rw [hm]; linarith
  have : 32 / ((s : ℝ) * ((s - 1 : ℕ) : ℝ)) ≤ 64 / (s : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), hm]
    nlinarith
  linarith
end Main
end SEaux
open CliffordCert.Optimal
attribute [local instance] Classical.propDecidable Classical.decEq
theorem solution (r s : ℕ) (hr : 1 ≤ r) (hs : 2 ≤ s)
    (ω τ : Mat (Fin r)) (hω : IsState ω) (hτ : IsState τ) :
    let A := distanceObservable τ s
    let ρ := tensorPower ω s
    let D := hsSq (ω - τ)
    A.IsHermitian ∧
    (∀ j, (spectralProjection A j).PosSemidef) ∧
    (∑ j, spectralProjection A j) = 1 ∧
    (∀ j, 0 ≤ spectralWeight A ρ j) ∧
    (∑ j, spectralWeight A ρ j) = 1 ∧
    spectralMean A ρ = D ∧
    spectralVariance A ρ ≤ 4*D/(s : ℝ) + 32/((s : ℝ)*(s-1 : ℕ)) ∧
    4*D/(s : ℝ) + 32/((s : ℝ)*(s-1 : ℕ)) ≤ 4*D/(s : ℝ) + 64/(s : ℝ)^2 := by
  haveI : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
  exact SEaux.main s hs ω τ hω hτ
