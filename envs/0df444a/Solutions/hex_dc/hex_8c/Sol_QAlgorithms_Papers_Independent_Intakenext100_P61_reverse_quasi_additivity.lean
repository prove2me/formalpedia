-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P61.reverse_quasi_additivity
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:44:00.401235+00:00
-- url     : https://prove2.me/submissions/c1591165-f1fd-4db6-a2ea-64860684db16

import Definitions.hex_12.hex_a4.Def_QAlgorithms_Papers_Independent_Intakenext100_P61

noncomputable section

open scoped Matrix ComplexConjugate

open QAlgorithms.Papers.Independent.Information100.P63 (logTwo)

open QAlgorithms.Papers.Independent.Dependency50.P35 (supportRank)

open QAlgorithms.Papers.Independent.Bridge50.P40 (entropyInfinity)

open QAlgorithms.Papers.Independent.Information100.P53 (fidelity)

open QAlgorithms.Papers.Independent.Intakenext100.P61

open QAlgorithms

open scoped ComplexOrder

attribute [local instance] Classical.propDecidable

namespace H21

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

lemma logTwo_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : logTwo (x * y) = logTwo x + logTwo y := by
  unfold logTwo; rw [Real.log_mul hx.ne' hy.ne']; ring

lemma logTwo_le {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : logTwo x ≤ logTwo y := by
  unfold logTwo
  exact div_le_div_of_nonneg_right (Real.log_le_log hx h) (Real.log_pos (by norm_num)).le

lemma logTwo_lt {x y : ℝ} (hx : 0 < x) (h : x < y) : logTwo x < logTwo y := by
  unfold logTwo
  exact div_lt_div_of_pos_right (Real.log_lt_log hx h) (Real.log_pos (by norm_num))

lemma logTwo_one : logTwo 1 = 0 := by simp [logTwo]

lemma asc_eq (rho : Matrix I I ℂ) (h : rho.IsHermitian) :
    ∃ g : Fin (Fintype.card I) ≃ I, ∀ k, ascEigenvalues rho k = h.eigenvalues (g k) := by
  refine ⟨Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin _)), fun k => ?_⟩
  simp [ascEigenvalues, h, Matrix.IsHermitian.eigenvalues]

lemma asc_nonneg (rho : Matrix I I ℂ) (h : rho.PosSemidef) (k) : 0 ≤ ascEigenvalues rho k := by
  obtain ⟨g, hg⟩ := asc_eq rho h.1
  rw [hg]; exact h.eigenvalues_nonneg _

lemma asc_sum (rho : Matrix I I ℂ) (h : IsDensityMatrix rho) : ∑ k, ascEigenvalues rho k = 1 := by
  obtain ⟨g, hg⟩ := asc_eq rho h.1.1
  simp_rw [hg]
  rw [Equiv.sum_comp g]
  have := h.2.symm.trans h.1.1.trace_eq_sum_eigenvalues
  have h2 := congrArg Complex.re this
  simp at h2
  exact h2.symm

lemma support_sum (rho : Matrix I I ℂ) (h : IsDensityMatrix rho) :
    ∑ k ∈ spectralSupport rho, ascEigenvalues rho k = 1 := by
  rw [← asc_sum rho h]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ hk
  have := asc_nonneg rho h.1 k
  simp [spectralSupport] at hk
  linarith

lemma support_nonempty (rho : Matrix I I ℂ) (h : IsDensityMatrix rho) :
    (spectralSupport rho).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have := support_sum rho h
  rw [hne] at this; simp at this

lemma support_card (rho : Matrix I I ℂ) (h : rho.PosSemidef) :
    (spectralSupport rho).card = supportRank rho := by
  obtain ⟨g, hg⟩ := asc_eq rho h.1
  have h1 : supportRank rho = rho.rank := rfl
  rw [h1, h.1.rank_eq_card_non_zero_eigs, spectralSupport, ← Fintype.card_subtype]
  apply Fintype.card_congr
  refine g.subtypeEquiv fun k => ?_
  rw [hg]
  have := h.eigenvalues_nonneg (g k)
  constructor
  · intro h; exact h.ne'
  · intro h'; exact lt_of_le_of_ne this (Ne.symm h')

lemma mem_support_pos {rho : Matrix I I ℂ} {k} (hk : k ∈ spectralSupport rho) :
    0 < ascEigenvalues rho k := by
  simpa [spectralSupport] using hk

lemma support_max (rho : Matrix I I ℂ) (h : IsDensityMatrix rho) :
    finiteMax (spectralSupport rho) (ascEigenvalues rho) = sSup (Set.range h.1.1.eigenvalues) := by
  obtain ⟨g, hg⟩ := asc_eq rho h.1.1
  have hne := support_nonempty rho h
  have hbdd : BddAbove (Set.range h.1.1.eigenvalues) := (Set.finite_range _).bddAbove
  rw [finiteMax, dif_pos hne]
  apply le_antisymm
  · apply Finset.sup'_le
    intro k _
    rw [hg]
    exact le_csSup hbdd ⟨_, rfl⟩
  · obtain ⟨k0, hk0⟩ := hne
    have : Nonempty I := ⟨g k0⟩
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨i, rfl⟩
    by_cases hi : g.symm i ∈ spectralSupport rho
    · have := Finset.le_sup' (ascEigenvalues rho) hi
      rw [hg] at this; simpa using this
    · have h1 : ascEigenvalues rho (g.symm i) ≤ 0 := by
        simpa [spectralSupport] using hi
      rw [hg] at h1; simp at h1
      have h2 := Finset.le_sup' (ascEigenvalues rho) hk0
      have h3 := mem_support_pos hk0
      linarith

lemma entropyInfinity_eq (rho : Matrix I I ℂ) (h : IsDensityMatrix rho) :
    entropyInfinity rho = -logTwo (finiteMax (spectralSupport rho) (ascEigenvalues rho)) := by
  rw [support_max rho h, entropyInfinity, dif_pos h.1.1]
  simp [logTwo, Real.logb]

/-- mass of a subset is at most card * max -/
lemma mass_le (r : Fin (Fintype.card I) → ℝ) (s : Finset (Fin (Fintype.card I))) :
    ∑ i ∈ s, r i ≤ (s.card : ℝ) * finiteMax s r := by
  unfold finiteMax
  split_ifs with hs
  · calc ∑ i ∈ s, r i ≤ ∑ i ∈ s, s.sup' hs r := Finset.sum_le_sum fun i hi => Finset.le_sup' r hi
      _ = _ := by simp
  · rw [Finset.not_nonempty_iff_eq_empty] at hs; simp [hs]

lemma finiteMax_pos {rho : Matrix I I ℂ} {s : Finset (Fin (Fintype.card I))}
    (hs : s ⊆ spectralSupport rho) (hne : s.Nonempty) : 0 < finiteMax s (ascEigenvalues rho) := by
  rw [finiteMax, dif_pos hne]
  obtain ⟨k, hk⟩ := hne
  exact lt_of_lt_of_le (mem_support_pos (hs hk)) (Finset.le_sup' _ hk)

lemma support_mem_ret (rho : Matrix I I ℂ) (h : IsDensityMatrix rho) {e : ℝ} (he : 0 ≤ e) :
    spectralSupport rho ∈ spectralRetentions rho e := by
  simp [spectralRetentions, support_sum rho h, he]

lemma ret_props {rho : Matrix I I ℂ} {e : ℝ} (he : e < 1) {s}
    (hs : s ∈ spectralRetentions rho e) :
    s ⊆ spectralSupport rho ∧ s.Nonempty ∧ 1 - e ≤ ∑ i ∈ s, ascEigenvalues rho i := by
  simp only [spectralRetentions, Finset.mem_filter, Finset.mem_powerset] at hs
  refine ⟨hs.1, ?_, hs.2⟩
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  have := hs.2
  rw [hne] at this; simp at this; linarith

lemma ret_zero (rho : Matrix I I ℂ) (h : IsDensityMatrix rho) :
    spectralRetentions rho 0 = {spectralSupport rho} := by
  ext s
  simp only [Finset.mem_singleton]
  constructor
  · intro hs
    obtain ⟨h1, -, h3⟩ := ret_props (by norm_num) hs
    by_contra hne
    obtain ⟨k, hk, hks⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨h1, hne⟩)
    have : ∑ i ∈ s, ascEigenvalues rho i < ∑ i ∈ spectralSupport rho, ascEigenvalues rho i :=
      Finset.sum_lt_sum_of_subset h1 hk hks (mem_support_pos hk)
        (fun j _ _ => asc_nonneg rho h.1 j)
    rw [support_sum rho h] at this
    linarith
  · rintro rfl; exact support_mem_ret rho h le_rfl

end H21

namespace H21

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

lemma finiteMin_ge {α : Type} [DecidableEq α] (S : Finset α) (f : α → ℝ) (c : ℝ)
    (hne : S.Nonempty) (h : ∀ s ∈ S, c ≤ f s) : c ≤ finiteMin S f := by
  rw [finiteMin, dif_pos hne]; exact (Finset.le_inf'_iff _ _).mpr h

lemma finiteMin_le {α : Type} [DecidableEq α] {S : Finset α} (f : α → ℝ) {s : α}
    (hs : s ∈ S) : finiteMin S f ≤ f s := by
  rw [finiteMin, dif_pos ⟨s, hs⟩]; exact Finset.inf'_le _ hs

lemma finiteMin_mem {α : Type} [DecidableEq α] {S : Finset α} (f : α → ℝ)
    (hne : S.Nonempty) : ∃ s ∈ S, finiteMin S f = f s := by
  rw [finiteMin, dif_pos hne]; exact Finset.exists_mem_eq_inf' hne f

lemma ret_val_ge {rho : Matrix I I ℂ} {e : ℝ} (he : e < 1) {s}
    (hs : s ∈ spectralRetentions rho e) :
    1 - e ≤ (s.card : ℝ) * finiteMax s (ascEigenvalues rho) :=
  (ret_props he hs).2.2.trans (mass_le _ s)

lemma ret_mono {rho : Matrix I I ℂ} {e e' : ℝ} (h : e ≤ e') :
    spectralRetentions rho e ⊆ spectralRetentions rho e' := by
  intro s hs
  simp only [spectralRetentions, Finset.mem_filter] at hs ⊢
  exact ⟨hs.1, by linarith⟩

end H21

namespace H21

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

open Polynomial in
lemma kron_charpoly (A : Matrix I I ℂ) (B : Matrix J J ℂ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    (Matrix.kronecker A B).charpoly =
      ∏ p : I × J, (X - C ((hA.eigenvalues p.1 : ℂ) * (hB.eigenvalues p.2 : ℂ))) := by
  set U : Matrix I I ℂ := (hA.eigenvectorUnitary : Matrix I I ℂ) with hU
  set V : Matrix J J ℂ := (hB.eigenvectorUnitary : Matrix J J ℂ) with hV
  set D : Matrix I I ℂ := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) with hD
  set E : Matrix J J ℂ := Matrix.diagonal (fun i => (hB.eigenvalues i : ℂ)) with hE
  have eA : A = U * D * star U := by
    conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  have eB : B = V * E * star V := by
    conv_lhs => rw [hB.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  have hUU : star U * U = 1 := by
    rw [hU]; exact Unitary.coe_star_mul_self _
  have hVV : star V * V = 1 := by
    rw [hV]; exact Unitary.coe_star_mul_self _
  have e1 : Matrix.kronecker A B =
      Matrix.kronecker U V * (Matrix.kronecker D E * Matrix.kronecker (star U) (star V)) := by
    rw [eA, eB]
    simp only [Matrix.kronecker, ← Matrix.mul_kronecker_mul, Matrix.mul_assoc]
  have e2 : Matrix.kronecker (star U) (star V) * Matrix.kronecker U V = 1 := by
    simp only [Matrix.kronecker]
    rw [← Matrix.mul_kronecker_mul, hUU, hVV, Matrix.one_kronecker_one]
  rw [e1, Matrix.charpoly_mul_comm, Matrix.mul_assoc, e2, Matrix.mul_one]
  have e3 : Matrix.kronecker D E = Matrix.diagonal
      (fun p : I × J => (hA.eigenvalues p.1 : ℂ) * (hB.eigenvalues p.2 : ℂ)) := by
    rw [hD, hE]; simp only [Matrix.kronecker]; rw [Matrix.diagonal_kronecker_diagonal]
  rw [e3, Matrix.charpoly_diagonal]

lemma kron_spec (A : Matrix I I ℂ) (B : Matrix J J ℂ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hK : (Matrix.kronecker A B).IsHermitian) :
    Multiset.map hK.eigenvalues Finset.univ.val =
      Multiset.map (fun p : I × J => hA.eigenvalues p.1 * hB.eigenvalues p.2) Finset.univ.val := by
  have h1 := hK.roots_charpoly_eq_eigenvalues
  rw [kron_charpoly A B hA hB, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun p _ => Polynomial.X_sub_C_ne_zero _)] at h1
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at h1
  have h2 := congrArg (Multiset.map Complex.re) h1
  simp only [Multiset.map_map] at h2
  rw [show (Complex.re ∘ (RCLike.ofReal ∘ hK.eigenvalues) : I × J → ℝ) = hK.eigenvalues from by
    ext p; simp] at h2
  rw [← h2]
  apply Multiset.map_congr rfl
  intro p _
  simp

lemma range_eq_of_map_eq {α : Type} [Fintype α] (f g : α → ℝ)
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    Set.range f = Set.range g := by
  ext x
  have := congrArg (fun m => x ∈ m) h
  simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, eq_iff_iff] at this
  exact this

lemma card_ne_zero_eq_of_map_eq {α : Type} [Fintype α] (f g : α → ℝ)
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    Fintype.card {i // f i ≠ 0} = Fintype.card {i // g i ≠ 0} := by
  have key : ∀ k : α → ℝ, Fintype.card {i // k i ≠ 0} =
      Multiset.card (Multiset.filter (fun x : ℝ => x ≠ 0) (Multiset.map k Finset.univ.val)) := by
    intro k
    rw [Fintype.card_subtype, Multiset.filter_map, Multiset.card_map]
    rfl
  rw [key, key, h]

lemma sSup_mul (a : I → ℝ) (b : J → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    [Nonempty I] [Nonempty J] :
    sSup (Set.range fun p : I × J => a p.1 * b p.2) = sSup (Set.range a) * sSup (Set.range b) := by
  have ba : BddAbove (Set.range a) := (Set.finite_range _).bddAbove
  have bb : BddAbove (Set.range b) := (Set.finite_range _).bddAbove
  have bab : BddAbove (Set.range fun p : I × J => a p.1 * b p.2) := (Set.finite_range _).bddAbove
  obtain ⟨i0, hi0⟩ := (Set.range_nonempty a).csSup_mem (Set.finite_range a)
  obtain ⟨j0, hj0⟩ := (Set.range_nonempty b).csSup_mem (Set.finite_range b)
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨p, rfl⟩
    exact mul_le_mul (le_csSup ba ⟨_, rfl⟩) (le_csSup bb ⟨_, rfl⟩) (hb _)
      ((ha p.1).trans (le_csSup ba ⟨_, rfl⟩))
  · rw [← hi0, ← hj0]
    exact le_csSup bab ⟨(i0, j0), rfl⟩

lemma kron_density (rho : Matrix I I ℂ) (sigma : Matrix J J ℂ)
    (hrho : IsDensityMatrix rho) (hsigma : IsDensityMatrix sigma) :
    IsDensityMatrix (Matrix.kronecker rho sigma) := by
  refine ⟨hrho.1.kronecker hsigma.1, ?_⟩
  simp only [Matrix.kronecker]
  rw [Matrix.trace_kronecker, hrho.2, hsigma.2, mul_one]

lemma spread_eq (rho : Matrix I I ℂ) (h : IsDensityMatrix rho) :
    spread rho = logTwo (rho.rank : ℝ) + logTwo (sSup (Set.range h.1.1.eigenvalues)) := by
  unfold spread entropyZero entropyInfinity
  rw [dif_pos h.1.1]
  have : supportRank rho = rho.rank := rfl
  rw [this]
  simp [logTwo, Real.logb]

lemma rank_pos' (rho : Matrix I I ℂ) (h : IsDensityMatrix rho) : (0 : ℝ) < (rho.rank : ℝ) := by
  have : supportRank rho = rho.rank := rfl
  rw [← this, ← support_card rho h.1]
  exact_mod_cast Finset.card_pos.mpr (support_nonempty rho h)

lemma sup_pos' (rho : Matrix I I ℂ) (h : IsDensityMatrix rho) :
    0 < sSup (Set.range h.1.1.eigenvalues) := by
  rw [← support_max rho h]
  exact finiteMax_pos (Finset.Subset.refl _) (support_nonempty rho h)

lemma nonempty_of_density (rho : Matrix I I ℂ) (h : IsDensityMatrix rho) : Nonempty I := by
  obtain ⟨k, _⟩ := support_nonempty rho h
  exact Fintype.card_pos_iff.mp (Fin.pos k)

lemma kron_spread (rho : Matrix I I ℂ) (sigma : Matrix J J ℂ)
    (hrho : IsDensityMatrix rho) (hsigma : IsDensityMatrix sigma) :
    spread (Matrix.kronecker rho sigma) = spread rho + spread sigma := by
  have hK := kron_density rho sigma hrho hsigma
  have hspec := kron_spec rho sigma hrho.1.1 hsigma.1.1 hK.1.1
  have := nonempty_of_density rho hrho
  have := nonempty_of_density sigma hsigma
  rw [spread_eq _ hK, spread_eq _ hrho, spread_eq _ hsigma]
  rw [range_eq_of_map_eq _ _ hspec, sSup_mul _ _ hrho.1.eigenvalues_nonneg hsigma.1.eigenvalues_nonneg,
    logTwo_mul (sup_pos' rho hrho) (sup_pos' sigma hsigma)]
  have hr : (Matrix.kronecker rho sigma).rank = rho.rank * sigma.rank := by
    rw [hK.1.1.rank_eq_card_non_zero_eigs, card_ne_zero_eq_of_map_eq _ _ hspec,
      hrho.1.1.rank_eq_card_non_zero_eigs, hsigma.1.1.rank_eq_card_non_zero_eigs]
    rw [Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype, ← Finset.card_product]
    congr 1
    ext p
    simp [mul_ne_zero_iff]
  rw [hr, Nat.cast_mul, logTwo_mul (rank_pos' rho hrho) (rank_pos' sigma hsigma)]
  ring

end H21

namespace H21

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

lemma exists_equiv_of_map_eq {α β : Type} [Fintype α] [Fintype β] (f : α → ℝ) (g : β → ℝ)
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    ∃ e : α ≃ β, ∀ a, g (e a) = f a := by
  have key : ∀ (c : ℝ) {γ : Type} [Fintype γ] (k : γ → ℝ), Fintype.card {a // k a = c} =
      Multiset.count c (Multiset.map k Finset.univ.val) := by
    intro c γ _ k
    rw [Multiset.count_map, Fintype.card_subtype, Finset.card]
    congr 1
    simp only [Finset.filter_val]
    apply Multiset.filter_congr
    intro x _
    exact eq_comm
  have hc : ∀ c : ℝ, Nonempty ({a // f a = c} ≃ {b // g b = c}) := by
    intro c
    apply Fintype.card_eq.mp
    rw [key c f, key c g, h]
  exact ⟨Equiv.ofFiberEquiv fun c => (hc c).some, fun a => Equiv.ofFiberEquiv_map _ a⟩

lemma kron_equiv (tau : Matrix I I ℂ) (omega : Matrix J J ℂ) (ht : tau.PosSemidef)
    (ho : omega.PosSemidef) :
    ∃ Φ : Fin (Fintype.card I) × Fin (Fintype.card J) ≃ Fin (Fintype.card (I × J)),
      ∀ k l, ascEigenvalues (Matrix.kronecker tau omega) (Φ (k, l)) =
        ascEigenvalues tau k * ascEigenvalues omega l := by
  have hK : (Matrix.kronecker tau omega).PosSemidef := ht.kronecker ho
  obtain ⟨gA, hgA⟩ := asc_eq tau ht.1
  obtain ⟨gB, hgB⟩ := asc_eq omega ho.1
  obtain ⟨gK, hgK⟩ := asc_eq (Matrix.kronecker tau omega) hK.1
  obtain ⟨e, he⟩ := exists_equiv_of_map_eq _ _ (kron_spec tau omega ht.1 ho.1 hK.1).symm
  refine ⟨(gA.prodCongr gB).trans (e.trans gK.symm), fun k l => ?_⟩
  rw [hgK, hgA, hgB]
  have := he (gA k, gB l)
  simpa using this

lemma le_finiteMax {n : ℕ} (r : Fin n → ℝ) {s : Finset (Fin n)} {k} (hk : k ∈ s) :
    r k ≤ finiteMax s r := by
  rw [finiteMax, dif_pos ⟨k, hk⟩]; exact Finset.le_sup' _ hk

lemma finiteMax_le {n : ℕ} (r : Fin n → ℝ) {s : Finset (Fin n)} (hne : s.Nonempty) {c : ℝ}
    (h : ∀ k ∈ s, r k ≤ c) : finiteMax s r ≤ c := by
  rw [finiteMax, dif_pos hne]; exact Finset.sup'_le _ _ h

lemma finiteMax_mem {n : ℕ} (r : Fin n → ℝ) {s : Finset (Fin n)} (hne : s.Nonempty) :
    ∃ k ∈ s, finiteMax s r = r k := by
  rw [finiteMax, dif_pos hne]; exact Finset.exists_mem_eq_sup' hne r

lemma smoothSpread_pos_arg {rho : Matrix I I ℂ} (h : IsDensityMatrix rho) {e : ℝ} (he0 : 0 ≤ e)
    (he : e < 1) : 1 - e ≤ finiteMin (spectralRetentions rho e) fun s =>
      (s.card : ℝ) * finiteMax s (ascEigenvalues rho) :=
  finiteMin_ge _ _ _ ⟨_, support_mem_ret rho h he0⟩ fun s hs => ret_val_ge he hs

end H21

open H21 in
theorem solution {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (tau : Matrix I I ℂ) (omega : Matrix J J ℂ)
    (htau : IsDensityMatrix tau) (homega : IsDensityMatrix omega)
    (epsilon : ℝ) (hzero : 0 ≤ epsilon) (hone : 2 * epsilon < 1) :
    smoothSpread (Matrix.kronecker tau omega) (2 * epsilon) ≤
    smoothSpread tau epsilon + smoothSpread omega epsilon := by
  have he1 : epsilon < 1 := by linarith
  have hK := kron_density tau omega htau homega
  obtain ⟨Φ, hΦ⟩ := kron_equiv tau omega htau.1 homega.1
  obtain ⟨s, hs, es⟩ := finiteMin_mem (fun s : Finset (Fin (Fintype.card I)) =>
      (s.card : ℝ) * finiteMax s (ascEigenvalues tau)) ⟨_, support_mem_ret tau htau hzero⟩
  obtain ⟨t, ht, et⟩ := finiteMin_mem (fun s : Finset (Fin (Fintype.card J)) =>
      (s.card : ℝ) * finiteMax s (ascEigenvalues omega)) ⟨_, support_mem_ret omega homega hzero⟩
  obtain ⟨hs1, hs2, hs3⟩ := ret_props he1 hs
  obtain ⟨ht1, ht2, ht3⟩ := ret_props he1 ht
  have vs := ret_val_ge he1 hs
  have vt := ret_val_ge he1 ht
  set u : Finset (Fin (Fintype.card (I × J))) := (s ×ˢ t).map Φ.toEmbedding with hu
  have hmass : ∑ x ∈ u, ascEigenvalues (Matrix.kronecker tau omega) x =
      (∑ k ∈ s, ascEigenvalues tau k) * (∑ l ∈ t, ascEigenvalues omega l) := by
    rw [hu, Finset.sum_map, Finset.sum_product, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    exact hΦ k l
  have huR : u ∈ spectralRetentions (Matrix.kronecker tau omega) (2 * epsilon) := by
    simp only [spectralRetentions, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · intro x hx
      rw [hu, Finset.mem_map] at hx
      obtain ⟨⟨k, l⟩, hkl, rfl⟩ := hx
      rw [Finset.mem_product] at hkl
      simp only [spectralSupport, Finset.mem_filter, Finset.mem_univ, true_and]
      change 0 < ascEigenvalues (Matrix.kronecker tau omega) (Φ (k, l))
      rw [hΦ]
      exact mul_pos (mem_support_pos (hs1 hkl.1)) (mem_support_pos (ht1 hkl.2))
    · rw [hmass]
      have : (1 - epsilon) * (1 - epsilon) ≤
          (∑ k ∈ s, ascEigenvalues tau k) * (∑ l ∈ t, ascEigenvalues omega l) :=
        mul_le_mul hs3 ht3 (by linarith) (by linarith)
      nlinarith [sq_nonneg epsilon]
  have hune : u.Nonempty := by
    rw [hu]; exact (hs2.product ht2).map
  have hmax : finiteMax u (ascEigenvalues (Matrix.kronecker tau omega)) ≤
      finiteMax s (ascEigenvalues tau) * finiteMax t (ascEigenvalues omega) := by
    apply finiteMax_le _ hune
    intro x hx
    rw [hu, Finset.mem_map] at hx
    obtain ⟨⟨k, l⟩, hkl, rfl⟩ := hx
    rw [Finset.mem_product] at hkl
    change ascEigenvalues (Matrix.kronecker tau omega) (Φ (k, l)) ≤ _
    rw [hΦ]
    exact mul_le_mul (le_finiteMax _ hkl.1) (le_finiteMax _ hkl.2) (asc_nonneg _ homega.1 _)
      ((asc_nonneg _ htau.1 _).trans (le_finiteMax _ hkl.1))
  have hcard : (u.card : ℝ) = (s.card : ℝ) * (t.card : ℝ) := by
    rw [hu, Finset.card_map, Finset.card_product]; push_cast; ring
  have hpos := smoothSpread_pos_arg hK (e := 2 * epsilon) (by linarith) hone
  have hle := finiteMin_le (fun s : Finset (Fin (Fintype.card (I × J))) =>
      (s.card : ℝ) * finiteMax s (ascEigenvalues (Matrix.kronecker tau omega))) huR
  have ps : 0 < (s.card : ℝ) * finiteMax s (ascEigenvalues tau) := by linarith
  have pt : 0 < (t.card : ℝ) * finiteMax t (ascEigenvalues omega) := by linarith
  unfold smoothSpread
  rw [es, et, ← logTwo_mul ps pt]
  apply logTwo_le (by linarith)
  refine hle.trans ?_
  rw [hcard]
  calc (s.card : ℝ) * (t.card : ℝ) * finiteMax u (ascEigenvalues (Matrix.kronecker tau omega))
      ≤ (s.card : ℝ) * (t.card : ℝ) *
        (finiteMax s (ascEigenvalues tau) * finiteMax t (ascEigenvalues omega)) :=
        mul_le_mul_of_nonneg_left hmax (by positivity)
    _ = _ := by ring
