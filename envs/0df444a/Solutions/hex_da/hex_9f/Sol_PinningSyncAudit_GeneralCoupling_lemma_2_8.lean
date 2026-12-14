-- Prove2me | solution 1 for PinningSyncAudit.GeneralCoupling.lemma_2_8
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:40:49.148432+00:00
-- url     : https://prove2.me/submissions/8ecd6a83-8f86-434f-8e44-693505ba0159

import Mathlib
import Definitions.hex_9c.hex_c1.Def_PinningSync_Strong_Setting
import Theorems.hex_11.hex_86.Thm_SaturatedNet_Uniqueness_proposition_2_i_ii
import Theorems.hex_93.hex_96.Thm_SaturatedNet_Uniqueness_proposition_2_iii_v

open Matrix

namespace P2M_da9fe47b

open PinningSync.Strong

lemma exists_perm_initial {N : ℕ} (U : Finset (Fin N)) :
    ∃ σ : Equiv.Perm (Fin N), ∀ i : Fin N, (σ i ∈ U ↔ i.val < U.card) := by
  classical
  have hc : Uᶜ.card = N - U.card := by rw [Finset.card_compl, Fintype.card_fin]
  let f : Fin N → Fin N := fun i =>
    if h : i.val < U.card then U.orderEmbOfFin rfl ⟨i.val, h⟩
    else Uᶜ.orderEmbOfFin hc ⟨i.val - U.card, by omega⟩
  have hf : ∀ i, (f i ∈ U ↔ i.val < U.card) := by
    intro i
    by_cases h : i.val < U.card
    · simp only [f, h, dif_pos]
      simp [Finset.orderEmbOfFin_mem]
    · simp only [f, h, dif_neg, not_false_eq_true]
      have := Finset.orderEmbOfFin_mem Uᶜ hc ⟨i.val - U.card, by omega⟩
      simp only [Finset.mem_compl] at this
      simp [this, h]
  have hinj : Function.Injective f := by
    intro i j hij
    by_cases hi : i.val < U.card <;> by_cases hj : j.val < U.card
    · simp only [f, hi, hj, dif_pos] at hij
      have := (U.orderEmbOfFin rfl).injective hij
      ext; simpa using congrArg Fin.val this
    · exfalso
      have h1 := (hf i).2 hi
      have h2 := mt (hf j).1 hj
      rw [hij] at h1
      exact h2 h1
    · exfalso
      have h1 := mt (hf i).1 hi
      have h2 := (hf j).2 hj
      rw [← hij] at h2
      exact h1 h2
    · simp only [f, hi, hj, dif_neg, not_false_eq_true] at hij
      have := (Uᶜ.orderEmbOfFin hc).injective hij
      have h3 := congrArg Fin.val this
      simp at h3
      ext; omega
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), hf⟩

lemma irr_key {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hirr : IsIrred A)
    (hA : ∀ i j, 0 ≤ A i j)
    (U : Finset (Fin N)) (hU : U.Nonempty) (hU' : U ≠ Finset.univ) :
    ∃ i ∈ U, ∃ j ∉ U, 0 < A i j := by
  by_contra hcon
  push_neg at hcon
  apply hirr
  obtain ⟨σ, hσ⟩ := exists_perm_initial U
  refine ⟨σ, U.card, ?_, ?_, ?_⟩
  · have := Finset.card_pos.mpr hU
    omega
  · have : U.card < N := by
      have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hU')
      simpa using this
    omega
  · intro i j hi hj
    have h1 : σ i ∈ U := (hσ i).2 hi
    have h2 : σ j ∉ U := fun h => by have := (hσ j).1 h; omega
    exact le_antisymm (hcon _ h1 _ h2) (hA _ _)

lemma grow_step {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hirr : IsIrred A)
    (hA : ∀ i j, 0 ≤ A i j)
    (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) :
    (∀ i, v i ≤ (v + A *ᵥ v) i) ∧
    ((Finset.univ.filter (fun i => 0 < v i)).Nonempty →
      Finset.univ.filter (fun i => 0 < v i) ≠ Finset.univ →
      ∃ i, v i = 0 ∧ 0 < (v + A *ᵥ v) i) := by
  classical
  have hAv : ∀ i, 0 ≤ (A *ᵥ v) i := fun i => by
    simp only [mulVec, dotProduct]
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (hA i j) (hv j))
  refine ⟨fun i => by simp [hAv i], fun hne hnu => ?_⟩
  set U := Finset.univ.filter (fun i => v i = 0) with hU
  have hUne : U.Nonempty := by
    obtain ⟨i, hi⟩ : ∃ i, i ∉ Finset.univ.filter (fun i => 0 < v i) := by
      by_contra h; push_neg at h; exact hnu (Finset.eq_univ_iff_forall.mpr h)
    refine ⟨i, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    exact le_antisymm hi (hv i)
  have hUnu : U ≠ Finset.univ := by
    obtain ⟨i, hi⟩ := hne
    intro h
    have : i ∈ U := h ▸ Finset.mem_univ i
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at this hi
    linarith
  obtain ⟨i, hiU, j, hjU, hAij⟩ := irr_key hirr hA U hUne hUnu
  have hvi : v i = 0 := by simpa [U] using hiU
  refine ⟨i, hvi, ?_⟩
  have hvj : 0 < v j := by
    have : v j ≠ 0 := by simpa [U] using hjU
    exact lt_of_le_of_ne (hv j) (Ne.symm this)
  simp only [Pi.add_apply, hvi, zero_add]
  calc 0 < A i j * v j := mul_pos hAij hvj
    _ ≤ ∑ k, A i k * v k :=
        Finset.single_le_sum (f := fun k => A i k * v k)
          (fun k _ => mul_nonneg (hA i k) (hv k)) (Finset.mem_univ j)
    _ = (A *ᵥ v) i := by simp [mulVec, dotProduct]

lemma grow_iter {N : ℕ} (hN : 0 < N) {A : Matrix (Fin N) (Fin N) ℝ} (hirr : IsIrred A)
    (hA : ∀ i j, 0 ≤ A i j) (v : Fin N → ℝ) (hv : ∀ i, 0 ≤ v i) (hv0 : v ≠ 0) (k : ℕ) :
    (∀ i, 0 ≤ ((fun w => w + A *ᵥ w)^[k] v) i) ∧
    min N (k + 1) ≤
      (Finset.univ.filter (fun i => 0 < ((fun w => w + A *ᵥ w)^[k] v) i)).card := by
  classical
  induction k with
  | zero =>
    refine ⟨hv, ?_⟩
    show min N (0 + 1) ≤ (Finset.univ.filter (fun i => 0 < v i)).card
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra h; push_neg at h; exact hv0 (funext h)
    have : 0 < (Finset.univ.filter (fun i => 0 < v i)).card :=
      Finset.card_pos.mpr ⟨i, by simp; exact lt_of_le_of_ne (hv i) (Ne.symm hi)⟩
    omega
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    set u := (fun w => w + A *ᵥ w)^[k] v with hu
    rw [Function.iterate_succ_apply']
    obtain ⟨g1, g2⟩ := grow_step hirr hA u ih1
    refine ⟨fun i => le_trans (ih1 i) (g1 i), ?_⟩
    have hsub : Finset.univ.filter (fun i => 0 < u i) ⊆
        Finset.univ.filter (fun i => 0 < (u + A *ᵥ u) i) := by
      intro i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro h; exact lt_of_lt_of_le h (g1 i)
    have hle := Finset.card_le_univ (Finset.univ.filter (fun i => 0 < (u + A *ᵥ u) i))
    rw [Fintype.card_fin] at hle
    by_cases hfull : Finset.univ.filter (fun i => 0 < u i) = Finset.univ
    · have : Finset.univ.filter (fun i => 0 < (u + A *ᵥ u) i) = Finset.univ := by
        apply Finset.eq_univ_of_forall; intro i
        have : i ∈ Finset.univ.filter (fun i => 0 < u i) := by rw [hfull]; exact Finset.mem_univ i
        exact hsub this
      show min N (k + 1 + 1) ≤ (Finset.univ.filter (fun i => 0 < (u + A *ᵥ u) i)).card
      rw [this, Finset.card_univ, Fintype.card_fin]; omega
    · have hne : (Finset.univ.filter (fun i => 0 < u i)).Nonempty := by
        rw [← Finset.card_pos]; omega
      obtain ⟨i, hi0, hi1⟩ := g2 hne hfull
      have hss : Finset.univ.filter (fun i => 0 < u i) ⊂
          Finset.univ.filter (fun i => 0 < (u + A *ᵥ u) i) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
        intro h
        have : i ∈ Finset.univ.filter (fun i => 0 < (u + A *ᵥ u) i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1⟩
        rw [← h] at this
        simp [hi0] at this
      have := Finset.card_lt_card hss
      show min N (k + 1 + 1) ≤ (Finset.univ.filter (fun i => 0 < (u + A *ᵥ u) i)).card
      omega

theorem main {N : ℕ} (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) ℝ)
    (hirr : PinningSync.Strong.IsIrred A) (hA : ∀ i j, 0 ≤ A i j) :
    A.charpoly.IsRoot (PinningSync.Strong.specRad A) ∧
      ∃ x : Fin N → ℝ, (∀ i, 0 < x i) ∧
        A *ᵥ x = (PinningSync.Strong.specRad A) • x := by
  classical
  have hAnn : ∀ v : Fin N → ℝ, (∀ j, 0 ≤ v j) → ∀ i, 0 ≤ (A *ᵥ v) i := fun v hv i => by
    simp only [mulVec, dotProduct]
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (hA i j) (hv j))
  set T : Set (ℝ × (Fin N → ℝ)) :=
    {p | 0 ≤ p.1 ∧ p.2 ∈ stdSimplex ℝ (Fin N) ∧ ∀ i, p.1 * p.2 i ≤ (A *ᵥ p.2) i} with hT
  set M : ℝ := ∑ i, ∑ j, A i j with hM
  have hbound : ∀ p ∈ T, p.1 ≤ M := by
    rintro ⟨t, x⟩ ⟨ht, ⟨hx0, hx1⟩, hle⟩
    simp only at ht hle ⊢
    calc t = ∑ i, t * x i := by rw [← Finset.mul_sum, hx1, mul_one]
      _ ≤ ∑ i, (A *ᵥ x) i := Finset.sum_le_sum (fun i _ => hle i)
      _ = ∑ i, ∑ j, A i j * x j := by simp [mulVec, dotProduct]
      _ ≤ ∑ i, ∑ j, A i j := by
          apply Finset.sum_le_sum; intro i _; apply Finset.sum_le_sum; intro j _
          have : x j ≤ 1 := by
            rw [← hx1]; exact Finset.single_le_sum (fun k _ => hx0 k) (Finset.mem_univ j)
          nlinarith [hA i j, hx0 j]
  have hTcl : IsClosed T := by
    have h1 : IsClosed {p : ℝ × (Fin N → ℝ) | 0 ≤ p.1} :=
      isClosed_le continuous_const continuous_fst
    have h2 : IsClosed {p : ℝ × (Fin N → ℝ) | p.2 ∈ stdSimplex ℝ (Fin N)} :=
      (isClosed_stdSimplex ℝ (Fin N)).preimage continuous_snd
    have h3 : IsClosed {p : ℝ × (Fin N → ℝ) | ∀ i, p.1 * p.2 i ≤ (A *ᵥ p.2) i} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun i => isClosed_le (by fun_prop) ?_
      simp only [mulVec, dotProduct]
      fun_prop
    exact h1.inter (h2.inter h3)
  have hTcpt : IsCompact T := by
    apply IsCompact.of_isClosed_subset
      ((isCompact_Icc (a := (0:ℝ)) (b := M)).prod (isCompact_stdSimplex ℝ (Fin N))) hTcl
    intro p hp
    exact ⟨⟨hp.1, hbound p hp⟩, hp.2.1⟩
  have hTne : T.Nonempty := by
    refine ⟨(0, fun _ => 1 / (N : ℝ)), le_refl _, ⟨fun i => by positivity, ?_⟩, fun i => ?_⟩
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    · simp only [zero_mul]
      exact hAnn _ (fun j => by positivity) i
  obtain ⟨⟨t, x⟩, hpT, hmax⟩ := hTcpt.exists_isMaxOn hTne continuous_fst.continuousOn
  obtain ⟨ht0, ⟨hx0, hx1⟩, hxle⟩ := hpT
  simp only at ht0 hx0 hx1 hxle
  have hmax' : ∀ p ∈ T, p.1 ≤ t := fun p hp => (isMaxOn_iff.mp hmax) p hp
  -- normalization
  have hnorm : ∀ (s : ℝ) (y : Fin N → ℝ), 0 ≤ s → (∀ i, 0 ≤ y i) → 0 < ∑ i, y i →
      (∀ i, s * y i ≤ (A *ᵥ y) i) → s ≤ t := by
    intro s y hs hy hS hle
    have hpos : 0 < 1 / ∑ i, y i := by positivity
    have hmem : (s, (1 / ∑ i, y i) • y) ∈ T := by
      refine ⟨hs, ⟨fun i => ?_, ?_⟩, fun i => ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_nonneg hpos.le (hy i)
      · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; field_simp
      · simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]
        have := hle i
        calc s * ((1 / ∑ i, y i) * y i) = (1 / ∑ i, y i) * (s * y i) := by ring
          _ ≤ (1 / ∑ i, y i) * (A *ᵥ y) i := mul_le_mul_of_nonneg_left this hpos.le
    exact hmax' _ hmem
  have hxne : x ≠ 0 := by
    intro h
    rw [h] at hx1
    simp at hx1
  -- eigen equation
  have hx_eig : A *ᵥ x = t • x := by
    by_contra hne
    set z := A *ᵥ x - t • x with hz
    have hz0 : ∀ i, 0 ≤ z i := fun i => by
      simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith [hxle i]
    have hzne : z ≠ 0 := fun h => hne (sub_eq_zero.mp h)
    have hcomm : ∀ k (w : Fin N → ℝ),
        A *ᵥ ((fun w => w + A *ᵥ w)^[k] w) - t • ((fun w => w + A *ᵥ w)^[k] w) =
          (fun w => w + A *ᵥ w)^[k] (A *ᵥ w - t • w) := by
      intro k
      induction k with
      | zero => intro w; simp
      | succ k ih =>
        intro w
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
        simp only [mulVec_add, mulVec_sub, mulVec_smul, smul_add]
        abel
    obtain ⟨hy0, hyc⟩ := grow_iter hN hirr hA x hx0 hxne (N - 1)
    obtain ⟨-, hwc⟩ := grow_iter hN hirr hA z hz0 hzne (N - 1)
    set y := (fun w => w + A *ᵥ w)^[N - 1] x with hy
    have hw : A *ᵥ y - t • y = (fun w => w + A *ᵥ w)^[N - 1] z := hcomm (N - 1) x
    set w := (fun w => w + A *ᵥ w)^[N - 1] z with hwdef
    have hwpos : ∀ i, 0 < w i := by
      have hle := Finset.card_le_univ (Finset.univ.filter (fun i => 0 < w i))
      rw [Fintype.card_fin] at hle
      have hc : Finset.univ.filter (fun i => 0 < w i) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [Fintype.card_fin]
        have : min N (N - 1 + 1) = N := by omega
        omega
      intro i
      have := hc ▸ Finset.mem_univ i
      simpa using this
    have hSpos : 0 < ∑ i, y i := by
      have : 0 < (Finset.univ.filter (fun i => 0 < y i)).card := by omega
      obtain ⟨i, hi⟩ := Finset.card_pos.mp this
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      calc 0 < y i := hi
        _ ≤ ∑ j, y j := Finset.single_le_sum (fun j _ => hy0 j) (Finset.mem_univ i)
    obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ w
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
    set ε := w i0 with hε
    have hεpos : 0 < ε := hwpos i0
    have key : t + ε / ∑ i, y i ≤ t := by
      apply hnorm _ y (by positivity) hy0 hSpos
      intro i
      have hwi : (A *ᵥ y) i - t * y i = w i := by
        have := congrFun hw i
        simpa using this
      have hyi : y i ≤ ∑ j, y j := Finset.single_le_sum (fun j _ => hy0 j) (Finset.mem_univ i)
      have h1 : (ε / ∑ j, y j) * y i ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hSpos]
        exact mul_le_mul_of_nonneg_left hyi hεpos.le
      have h2 : ε ≤ w i := hi0 i (Finset.mem_univ i)
      nlinarith
    have : 0 < ε / ∑ i, y i := by positivity
    linarith
  -- positivity of x
  have hxpos : ∀ i, 0 < x i := by
    by_contra h
    push_neg at h
    obtain ⟨i0, hi0⟩ := h
    set U := Finset.univ.filter (fun i => x i = 0) with hU
    have hUne : U.Nonempty := ⟨i0, by
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
      exact le_antisymm hi0 (hx0 i0)⟩
    have hUnu : U ≠ Finset.univ := by
      intro hUu
      have hall : ∀ i, x i = 0 := fun i => by
        have := hUu ▸ Finset.mem_univ i
        simpa [U] using this
      have : ∑ i, x i = 0 := by simp [hall]
      linarith
    obtain ⟨i, hiU, j, hjU, hAij⟩ := irr_key hirr hA U hUne hUnu
    have hxi : x i = 0 := by simpa [U] using hiU
    have hxj : 0 < x j := lt_of_le_of_ne (hx0 j) (Ne.symm (by simpa [U] using hjU))
    have h1 : (A *ᵥ x) i = t * x i := by rw [hx_eig]; simp
    have h2 : A i j * x j ≤ (A *ᵥ x) i := by
      simp only [mulVec, dotProduct]
      exact Finset.single_le_sum (f := fun k => A i k * x k)
        (fun k _ => mul_nonneg (hA i k) (hx0 k)) (Finset.mem_univ j)
    rw [h1, hxi, mul_zero] at h2
    linarith [mul_pos hAij hxj]
  -- t is a root
  have hroot : A.charpoly.IsRoot t := by
    rw [Polynomial.IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
    refine ⟨x, hxne, ?_⟩
    rw [sub_mulVec, hx_eig]
    ext i
    simp [Matrix.scalar_apply, mulVec_diagonal]
  -- all complex roots have modulus ≤ t
  have hbound_roots : ∀ z : ℂ, (A.charpoly.map Complex.ofRealHom).IsRoot z → ‖z‖ ≤ t := by
    intro z hz
    rw [← charpoly_map, Polynomial.IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff] at hz
    obtain ⟨v, hv0, hv⟩ := hz
    have hAv : ∀ i, (A.map Complex.ofRealHom *ᵥ v) i = z * v i := by
      intro i
      have := congrFun hv i
      rw [sub_mulVec] at this
      simp only [Pi.sub_apply, Pi.zero_apply] at this
      rw [sub_eq_zero] at this
      rw [← this]
      simp [Matrix.scalar_apply, mulVec_diagonal]
    apply hnorm ‖z‖ (fun i => ‖v i‖) (norm_nonneg _) (fun i => norm_nonneg _)
    · obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
        by_contra h; push_neg at h; exact hv0 (funext h)
      calc 0 < ‖v i‖ := norm_pos_iff.mpr hi
        _ ≤ ∑ j, ‖v j‖ := Finset.single_le_sum (f := fun j => ‖v j‖)
            (fun j _ => norm_nonneg _) (Finset.mem_univ i)
    · intro i
      calc ‖z‖ * ‖v i‖ = ‖z * v i‖ := by rw [norm_mul]
        _ = ‖(A.map Complex.ofRealHom *ᵥ v) i‖ := by rw [hAv]
        _ = ‖∑ j, (A i j : ℂ) * v j‖ := by simp [mulVec, dotProduct]
        _ ≤ ∑ j, ‖(A i j : ℂ) * v j‖ := norm_sum_le _ _
        _ = ∑ j, A i j * ‖v j‖ := by
            apply Finset.sum_congr rfl; intro j _
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hA i j)]
        _ = (A *ᵥ (fun i => ‖v i‖)) i := by simp [mulVec, dotProduct]
  have hspec : specRad A = t := by
    unfold specRad
    apply IsGreatest.csSup_eq
    refine ⟨⟨(t : ℂ), ?_, ?_⟩, ?_⟩
    · show (A.charpoly.map Complex.ofRealHom).IsRoot (t : ℂ)
      exact hroot.map
    · simp [Complex.norm_real, abs_of_nonneg ht0]
    · rintro r ⟨z, hz, rfl⟩
      exact hbound_roots z hz
  rw [hspec]
  exact ⟨hroot, x, hxpos, hx_eig⟩

end P2M_da9fe47b

theorem solution {N : ℕ} (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) ℝ)
    (hirr : PinningSync.Strong.IsIrred A) (hA : ∀ i j, 0 ≤ A i j) :
    A.charpoly.IsRoot (PinningSync.Strong.specRad A) ∧
      ∃ x : Fin N → ℝ, (∀ i, 0 < x i) ∧
        A *ᵥ x = (PinningSync.Strong.specRad A) • x :=
  P2M_da9fe47b.main hN A hirr hA
