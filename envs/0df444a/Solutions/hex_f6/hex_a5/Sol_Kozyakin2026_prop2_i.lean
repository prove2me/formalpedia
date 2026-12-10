-- Prove2me | solution 1 for Kozyakin2026.prop2_i
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T15:09:06.635037+00:00
-- url     : https://prove2.me/submissions/3fb3125f-f94a-45b9-9d11-c1a605a65a54

import Definitions.hex_47.hex_8f.Def_Kozyakin2026_Defs
import Mathlib
open Kozyakin2026

theorem solution {𝕜 : Type*} [RCLike 𝕜] {N M : ℕ} (𝒜 : Set (Matrix (Fin N) (Fin M) 𝕜)) (ℬ : Set (Matrix (Fin M) (Fin N) 𝕜))
    (h𝒜 : 𝒜.Finite) (hℬ : ℬ.Finite) (nrm : Matrix (Fin N) (Fin N) 𝕜 → ℝ)
    (hnn : ∀ X, 0 ≤ nrm X) (hmul : ∀ X Y, nrm (X * Y) ≤ nrm X * nrm Y)
    (hns : (N ≤ M → ∀ A ∈ 𝒜, ∀ B ∈ ℬ, (A * B).det ≠ 0) ∧
      (M < N → ∀ A ∈ 𝒜, ∀ B ∈ ℬ, (B * A).det ≠ 0))
    (h1 : Cond1 𝒜 ℬ nrm) : Cond2 𝒜 ℬ nrm := by
  classical
  haveI : Finite 𝒜 := h𝒜.to_subtype
  haveI : Finite ℬ := hℬ.to_subtype
  have key : ∀ {ι : Type} (P : ι → (ℕ → Matrix (Fin N) (Fin M) 𝕜) → (ℕ → Matrix (Fin M) (Fin N) 𝕜) → Prop)
      (K : ι → ℕ), (∀ k A A' B B', (∀ i < K k, A i = A' i ∧ B i = B' i) → P k A B → P k A' B') →
      IsClosed {a : ℕ → 𝒜 | ∃ b : ℕ → ℬ, ∀ k, P k (fun i => (a i : Matrix (Fin N) (Fin M) 𝕜))
        (fun i => (b i : Matrix (Fin M) (Fin N) 𝕜))} := by
    intro ι P K hP
    let S : Set ((ℕ → 𝒜) × (ℕ → ℬ)) := {p | ∀ k, P k (fun i => (p.1 i : Matrix (Fin N) (Fin M) 𝕜))
        (fun i => (p.2 i : Matrix (Fin M) (Fin N) 𝕜))}
    have hS : IsClosed S := by
      have hSe : S = ⋂ k, {p : (ℕ → 𝒜) × (ℕ → ℬ) | P k (fun i => (p.1 i : Matrix (Fin N) (Fin M) 𝕜))
          (fun i => (p.2 i : Matrix (Fin M) (Fin N) 𝕜))} := by
        ext p; simp [S]
      rw [hSe]
      refine isClosed_iInter fun k => ?_
      let g : (ℕ → 𝒜) × (ℕ → ℬ) → (Fin (K k) → 𝒜) × (Fin (K k) → ℬ) :=
        fun p => (fun i => p.1 i, fun i => p.2 i)
      have hg : Continuous g := by
        refine Continuous.prodMk ?_ ?_ <;> refine continuous_pi fun i => ?_
        · exact (continuous_apply _).comp continuous_fst
        · exact (continuous_apply _).comp continuous_snd
      let T : Set ((ℕ → 𝒜) × (ℕ → ℬ)) := {p | P k (fun i => (p.1 i : Matrix (Fin N) (Fin M) 𝕜))
          (fun i => (p.2 i : Matrix (Fin M) (Fin N) 𝕜))}
      have hT : T = g ⁻¹' (g '' T) := by
        ext p; constructor
        · intro hp; exact ⟨p, hp, rfl⟩
        · rintro ⟨q, hq, hqp⟩
          refine hP k _ _ _ _ ?_ hq
          intro i hi
          have h1 := congrFun (congrArg Prod.fst hqp) ⟨i, hi⟩
          have h2 := congrFun (congrArg Prod.snd hqp) ⟨i, hi⟩
          simp only [g] at h1 h2
          exact ⟨by rw [h1], by rw [h2]⟩
      show IsClosed T
      rw [hT]
      exact (isClosed_discrete _).preimage hg
    have himg : {a : ℕ → 𝒜 | ∃ b : ℕ → ℬ, ∀ k, P k (fun i => (a i : Matrix (Fin N) (Fin M) 𝕜))
        (fun i => (b i : Matrix (Fin M) (Fin N) 𝕜))} = Prod.fst '' S := by
      ext a; constructor
      · rintro ⟨b, hb⟩; exact ⟨(a, b), hb, rfl⟩
      · rintro ⟨⟨a', b⟩, hb, rfl⟩; exact ⟨b, hb⟩
    rw [himg]
    exact isClosedMap_fst_of_compactSpace _ hS
  have hdep : ∀ (A A' : ℕ → Matrix (Fin N) (Fin M) 𝕜) (B B' : ℕ → Matrix (Fin M) (Fin N) 𝕜) (m j : ℕ),
      (∀ i < m + j, A i = A' i ∧ B i = B' i) → segProd A B m j = segProd A' B' m j := by
    intro A A' B B' m j h
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [segProd]
      rw [ih (fun i hi => h i (by omega)), (h (m + j) (by omega)).1, (h (m + j) (by omega)).2]
  have hshift : ∀ (A : ℕ → Matrix (Fin N) (Fin M) 𝕜) (B : ℕ → Matrix (Fin M) (Fin N) 𝕜) (k m j : ℕ),
      segProd (fun i => A (k + i)) (fun i => B (k + i)) m j = segProd A B (k + m) j := by
    intro A B k m j
    induction j with
    | zero => rfl
    | succ j ih => simp only [segProd, ih, Nat.add_assoc]
  rcases 𝒜.eq_empty_or_nonempty with he | hne
  · refine ⟨0, fun A hA => ?_⟩
    have := hA 0; rw [he] at this; exact absurd this (Set.notMem_empty _)
  have ht1 : ∃ (k : ℕ) (X : Fin k → Matrix (Fin N) (Fin M) 𝕜), 1 ≤ k ∧ (∀ i, X i ∈ 𝒜) ∧
      Cond4 𝒜 ℬ nrm X := by
    have hcl : ∀ C : ℝ, IsClosed (setAN 𝒜 ℬ nrm C) := fun C =>
      key (fun n A B => nrm (segProd A B 0 (n + 1)) ≤ C) (fun n => n + 1)
        (fun k A A' B B' h hk => by
          show nrm (segProd A' B' 0 (k + 1)) ≤ C
          rw [← hdep A A' B B' 0 (k + 1) (fun i hi => h i (by omega))]; exact hk)
    haveI : Nonempty 𝒜 := hne.to_subtype
    have hU : ⋃ n : ℕ, setAN 𝒜 ℬ nrm (n : ℝ) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro a
      obtain ⟨B, hB, C, hC⟩ := h1 (fun i => (a i : Matrix (Fin N) (Fin M) 𝕜)) (fun i => (a i).2)
      refine Set.mem_iUnion.2 ⟨⌈C⌉₊, fun i => ⟨B i, hB i⟩, fun n => ?_⟩
      exact (hC n).trans (Nat.le_ceil C)
    obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed (fun n : ℕ => hcl (n : ℝ)) hU
    obtain ⟨f, hf⟩ := hn
    obtain ⟨I, u, hu, hsub⟩ := (isOpen_pi_iff.1 isOpen_interior) f hf
    have hcyl : ∀ a : ℕ → 𝒜, (∀ i < I.sup id + 1, a i = f i) → a ∈ setAN 𝒜 ℬ nrm (n : ℝ) := by
      intro a ha
      refine interior_subset (hsub ?_)
      intro i hi
      have hle : i ≤ I.sup id := Finset.le_sup (f := id) hi
      rw [ha i (Nat.lt_succ_of_le hle)]
      exact (hu i hi).2
    refine ⟨I.sup id + 1, fun i => (f i : Matrix (Fin N) (Fin M) 𝕜), Nat.le_add_left 1 _,
      fun i => (f i).2, (n : ℝ), ?_⟩
    intro A hA hX
    obtain ⟨b, hb⟩ := hcyl (fun i => ⟨A i, hA i⟩) (fun i hi => Subtype.ext (hX ⟨i, hi⟩))
    exact ⟨fun i => (b i : Matrix (Fin M) (Fin N) 𝕜), fun i => (b i).2, hb⟩
  obtain ⟨k, X, -, hX, C0, hC0⟩ := ht1
  have hcase : (∀ A ∈ 𝒜, ∀ B ∈ ℬ, (A * B).det ≠ 0) ∨ (∀ A ∈ 𝒜, ∀ B ∈ ℬ, (B * A).det ≠ 0) := by
    by_cases hNM : N ≤ M
    · exact Or.inl (hns.1 hNM)
    · exact Or.inr (hns.2 (by omega))
  have Qlem : ∀ (A : ℕ → Matrix (Fin N) (Fin M) 𝕜) (B : ℕ → Matrix (Fin M) (Fin N) 𝕜) (j : ℕ),
      (∀ i < j, A i ∈ 𝒜 ∧ B i ∈ ℬ) → ∀ Bt ∈ ℬ, ∃ Q : Matrix (Fin N) (Fin N) 𝕜,
        Bt * segProd A B 0 j * Q = Bt := by
    intro A B j hAB
    rcases hcase with h | h
    · have hdet : ∀ j', j' ≤ j → IsUnit (segProd A B 0 j').det := by
        intro j' hj'
        induction j' with
        | zero => simp [segProd]
        | succ t ih =>
          simp only [segProd, Matrix.det_mul, zero_add]
          exact (isUnit_iff_ne_zero.2 (h _ (hAB t (by omega)).1 _ (hAB t (by omega)).2)).mul (ih (by omega))
      intro Bt _
      exact ⟨(segProd A B 0 j)⁻¹, by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hdet j le_rfl), Matrix.mul_one]⟩
    · have key2 : ∀ j', j' ≤ j → ∀ Bt ∈ ℬ, ∃ Q : Matrix (Fin N) (Fin N) 𝕜, Bt * segProd A B 0 j' * Q = Bt := by
        intro j' hj'
        induction j' with
        | zero => intro Bt _; exact ⟨1, by simp [segProd]⟩
        | succ t ih =>
          intro Bt hBt
          have hAt := (hAB t (by omega)).1
          have hBt' := (hAB t (by omega)).2
          obtain ⟨Q', hQ'⟩ := ih (by omega) (B t) hBt'
          have u1 : (B t * A t) * (B t * A t)⁻¹ = 1 :=
            Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (h _ hAt _ hBt'))
          have u2 : (Bt * A t) * (Bt * A t)⁻¹ = 1 :=
            Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (h _ hAt _ hBt))
          refine ⟨Q' * A t * (B t * A t)⁻¹ * (Bt * A t)⁻¹ * Bt, ?_⟩
          simp only [segProd, zero_add]
          calc Bt * (A t * B t * segProd A B 0 t) * (Q' * A t * (B t * A t)⁻¹ * (Bt * A t)⁻¹ * Bt)
              = Bt * A t * ((B t * segProd A B 0 t * Q') * A t * (B t * A t)⁻¹) * (Bt * A t)⁻¹ * Bt := by
                simp only [Matrix.mul_assoc]
            _ = Bt * A t * ((B t * A t) * (B t * A t)⁻¹) * (Bt * A t)⁻¹ * Bt := by
                rw [hQ']
            _ = Bt := by rw [u1, Matrix.mul_one, u2]; exact Matrix.one_mul _
      exact key2 j le_rfl
  let Aseq : ℕ → Matrix (Fin N) (Fin M) 𝕜 := fun i => if h : i < k then X ⟨i, h⟩ else 0
  let Bseq : (Fin k → ℬ) → ℕ → Matrix (Fin M) (Fin N) 𝕜 :=
    fun c i => if h : i < k then (c ⟨i, h⟩ : Matrix (Fin M) (Fin N) 𝕜) else 0
  have hmem : ∀ c i, i < k → Aseq i ∈ 𝒜 ∧ Bseq c i ∈ ℬ := by
    intro c i hi; simp only [Aseq, Bseq, dif_pos hi]; exact ⟨hX _, (c _).2⟩
  let φ : (Fin k → ℬ) × ℬ → Matrix (Fin N) (Fin N) 𝕜 :=
    fun p => Classical.choose (Qlem Aseq (Bseq p.1) k (hmem p.1) p.2 p.2.2)
  have hφ : ∀ p : (Fin k → ℬ) × ℬ, (p.2 : Matrix (Fin M) (Fin N) 𝕜) * segProd Aseq (Bseq p.1) 0 k * φ p = p.2 :=
    fun p => Classical.choose_spec (Qlem Aseq (Bseq p.1) k (hmem p.1) p.2 p.2.2)
  obtain ⟨K, hK⟩ := (Set.finite_range (fun p : (Fin k → ℬ) × ℬ => nrm (φ p))).bddAbove
  have hK' : ∀ p, nrm (φ p) ≤ K := fun p => hK ⟨p, rfl⟩
  have hsplit : ∀ (A : ℕ → Matrix (Fin N) (Fin M) 𝕜) (B : ℕ → Matrix (Fin M) (Fin N) 𝕜) (j : ℕ),
      segProd A B 0 (k + j) = segProd A B k j * segProd A B 0 k := by
    intro A B j
    induction j with
    | zero => simp [segProd]
    | succ j ih =>
      show segProd A B 0 ((k + j) + 1) = segProd A B k (j + 1) * segProd A B 0 k
      simp only [segProd, zero_add, ih, Matrix.mul_assoc]
  have hW : ∀ (A : ℕ → Matrix (Fin N) (Fin M) 𝕜) (B : ℕ → Matrix (Fin M) (Fin N) 𝕜) (m j : ℕ),
      ∃ W : Matrix (Fin N) (Fin M) 𝕜, segProd A B m (j + 1) = W * B m := by
    intro A B m j
    induction j with
    | zero => exact ⟨A m, by simp [segProd]⟩
    | succ j ih =>
      obtain ⟨W, hW⟩ := ih
      exact ⟨A (m + (j + 1)) * B (m + (j + 1)) * W, by
        show A (m + (j + 1)) * B (m + (j + 1)) * segProd A B m (j + 1) = _
        simp only [hW, Matrix.mul_assoc]⟩
  refine ⟨C0 * K, fun A hA => ?_⟩
  let a : ℕ → Matrix (Fin N) (Fin M) 𝕜 := fun i => if h : i < k then X ⟨i, h⟩ else A (i - k)
  have ha : ∀ i, a i ∈ 𝒜 := by
    intro i
    by_cases h : i < k
    · simp only [a, dif_pos h]; exact hX _
    · simp only [a, dif_neg h]; exact hA _
  obtain ⟨B', hB', hb⟩ := hC0 a ha (fun i => by simp [a])
  have hA' : (fun i => a (k + i)) = A := by funext i; simp [a]
  refine ⟨fun i => B' (k + i), fun i => hB' _, fun n => ?_⟩
  have hT : segProd A (fun i => B' (k + i)) 0 (n + 1) = segProd a B' k (n + 1) := by
    have := hshift a B' k 0 (n + 1)
    rw [hA', Nat.add_zero] at this
    exact this
  obtain ⟨W, hWe⟩ := hW a B' k n
  let c : Fin k → ℬ := fun i => ⟨B' i, hB' i⟩
  have hP : segProd a B' 0 k = segProd Aseq (Bseq c) 0 k := by
    apply hdep
    intro i hi
    have hi' : i < k := by omega
    simp [a, Aseq, Bseq, c, hi']
  have hQ : B' k * segProd Aseq (Bseq c) 0 k * φ (c, ⟨B' k, hB' k⟩) = B' k := hφ (c, ⟨B' k, hB' k⟩)
  have hTe : segProd A (fun i => B' (k + i)) 0 (n + 1) =
      segProd a B' 0 (k + (n + 1)) * φ (c, ⟨B' k, hB' k⟩) := by
    rw [hsplit, hT, hWe, hP, Matrix.mul_assoc W (B' k), Matrix.mul_assoc W, hQ]
  rw [hTe]
  calc nrm (segProd a B' 0 (k + (n + 1)) * φ (c, ⟨B' k, hB' k⟩))
      ≤ nrm (segProd a B' 0 (k + (n + 1))) * nrm (φ (c, ⟨B' k, hB' k⟩)) := hmul _ _
    _ ≤ C0 * K := mul_le_mul (hb (k + n)) (hK' _) (hnn _) ((hnn _).trans (hb 0))


