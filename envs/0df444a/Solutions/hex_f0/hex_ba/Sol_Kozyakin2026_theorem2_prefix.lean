-- Prove2me | solution 1 for Kozyakin2026.theorem2_prefix
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T15:09:36.896573+00:00
-- url     : https://prove2.me/submissions/1d722a8c-f199-450e-88c0-27c9d1ffb56a

import Definitions.hex_47.hex_8f.Def_Kozyakin2026_Defs
import Mathlib
open Kozyakin2026

theorem solution {𝕜 : Type*} [RCLike 𝕜] {N M : ℕ} (𝒜 : Set (Matrix (Fin N) (Fin M) 𝕜)) (ℬ : Set (Matrix (Fin M) (Fin N) 𝕜))
    (h𝒜 : 𝒜.Finite) (hℬ : ℬ.Finite) (hne : 𝒜.Nonempty) (nrm : Matrix (Fin N) (Fin N) 𝕜 → ℝ)
    (h8 : Cond8 𝒜 ℬ nrm) :
    ∃ (k : ℕ) (X : Fin k → Matrix (Fin N) (Fin M) 𝕜), 1 ≤ k ∧ (∀ i, X i ∈ 𝒜) ∧
      ∃ C : ℝ, ∀ A : ℕ → Matrix (Fin N) (Fin M) 𝕜, (∀ i, A i ∈ 𝒜) → (∀ i : Fin k, A i = X i) →
        ∃ B : ℕ → Matrix (Fin M) (Fin N) 𝕜, (∀ i, B i ∈ ℬ) ∧
          ∀ m j, nrm (segProd A B m (j + 1)) ≤ C := by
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
  have hcl : ∀ C : ℝ, IsClosed (setANstar 𝒜 ℬ nrm C) := fun C => by
    have hk := key (fun (p : ℕ × ℕ) A B => nrm (segProd A B p.1 (p.2 + 1)) ≤ C) (fun p => p.1 + (p.2 + 1))
      (fun k A A' B B' h hk => by
        show nrm (segProd A' B' k.1 (k.2 + 1)) ≤ C
        rw [← hdep A A' B B' k.1 (k.2 + 1) (fun i hi => h i hi)]; exact hk)
    convert hk using 2
    ext a
    simp only [setANstar, Set.mem_setOf_eq, Prod.forall]
  haveI : Nonempty 𝒜 := hne.to_subtype
  have hU : ⋃ n : ℕ, setANstar 𝒜 ℬ nrm (n : ℝ) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro a
    obtain ⟨B, hB, C, hC⟩ := h8 (fun i => (a i : Matrix (Fin N) (Fin M) 𝕜)) (fun i => (a i).2)
    refine Set.mem_iUnion.2 ⟨⌈C⌉₊, fun i => ⟨B i, hB i⟩, fun m j => ?_⟩
    exact (hC m j).trans (Nat.le_ceil C)
  obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed (fun n : ℕ => hcl (n : ℝ)) hU
  obtain ⟨f, hf⟩ := hn
  obtain ⟨I, u, hu, hsub⟩ := (isOpen_pi_iff.1 isOpen_interior) f hf
  have hcyl : ∀ a : ℕ → 𝒜, (∀ i < I.sup id + 1, a i = f i) → a ∈ setANstar 𝒜 ℬ nrm (n : ℝ) := by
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


