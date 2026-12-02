-- Prove2me | solution 1 for MultiCorrectPAC.Demo.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:33:28.026179+00:00
-- url     : https://prove2.me/submissions/09e7ee3a-f086-4f17-ad00-1661472054af

import Mathlib
import Definitions.hex_25.hex_3b.Def_MultiCorrectPAC_Demo_Hypotheses
import Definitions.hex_37.hex_a3.Def_MultiCorrectPAC_Demo_Dimensions
import Theorems.hex_ca.hex_88.Thm_MultiCorrectPAC_Demo_lemma_8

section
open scoped ENNReal

namespace MultiCorrectPAC.Demo

namespace Dev.L9

theorem card_ge_two {Y : Type*} [Nonempty Y] (𝒞 : Finset (Finset Y)) (hne : ∀ A ∈ 𝒞, A.Nonempty)
    (hE : EmptyInter (↑𝒞 : Set (Finset Y))) : 2 ≤ 𝒞.card := by
  classical
  obtain ⟨y0⟩ := ‹Nonempty Y›
  by_contra hlt
  push_neg at hlt
  interval_cases hc : 𝒞.card
  · obtain ⟨A, hA', -⟩ := hE y0
    rw [Finset.card_eq_zero] at hc
    simp [hc] at hA'
  · obtain ⟨A, rfl⟩ := Finset.card_eq_one.mp hc
    obtain ⟨y, hy⟩ := hne A (by simp)
    obtain ⟨B, hB, hyB⟩ := hE y
    simp at hB; subst hB; exact hyB hy

theorem nat_le_ds {X Y : Type*} (H : Set (Hyp X Y)) : natDim H ≤ dsDim H := by
  classical
  unfold natDim dsDim
  refine iSup_le fun n => iSup_le fun ⟨S, hS, 𝒜, hne, hE, hsub⟩ => ?_
  refine le_iSup₂_of_le n ⟨S, Fintype.piFinset 𝒜, hS, ?_⟩ le_rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [Fintype.piFinset_nonempty]; exact hne
  · intro v hv
    exact hsub v (Fintype.mem_piFinset.mp hv)
  · intro v hv i y
    have hv' := Fintype.mem_piFinset.mp hv
    obtain ⟨A, hA, hy⟩ := hE i y
    refine ⟨Function.update v i A, ?_, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro j
      by_cases hj : j = i
      · subst hj; simpa using hA
      · simpa [Function.update_of_ne hj] using hv' j
    · intro j hj; simp [Function.update_of_ne hj]
    · simpa using hy

theorem pair_le_ds {X Y : Type*} (H : Set (Hyp X Y)) : pairDim H ≤ dsDim H := by
  classical
  unfold pairDim dsDim
  refine iSup_le fun n => iSup_le fun ⟨S, V, hS, hne, hsub, hw⟩ => ?_
  refine le_iSup₂_of_le n ⟨S, V, hS, hne, hsub, ?_⟩ le_rfl
  intro v hv i y
  by_cases hy : y ∈ v i
  · obtain ⟨w, hw1, hw2, hw3⟩ := hw v hv i
    exact ⟨w, hw1, hw2, fun h => Finset.disjoint_left.mp hw3 h hy⟩
  · exact ⟨v, hv, fun j _ => rfl, hy⟩

theorem nat_le_pack {X Y : Type*} (ℓ : ℕ) (hℓ : 1 ≤ ℓ) [DecidableEq Y] (H : Set (Hyp X Y))
    (hH : IsClass ℓ H) (ρ : ℝ) (hρ : ρ ≤ 1) : natDim H ≤ packDim ℓ ρ H := by
  classical
  unfold natDim packDim
  refine iSup_le fun n => iSup_le fun ⟨S, hS, 𝒜, hne, hE, hsub⟩ => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  choose v0 hv0 using fun i => hne i
  have hmem : ∀ i, ∀ A ∈ 𝒜 i, InA ℓ A := by
    intro i A hA
    have hw : Function.update v0 i A ∈ patterns H S := by
      apply hsub
      intro j
      by_cases hj : j = i
      · subst hj; simpa using hA
      · simpa [Function.update_of_ne hj] using hv0 j
    obtain ⟨h, hh, hh2⟩ := hw
    exact hH h hh (S i) _ (by simpa using hh2 i)
  have hY : Nonempty Y := by
    obtain ⟨y, -⟩ := (hmem ⟨0, hn⟩ _ (hv0 ⟨0, hn⟩)).1
    exact ⟨y⟩
  haveI := hY
  choose 𝒞 h𝒞sub h𝒞card h𝒞E using
    fun i => (lemma_8 ℓ hℓ (Y := Y)).1 (↑(𝒜 i) : Set (Finset Y)) (hmem i) (hE i)
  have h𝒞2 : ∀ i, 2 ≤ (𝒞 i).card := fun i =>
    card_ge_two (𝒞 i) (fun A hA => (hmem i A (by exact_mod_cast h𝒞sub i hA)).1) (h𝒞E i)
  have h𝒞sub' : ∀ i, ∀ A ∈ 𝒞 i, A ∈ 𝒜 i := fun i A hA => by exact_mod_cast h𝒞sub i hA
  set P : Finset (Fin n → Finset Y) := Fintype.piFinset 𝒞 with hPdef
  have hPne : P.Nonempty := by
    rw [hPdef, Fintype.piFinset_nonempty]
    intro i
    have := h𝒞2 i
    exact Finset.card_pos.mp (by omega)
  set M : ℕ := P.card with hM
  have hMpos : 0 < M := Finset.card_pos.mpr hPne
  let e : P ≃ Fin M := P.equivFin
  let v : Fin M → Fin n → Finset Y := fun a => (e.symm a).1
  have v_mem : ∀ a j, v a j ∈ 𝒞 j := fun a j => by
    have := (e.symm a).2
    exact (Fintype.mem_piFinset.mp this) j
  have v_inj : Function.Injective v := by
    intro a a' h
    exact e.symm.injective (Subtype.ext h)
  have v_surj : ∀ w ∈ P, ∃ a, v a = w := fun w hw => ⟨e ⟨w, hw⟩, by simp [v]⟩
  let b : Fin M → Fin n → Finset (Fin M) := fun a i =>
    Finset.univ.filter (fun a' => ∀ j, j ≠ i → v a' j = v a j)
  have k1 : ∀ a i, a ∈ b a i := fun a i => by simp [b]
  have k2 : ∀ a i, (b a i).image (fun a' => v a' i) = 𝒞 i := by
    intro a i
    ext A
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨a', -, rfl⟩; exact v_mem a' i
    · intro hA
      have hw : Function.update (v a) i A ∈ P := by
        rw [hPdef, Fintype.mem_piFinset]
        intro j
        by_cases hj : j = i
        · subst hj; simpa using hA
        · simpa [Function.update_of_ne hj] using v_mem a j
      obtain ⟨a', ha'⟩ := v_surj _ hw
      refine ⟨a', ?_, ?_⟩
      · simp only [b, Finset.mem_filter, Finset.mem_univ, true_and]
        intro j hj
        rw [ha']; simp [Function.update_of_ne hj]
      · rw [ha']; simp
  have k3 : ∀ a i, Set.InjOn (fun a' => v a' i) (b a i : Set (Fin M)) := by
    intro a i a' ha' a'' ha'' h
    simp only [b, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ha' ha''
    apply v_inj
    funext j
    by_cases hj : j = i
    · subst hj; exact h
    · rw [ha' j hj, ha'' j hj]
  have kcard : ∀ a i, (b a i).card = (𝒞 i).card := by
    intro a i
    rw [← k2 a i, Finset.card_image_of_injOn (k3 a i)]
  have k4 : ∀ a a' i, a' ∈ b a i → b a' i = b a i := by
    intro a a' i h
    simp only [b, Finset.mem_filter, Finset.mem_univ, true_and] at h
    ext x
    simp only [b, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx j hj; rw [hx j hj, h j hj]
    · intro hx j hj; rw [hx j hj, h j hj]
  refine le_iSup₂_of_le n
    ⟨S, M, v, fun i => Finset.univ.image (fun a => b a i), hS, hMpos, ?_, ?_⟩ le_rfl
  · intro a
    exact hsub _ (fun i => h𝒞sub' i _ (v_mem a i))
  · intro i
    refine ⟨?_, ?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨a', rfl⟩ := hy
      show Disjoint (b a i) (b a' i)
      rw [Finset.disjoint_left]
      intro z hza hza'
      apply hxy
      rw [← k4 a z i hza, ← k4 a' z i hza']
    · intro x hx
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
      obtain ⟨a, rfl⟩ := hx
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [kcard]; exact h𝒞2 i
      · rw [kcard]; have := h𝒞card i; omega
      · intro a1 h1 a2 h2 j hj
        simp only [b, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rw [h1 j hj, h2 j hj]
      · intro y
        obtain ⟨A, hA, hyA⟩ := h𝒞E i y
        have hA' : A ∈ (b a i).image (fun a' => v a' i) := by rw [k2]; exact hA
        obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hA'
        exact ⟨a', ha', hyA⟩
    · have : ((Finset.univ.image (fun a => b a i)).biUnion id) = Finset.univ := by
        ext a
        simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id,
          exists_exists_eq_and, iff_true]
        exact ⟨a, k1 a i⟩
      rw [this, Finset.card_univ, Fintype.card_fin]
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) hρ |>.trans (le_refl _)

theorem restrict_ds {X Y : Type*} [DecidableEq Y] (H : Set (Hyp X Y)) (n k : ℕ) (S : Fin n → X)
    (V : Finset (Fin n → Finset Y)) (e : Fin k → Fin n) (hk : 0 < k) (he : StrictMono e)
    (h : IsDSWitness H S V) : IsDSWitness H (S ∘ e) (V.image fun v => v ∘ e) := by
  obtain ⟨hne, hsub, hedge⟩ := h
  refine ⟨hne.image _, ?_, ?_⟩
  · intro w hw
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    obtain ⟨h, hh, hh2⟩ := hsub hv
    exact ⟨h, hh, fun j => hh2 (e j)⟩
  · intro w hw i y
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨u, hu, hagree, hy⟩ := hedge v hv (e i) y
    exact ⟨u ∘ e, Finset.mem_image_of_mem _ hu, fun j hj => hagree (e j) (he.injective.ne hj), hy⟩

theorem restrict_pack {X Y : Type*} (ℓ : ℕ) (H : Set (Hyp X Y)) (n k : ℕ) (ρ : ℝ)
    (S : Fin n → X) (M : ℕ) (v : Fin M → Fin n → Finset Y)
    (B : Fin n → Finset (Finset (Fin M))) (e : Fin k → Fin n) (he : StrictMono e)
    (h : IsPackedWitness ℓ ρ H S M v B) :
    IsPackedWitness ℓ ρ H (S ∘ e) M (fun a => v a ∘ e) (B ∘ e) := by
  obtain ⟨hM, hpat, hdir⟩ := h
  refine ⟨hM, ?_, ?_⟩
  · intro a
    obtain ⟨h, hh, hh2⟩ := hpat a
    exact ⟨h, hh, fun j => hh2 (e j)⟩
  · intro i
    obtain ⟨hd, hb, hc⟩ := hdir (e i)
    refine ⟨hd, ?_, hc⟩
    intro b hbm
    obtain ⟨h1, h2, h3, h4⟩ := hb b hbm
    exact ⟨h1, h2, fun a ha a' ha' j hj => h3 a ha a' ha' (e j) (he.injective.ne hj), h4⟩

end Dev.L9

theorem chk_lemma_9 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {X Y : Type*} [DecidableEq Y] (H : Set (Hyp X Y))
    (hH : IsClass ℓ H) :
    natDim H ≤ dsDim H ∧ pairDim H ≤ dsDim H ∧
    (∀ γ : ℝ, 0 < γ → γ < 1 / ((ℓ : ℝ) + 1) → natDim H ≤ packDim ℓ γ H) ∧
    (∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → natDim H ≤ packDim ℓ ρ H) ∧
    (∀ (n k : ℕ) (S : Fin n → X) (V : Finset (Fin n → Finset Y)) (e : Fin k → Fin n),
      0 < k → StrictMono e → IsDSWitness H S V →
        IsDSWitness H (S ∘ e) (V.image fun v => v ∘ e)) ∧
    (∀ (n k : ℕ) (ρ : ℝ) (S : Fin n → X) (M : ℕ) (v : Fin M → Fin n → Finset Y)
      (B : Fin n → Finset (Finset (Fin M))) (e : Fin k → Fin n),
      0 < ρ → ρ ≤ 1 → 0 < k → StrictMono e → IsPackedWitness ℓ ρ H S M v B →
        IsPackedWitness ℓ ρ H (S ∘ e) M (fun a => v a ∘ e) (B ∘ e)) := by
  refine ⟨Dev.L9.nat_le_ds H, Dev.L9.pair_le_ds H, ?_, ?_, ?_, ?_⟩
  · intro γ _ hγ
    refine Dev.L9.nat_le_pack ℓ hℓ H hH γ (hγ.le.trans ?_)
    rw [div_le_one (by positivity)]
    have : (0:ℝ) ≤ ℓ := Nat.cast_nonneg _
    linarith
  · intro ρ _ hρ; exact Dev.L9.nat_le_pack ℓ hℓ H hH ρ hρ
  · intro n k S V e hk he h; exact Dev.L9.restrict_ds H n k S V e hk he h
  · intro n k ρ S M v B e _ _ _ he h; exact Dev.L9.restrict_pack ℓ H n k ρ S M v B e he h

end MultiCorrectPAC.Demo
end

theorem solution : type_of% @MultiCorrectPAC.Demo.chk_lemma_9 := @MultiCorrectPAC.Demo.chk_lemma_9
