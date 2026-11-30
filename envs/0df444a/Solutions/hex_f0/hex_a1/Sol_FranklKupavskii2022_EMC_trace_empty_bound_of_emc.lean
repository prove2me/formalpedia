-- Prove2me | solution 1 for FranklKupavskii2022.EMC.trace_empty_bound_of_emc
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:04:15.736779+00:00
-- url     : https://prove2.me/submissions/0683f93a-057e-48ce-9c95-05e4b6dc5542

import Mathlib
import Definitions.hex_04.hex_dc.Def_FranklKupavskii2022_EMC_matchingNumber
import Definitions.hex_89.hex_78.Def_FranklKupavskii2022_EMC_emcMax
import Definitions.hex_4a.hex_47.Def_FranklKupavskii2022_EMC_IsInitial
import Definitions.hex_69.hex_0d.Def_FranklKupavskii2022_EMC_trace
import Theorems.hex_ac.hex_db.Thm_FranklKupavskii2022_EMC_layer_family_bound
import Theorems.hex_4a.hex_f8.Thm_FranklKupavskii2022_EMC_trace_empty_shadow_matching

open FinsetFamily FranklKupavskii2022.EMC

theorem TR_shift_precedes (c : ℕ) (A B : Finset ℕ) (h : Precedes A B) :
    Precedes (A.map (addRightEmbedding c)) (B.map (addRightEmbedding c)) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · have hA : StrictMonoOn (addRightEmbedding c) (A : Set ℕ) := by
      intro a _ b _ hab; simpa using hab
    have hB : StrictMonoOn (addRightEmbedding c) (B : Set ℕ) := by
      intro a _ b _ hab; simpa using hab
    rw [← hA.map_finsetSort, ← hB.map_finsetSort]
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.Forall₂.imp ?_ h1
    intro a b hab; simpa using hab
  · intro h; exact h2 (Finset.map_injective _ h)

theorem TR_unshift_shift (c : ℕ) (B : Finset ℕ) :
    (B.map (addRightEmbedding c)).image (fun x => x - c) = B := by
  ext x; simp

theorem TR_shift_unshift (c : ℕ) (A : Finset ℕ) (hA : ∀ x ∈ A, c < x) :
    (A.image (fun x => x - c)).map (addRightEmbedding c) = A := by
  ext x
  simp only [Finset.mem_map, Finset.mem_image, addRightEmbedding_apply]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    have := hA z hz
    rwa [Nat.sub_add_cancel this.le]
  · intro hx
    exact ⟨x - c, ⟨x, hx, rfl⟩, Nat.sub_add_cancel (hA x hx).le⟩

theorem TR_card_unshift (c : ℕ) (A : Finset ℕ) (hA : ∀ x ∈ A, c < x) :
    (A.image (fun x => x - c)).card = A.card := by
  rw [← Finset.card_map (addRightEmbedding c), TR_shift_unshift c A hA]

theorem TR_main (s k n : ℕ) (hs : 1 ≤ s) (hk : 2 ≤ k) (hn : s + 2 ≤ n) (hkn : k * (s + 1) ≤ n)
    (F : Finset (Finset ℕ)) (hF : F ⊆ (Finset.Icc 1 n).powersetCard k) (hinit : IsInitial n k F)
    (hν : matchingNumber F ≤ s) :
    ∃ G : Finset (Finset ℕ), G ⊆ (Finset.Icc 1 (n - s - 1)).powersetCard k ∧
      IsInitial (n - s - 1) k G ∧ matchingNumber (∂ G) ≤ s ∧
      (∂ G).card ≤ emcMax (n - s - 1) (k - 1) s ∧ G.card = (trace s F ∅).card := by
  set c := s + 1 with hc
  set T := trace s F ∅ with hT
  have hTdef : T = F.filter (fun A => A ∩ Finset.Icc 1 (s + 1) = ∅) := by
    rw [hT, trace]; simp
  have hTmem : ∀ A ∈ T, A ∈ F ∧ (∀ x ∈ A, c < x ∧ x ≤ n) ∧ A.card = k := by
    intro A hA
    rw [hTdef, Finset.mem_filter] at hA
    have h2 := hF hA.1
    rw [Finset.mem_powersetCard] at h2
    refine ⟨hA.1, fun x hx => ?_, h2.2⟩
    have hx1 := Finset.mem_Icc.1 (h2.1 hx)
    refine ⟨?_, hx1.2⟩
    by_contra hcx
    have : x ∈ A ∩ Finset.Icc 1 (s + 1) := Finset.mem_inter.2 ⟨hx, Finset.mem_Icc.2 ⟨hx1.1, by omega⟩⟩
    rw [hA.2] at this; simp at this
  set φ : Finset ℕ → Finset ℕ := fun A => A.image (fun x => x - c) with hφ
  set ψ : Finset ℕ → Finset ℕ := fun B => B.map (addRightEmbedding c) with hψ
  have hψφ : ∀ A ∈ T, ψ (φ A) = A := fun A hA =>
    TR_shift_unshift c A (fun x hx => ((hTmem A hA).2.1 x hx).1)
  have hφψ : ∀ B, φ (ψ B) = B := fun B => TR_unshift_shift c B
  set G := T.image φ with hG
  have hGsub : G ⊆ (Finset.Icc 1 (n - s - 1)).powersetCard k := by
    intro B hB
    rw [hG, Finset.mem_image] at hB
    obtain ⟨A, hA, rfl⟩ := hB
    obtain ⟨_, hx, hcard⟩ := hTmem A hA
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro y hy
      simp only [hφ, Finset.mem_image] at hy
      obtain ⟨x, hxA, rfl⟩ := hy
      have := hx x hxA
      rw [Finset.mem_Icc]; omega
    · rw [hφ]; simp only
      rw [TR_card_unshift c A (fun x hx' => (hx x hx').1), hcard]
  -- shadow facts
  have hshadow : ∀ H ∈ ∂ G, ψ H ∈ ∂ T ∧ H ⊆ Finset.Icc 1 (n - s - 1) ∧ H.card = k - 1 := by
    intro H hH
    rw [Finset.mem_shadow_iff_exists_mem_card_add_one] at hH
    obtain ⟨A', hA', hHA, hcard⟩ := hH
    have hA'2 := hGsub hA'
    rw [Finset.mem_powersetCard] at hA'2
    rw [hG, Finset.mem_image] at hA'
    obtain ⟨A, hA, rfl⟩ := hA'
    refine ⟨?_, hHA.trans hA'2.1, by omega⟩
    rw [Finset.mem_shadow_iff_exists_mem_card_add_one]
    refine ⟨A, hA, ?_, ?_⟩
    · rw [← hψφ A hA]; exact Finset.map_subset_map.2 hHA
    · have : (ψ (φ A)).card = (φ A).card := Finset.card_map _
      rw [hψφ A hA] at this
      rw [this, hcard]; simp [hψ]
  have hνT : matchingNumber (∂ T) ≤ s :=
    trace_empty_shadow_matching n k s (by omega) (by omega) hkn F hF hinit hν
  have hνG : matchingNumber (∂ G) ≤ s := by
    unfold matchingNumber
    apply Finset.sup_le
    intro M hM
    rw [Finset.mem_filter, Finset.mem_powerset] at hM
    have hinj : Function.Injective ψ := fun a b h => Finset.map_injective _ h
    have hM' : M.image ψ ∈ (∂ T).powerset.filter
        (fun M => ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, ?_⟩
      · intro X hX
        rw [Finset.mem_image] at hX
        obtain ⟨H, hH, rfl⟩ := hX
        exact (hshadow H (hM.1 hH)).1
      · intro X hX Y hY hXY
        rw [Finset.mem_image] at hX hY
        obtain ⟨H, hH, rfl⟩ := hX
        obtain ⟨H', hH', rfl⟩ := hY
        have hne : H ≠ H' := fun h => hXY (by rw [h])
        simp only [hψ]
        rw [Finset.disjoint_map]
        exact hM.2 H hH H' hH' hne
    have := Finset.le_sup (f := Finset.card) hM'
    rw [Finset.card_image_of_injective _ hinj] at this
    unfold matchingNumber at hνT
    exact le_trans this hνT
  refine ⟨G, hGsub, ?_, hνG, ?_, ?_⟩
  · intro A' hA' B' hB' hprec
    rw [hG, Finset.mem_image] at hB' ⊢
    obtain ⟨B, hB, rfl⟩ := hB'
    have hA'2 := hA'
    rw [Finset.mem_powersetCard] at hA'2
    have hψA : ψ A' ∈ (Finset.Icc 1 n).powersetCard k := by
      rw [Finset.mem_powersetCard]
      refine ⟨?_, by simp [hψ, hA'2.2]⟩
      intro y hy
      simp only [hψ, Finset.mem_map, addRightEmbedding_apply] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      have := Finset.mem_Icc.1 (hA'2.1 hx)
      rw [Finset.mem_Icc]; omega
    have hprec' : Precedes (ψ A') B := by
      have := TR_shift_precedes c A' (φ B) hprec
      change Precedes (ψ A') (ψ (φ B)) at this
      rwa [hψφ B hB] at this
    have hAF : ψ A' ∈ F := hinit _ hψA B (hTmem B hB).1 hprec'
    refine ⟨ψ A', ?_, hφψ A'⟩
    rw [hTdef, Finset.mem_filter]
    refine ⟨hAF, ?_⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro y hy
    rw [Finset.mem_inter] at hy
    simp only [hψ, Finset.mem_map, addRightEmbedding_apply] at hy
    obtain ⟨⟨x, hxA, rfl⟩, hy2⟩ := hy
    have := Finset.mem_Icc.1 (hA'2.1 hxA)
    rw [Finset.mem_Icc] at hy2; omega
  · unfold emcMax
    apply Finset.le_sup (f := Finset.card)
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, hνG⟩
    intro H hH
    obtain ⟨_, h1, h2⟩ := hshadow H hH
    exact Finset.mem_powersetCard.2 ⟨h1, h2⟩
  · rw [hG]
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    rw [← hψφ a ha, ← hψφ b hb]
    exact congrArg ψ hab

theorem solution :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ k : ℕ, 2 ≤ k → ∀ n : ℕ,
      (1666 / 1000 : ℝ) * s * ((k : ℝ) - 1) - 1 ≤ ((n - s - 1 : ℕ) : ℝ) →
      ((n - s - 1 : ℕ) : ℝ) ≤ 5 / 3 * s * ((k : ℝ) - 1) →
      emcMax (n - s - 1) (k - 1) s =
        (n - s - 1).choose (k - 1) - (n - s - 1 - s).choose (k - 1) →
      ∀ F : Finset (Finset ℕ), F ⊆ (Finset.Icc 1 n).powersetCard k → IsInitial n k F →
      matchingNumber F ≤ s →
      ((trace s F ∅).card : ℝ) ≤ 399 / 1000 * s * ((n - s - 1).choose (k - 1) : ℝ) := by
  obtain ⟨s₁, hs₁⟩ := layer_family_bound
  refine ⟨max s₁ 10, fun s hs k hk n hlo hhi hemc F hF hinit hν => ?_⟩
  have hs1 : s₁ ≤ s := le_trans (le_max_left _ _) hs
  have hs10 : 10 ≤ s := le_trans (le_max_right _ _) hs
  have hs10r : (10 : ℝ) ≤ s := by exact_mod_cast hs10
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hm1 : (1 : ℝ) ≤ ((n - s - 1 : ℕ) : ℝ) := by nlinarith
  have hm1' : 1 ≤ n - s - 1 := by exact_mod_cast hm1
  have hn : s + 2 ≤ n := by omega
  have hmr : ((n - s - 1 : ℕ) : ℝ) = (n : ℝ) - s - 1 := by
    have : s + 1 ≤ n := by omega
    push_cast [Nat.sub_sub, this]; ring
  have hkn : k * (s + 1) ≤ n := by
    have h : ((k * (s + 1) : ℕ) : ℝ) ≤ n := by
      push_cast
      rw [hmr] at hlo
      nlinarith
    exact_mod_cast h
  obtain ⟨G, hGsub, hGinit, hGν, hGsh, hGcard⟩ := TR_main s k n (by omega) hk hn hkn F hF hinit hν
  rw [← hGcard]
  apply hs₁ s hs1 k hk (n - s - 1) hlo hhi G hGsub hGinit hGν
  rw [hemc] at hGsh
  have hle : (n - s - 1 - s).choose (k - 1) ≤ (n - s - 1).choose (k - 1) :=
    Nat.choose_le_choose _ (Nat.sub_le _ _)
  have : ((∂ G).card : ℝ) ≤ (((n - s - 1).choose (k - 1) - (n - s - 1 - s).choose (k - 1) : ℕ) : ℝ) := by
    exact_mod_cast hGsh
  rw [Nat.cast_sub hle] at this
  exact this
