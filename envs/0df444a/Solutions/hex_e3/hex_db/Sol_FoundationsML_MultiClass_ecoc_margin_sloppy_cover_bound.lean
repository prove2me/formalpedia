-- Prove2me | solution 1 for FoundationsML.MultiClass.ecoc_margin_sloppy_cover_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:40:47.018053+00:00
-- url     : https://prove2.me/submissions/2675f522-255d-4e45-83c3-620756dfaf08

import Theorems.hex_e2.hex_12.Thm_FoundationsML_MultiClass_ecoc_margin_vote_scale_discretization
import Theorems.hex_4f.hex_81.Thm_FoundationsML_MultiClass_ecoc_margin_sloppy_cover_sampling
import Theorems.hex_2b.hex_49.Thm_FoundationsML_MultiClass_ecoc_sloppy_cover_cardinality

open FoundationsML.RademacherVC FoundationsML.MultiClass

theorem solution {X Y : Type*} [Fintype Y] [DecidableEq Y] [Nontrivial Y] {m ℓ N d : ℕ}
    (hℓ : 2 ≤ ℓ) (hN : 0 < N) (hd : 0 < d) (hdm : d ≤ m * ℓ)
    (H : Set (X × Fin ℓ → Bool)) (hH : HasVCDim H d)
    (M : Y → Fin ℓ → ℝ) (hM : ∀ r s, |M r s| ≤ 1) (x : Fin m → X) (y : Fin m → Y)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : Finset ((Fin N → (X × Fin ℓ → Bool)) × ℕ),
      (C.card : ℝ) ≤ (Real.exp 1 * (m * ℓ : ℕ) / d) ^ (d * N) * ⌈Real.log ℓ / (2 * ε ^ 2)⌉₊ ∧
      ∀ (J : Type) [Fintype J] (α : J → ℝ), (∀ j, 0 ≤ α j) → ∑ j, α j = 1 →
      ∀ hJ : J → (X × Fin ℓ → Bool), (∀ j, hJ j ∈ H) → ∀ η : ℝ, 0 < η →
      ∃ p ∈ C,
        ((Finset.univ.filter fun i : Fin m => 2 * ε <
          |(1 / 2) * ((-(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (M (y i) s *
                ∑ j, α j * (if hJ j (x i, s) then (1 : ℝ) else -1)))))) -
              (Finset.univ.erase (y i)).sup' Finset.univ_nontrivial.erase_nonempty
                (fun r => -(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (M r s *
                  ∑ j, α j * (if hJ j (x i, s) then (1 : ℝ) else -1))))))) -
            (1 / 2) * ((-(1 / (Real.log ℓ / (p.2 * ε))) * Real.log ((1 / (ℓ : ℝ)) *
                ∑ s, Real.exp (-((Real.log ℓ / (p.2 * ε)) * (M (y i) s * ((1 / (N : ℝ)) *
                  ∑ k, (if p.1 k (x i, s) then (1 : ℝ) else -1))))))) -
              (Finset.univ.erase (y i)).sup' Finset.univ_nontrivial.erase_nonempty
                (fun r => -(1 / (Real.log ℓ / (p.2 * ε))) * Real.log ((1 / (ℓ : ℝ)) *
                  ∑ s, Real.exp (-((Real.log ℓ / (p.2 * ε)) * (M r s * ((1 / (N : ℝ)) *
                    ∑ k, (if p.1 k (x i, s) then (1 : ℝ) else -1))))))))|).card : ℝ) / m ≤
          2 * ℓ * Real.exp (-(N * ε ^ 2 / 2)) := by
  classical
  have hℓ0 : 0 < ℓ := by omega
  set z : Fin (m * ℓ) → X × Fin ℓ := fun q => (x (finProdFinEquiv.symm q).1,
    (finProdFinEquiv.symm q).2) with hz
  obtain ⟨H', hH'sub, hbeh, -, hcard⟩ :=
    ecoc_sloppy_cover_cardinality H d hH hd (m * ℓ) hdm z N ε ℓ
  set Nε := ⌈Real.log ℓ / (2 * ε ^ 2)⌉₊ with hNε
  refine ⟨((Finset.univ : Finset (Fin N → H')).image (fun g => fun k => (g k).1)) ×ˢ
    Finset.Icc 1 Nε, ?_, ?_⟩
  · rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul]
    refine le_trans ?_ hcard
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast (Finset.card_image_le.trans (by rw [Finset.card_univ]))
  · intro J _ α hα0 hα1 hJ hJH η hη
    -- scale index from Lemma 4
    obtain ⟨i0, hi1, hiN, h4⟩ := ecoc_margin_vote_scale_discretization ℓ hℓ ε hε η hη
    have hlog : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast (by omega : 1 < ℓ))
    have hη' : 0 < Real.log ℓ / (i0 * ε) := by
      have : (0 : ℝ) < i0 := by exact_mod_cast hi1
      positivity
    -- behaviour-equivalent representatives
    have hrep := fun j => hbeh (hJ j) (hJH j)
    choose hhat hhatmem hhatag using hrep
    have hag : ∀ j (i : Fin m) (s : Fin ℓ), hhat j (x i, s) = hJ j (x i, s) := by
      intro j i s
      have := hhatag j (finProdFinEquiv (i, s))
      simpa only [hz, Equiv.symm_apply_apply] using this
    obtain ⟨g, hg⟩ := ecoc_margin_sloppy_cover_sampling hℓ0 hN M hM y α hα0 hα1
      (fun j i s => if hhat j (x i, s) then (1 : ℝ) else -1)
      (fun j i s => by split_ifs <;> simp) ε η _ hε hη hη' h4
    refine ⟨(fun k => hhat (g k), i0), ?_, ?_⟩
    · refine Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨fun k => ⟨hhat (g k), hhatmem (g k)⟩,
        Finset.mem_univ _, rfl⟩, Finset.mem_Icc.2 ⟨hi1, hiN⟩⟩
    · simp only [hag] at hg ⊢
      exact hg
