-- Prove2me | solution 1 for MarginMaxima.Critical.lemma_6_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T08:39:40.794033+00:00
-- url     : https://prove2.me/submissions/f06ffa29-e68a-4e7b-b905-b4bedca435d4

import Mathlib
import Definitions.hex_fe.hex_99.Def_MarginMaxima_Critical_QaryGadget

open MarginMaxima.Critical

namespace P2M_e60f2a36

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Counting lemma: if `S` is a finite set of nonzero vectors closed under nonzero scalars,
then `|A ∩ S| (q - 1) = |S|`. -/
theorem card_filter_mul {n : ℕ} (A : Finset (Fin n → F)) (hA : IsProjReps A)
    (S : Finset (Fin n → F)) (h0 : (0 : Fin n → F) ∉ S)
    (hS : ∀ v ∈ S, ∀ c : F, c ≠ 0 → c • v ∈ S) :
    (A.filter (· ∈ S)).card * (Fintype.card F - 1) = S.card := by
  have hF : (Finset.univ.filter (fun c : F => c ≠ 0)).card = Fintype.card F - 1 := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  rw [← hF, ← Finset.card_product]
  apply Finset.card_bij (fun p _ => p.2 • p.1)
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact hS _ hp.1.2 _ hp.2
  · intro p hp p' hp' h
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp hp'
    have hne : p.2 • p.1 ≠ 0 := smul_ne_zero hp.2 (hA.1 _ hp.1.1)
    obtain ⟨a, _, huniq⟩ := hA.2 _ hne
    have h1 : p.1 = a := huniq p.1 ⟨hp.1.1, p.2, hp.2, rfl⟩
    have h2 : p'.1 = a := huniq p'.1 ⟨hp'.1.1, p'.2, hp'.2, h⟩
    have h12 : p.1 = p'.1 := h1.trans h2.symm
    have h' : p.2 • p'.1 = p'.2 • p'.1 := by rw [← h12]; rw [h12] at h; rw [← h12] at h; exact h
    have := smul_left_injective F (hA.1 _ hp'.1.1) h'
    exact Prod.ext h12 this
  · intro v hv
    have hv0 : v ≠ 0 := fun h => h0 (h ▸ hv)
    obtain ⟨a, ⟨ha, c, hc, hvc⟩, _⟩ := hA.2 v hv0
    refine ⟨(a, c), ?_, hvc.symm⟩
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨ha, ?_⟩, hc⟩
    have : a = c⁻¹ • v := by rw [hvc, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [this]
    exact hS _ hv _ (inv_ne_zero hc)

/-- The number of projective representatives. -/
theorem card_projReps {n : ℕ} (B : Finset (Fin n → F)) (hB : IsProjReps B) :
    B.card * (Fintype.card F - 1) = Fintype.card F ^ n - 1 := by
  have h := card_filter_mul B hB (Finset.univ.filter (fun v : Fin n → F => v ≠ 0))
    (by simp) (by
      intro v hv c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      exact smul_ne_zero hc hv)
  have hfilt : B.filter (· ∈ Finset.univ.filter (fun v : Fin n → F => v ≠ 0)) = B := by
    apply Finset.filter_true_of_mem
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hB.1 a ha
  rw [hfilt] at h
  rw [h, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin]

theorem card_projReps_real {n : ℕ} (B : Finset (Fin n → F)) (hB : IsProjReps B) :
    (B.card : ℝ) = ((Fintype.card F : ℝ) ^ n - 1) / (Fintype.card F - 1) := by
  have h := card_projReps B hB
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hqn : 1 ≤ Fintype.card F ^ n := Nat.one_le_pow _ _ (by omega)
  have hqr : (1 : ℝ) < Fintype.card F := by exact_mod_cast hq
  rw [eq_div_iff (by linarith)]
  have h' : ((B.card * (Fintype.card F - 1) : ℕ) : ℝ) = ((Fintype.card F ^ n - 1 : ℕ) : ℝ) := by
    rw [h]
  push_cast [Nat.cast_sub (le_of_lt hq), Nat.cast_sub hqn] at h'
  linarith

/-- The agreement bound off the line. -/
theorem agree_bound {t e : ℕ} (ht : 1 ≤ t) (A : Finset (Fin t → F)) (hA : IsProjReps A)
    (D : Matrix (Fin t) (Fin e) F) (β : Fin e → F)
    (hD : ¬ ∃ c : Fin t → F, D = Matrix.vecMulVec c β) :
    (A.filter fun a => ∃ c : F, Matrix.vecMul a D = c • β).card * (Fintype.card F - 1) + 1
      ≤ Fintype.card F ^ (t - 1) := by
  let W : Submodule F (Fin t → F) := (Submodule.span F {β}).comap D.vecMulLinear
  have hmemW : ∀ a, a ∈ W ↔ ∃ c : F, Matrix.vecMul a D = c • β := by
    intro a
    simp only [W, Submodule.mem_comap, Matrix.vecMulLinear_apply, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩; exact ⟨c, hc.symm⟩
    · rintro ⟨c, hc⟩; exact ⟨c, hc.symm⟩
  have hWtop : W ≠ ⊤ := by
    intro hW
    apply hD
    have : ∀ i, ∃ c : F, D i = c • β := by
      intro i
      have hi : (Pi.single i 1 : Fin t → F) ∈ W := hW ▸ Submodule.mem_top
      obtain ⟨c, hc⟩ := (hmemW _).1 hi
      refine ⟨c, ?_⟩
      rw [Matrix.single_one_vecMul] at hc
      exact hc
    choose c hc using this
    refine ⟨c, ?_⟩
    ext i j
    rw [hc i, Matrix.vecMulVec_apply]
    rfl
  have hcardW : (Finset.univ.filter fun a => ∃ c : F, Matrix.vecMul a D = c • β).card
      ≤ Fintype.card F ^ (t - 1) := by
    have h1 : Nat.card W = (Finset.univ.filter fun a => ∃ c : F, Matrix.vecMul a D = c • β).card := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight hmemW), Nat.card_eq_fintype_card,
        Fintype.card_subtype]
    have h2 : Nat.card W = Nat.card F ^ Module.finrank F W := Module.natCard_eq_pow_finrank
    have h3 : Module.finrank F W < t := by
      have := Submodule.finrank_lt hWtop
      simpa using this
    rw [← h1, h2, Nat.card_eq_fintype_card]
    exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
  have hS0 : (0 : Fin t → F) ∉
      (Finset.univ.filter fun a => ∃ c : F, Matrix.vecMul a D = c • β).erase 0 :=
    Finset.notMem_erase _ _
  have hSsmul : ∀ v ∈ (Finset.univ.filter fun a => ∃ c : F, Matrix.vecMul a D = c • β).erase 0,
      ∀ c : F, c ≠ 0 → c • v ∈
        (Finset.univ.filter fun a => ∃ c : F, Matrix.vecMul a D = c • β).erase 0 := by
    intro v hv c hc
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    obtain ⟨hv0, c', hc'⟩ := hv
    refine ⟨smul_ne_zero hc hv0, c * c', ?_⟩
    rw [Matrix.smul_vecMul, hc', smul_smul]
  have hcount := card_filter_mul A hA _ hS0 hSsmul
  have hfilt : A.filter (· ∈ (Finset.univ.filter fun a => ∃ c : F, Matrix.vecMul a D = c • β).erase 0)
      = A.filter fun a => ∃ c : F, Matrix.vecMul a D = c • β := by
    apply Finset.filter_congr
    intro a ha
    simp [Finset.mem_erase, hA.1 a ha]
  have hScard : ((Finset.univ.filter fun a => ∃ c : F, Matrix.vecMul a D = c • β).erase 0).card + 1
      = (Finset.univ.filter fun a => ∃ c : F, Matrix.vecMul a D = c • β).card := by
    apply Finset.card_erase_add_one
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨0, by simp⟩
  rw [hfilt] at hcount
  omega

end P2M_e60f2a36

theorem solution {F : Type} [Field F] [Fintype F] [DecidableEq F] (t e : ℕ) (ht : 2 ≤ t)
    (he : 1 ≤ e) (A : Finset (Fin t → F)) (hA : IsProjReps A) :
    (∀ (x : Matrix (Fin t) (Fin e) F) (β : Fin e → F), β ≠ 0 →
        (∀ Y ∈ qLine x β, qAgree A x β Y = A.card) ∧
        (∀ Y ∉ qLine x β,
          (qAgree A x β Y : ℝ) ≤ ((Fintype.card F : ℝ) ^ (t - 1) - 1) / (Fintype.card F - 1) ∧
          ((Fintype.card F : ℝ) ^ (t - 1) - 1) / (Fintype.card F - 1) ≤
            (A.card : ℝ) / Fintype.card F)) ∧
      (∀ (x : Matrix (Fin t) (Fin e) F) (β β' : Fin e → F), β ≠ 0 → β' ≠ 0 →
        (¬ ∃ c : F, β' = c • β) → qLine x β ∩ qLine x β' = {x}) ∧
      (∀ β : Fin e → F, β ≠ 0 → Setoid.IsPartition (Set.range fun x : Matrix (Fin t) (Fin e) F => qLine x β)) ∧
      (∀ Bs : Finset (Fin e → F), IsProjReps Bs →
        (Bs.card : ℝ) = ((Fintype.card F : ℝ) ^ e - 1) / (Fintype.card F - 1)) := by
  have hq : 1 < Fintype.card F := Fintype.one_lt_card
  have hqr : (1 : ℝ) < Fintype.card F := by exact_mod_cast hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x β hβ
    refine ⟨?_, ?_⟩
    · intro Y hY
      obtain ⟨c, rfl⟩ := hY
      unfold qAgree
      rw [Finset.filter_true_of_mem]
      intro a _
      refine ⟨a ⬝ᵥ c, ?_⟩
      rw [add_sub_cancel_left, Matrix.vecMul_vecMulVec]
    · intro Y hY
      have hD : ¬ ∃ c : Fin t → F, Y - x = Matrix.vecMulVec c β := by
        rintro ⟨c, hc⟩
        apply hY
        exact ⟨c, by rw [← hc]; abel⟩
      have hb := P2M_e60f2a36.agree_bound (by omega) A hA (Y - x) β hD
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ (by linarith)]
        unfold qAgree
        have hb' : (((A.filter fun a => ∃ c : F, Matrix.vecMul a (Y - x) = c • β).card *
            (Fintype.card F - 1) + 1 : ℕ) : ℝ) ≤ ((Fintype.card F ^ (t - 1) : ℕ) : ℝ) := by
          exact_mod_cast hb
        push_cast [Nat.cast_sub (le_of_lt hq)] at hb'
        linarith
      · have hAr := P2M_e60f2a36.card_projReps_real A hA
        rw [hAr, div_div, div_le_div_iff₀ (by linarith) (by nlinarith)]
        have hpow : (Fintype.card F : ℝ) ^ t = (Fintype.card F : ℝ) ^ (t - 1) * Fintype.card F := by
          rw [← pow_succ]
          congr 1
          omega
        rw [hpow]
        have h1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) ^ (t - 1) := one_le_pow₀ (le_of_lt hqr)
        nlinarith
  · intro x β β' hβ hβ' hnot
    ext Y
    simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨c, rfl⟩, ⟨c', hc'⟩⟩
      have hcc : Matrix.vecMulVec c β = Matrix.vecMulVec c' β' := add_left_cancel hc'
      have hc0 : c = 0 := by
        by_contra hne
        obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := Function.ne_iff.mp hne
        have hrow : ∀ j, c i * β j = c' i * β' j := fun j => by
          have := congrFun (congrFun hcc i) j
          simpa [Matrix.vecMulVec_apply] using this
        by_cases hc'i : c' i = 0
        · apply hβ
          funext j
          have := hrow j
          rw [hc'i, zero_mul] at this
          simpa [hi] using this
        · apply hnot
          refine ⟨c i / c' i, ?_⟩
          funext j
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [div_mul_eq_mul_div, eq_div_iff hc'i]
          linear_combination (-1 : F) * hrow j
      subst hc0
      simp
    · rintro rfl
      exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  · intro β hβ
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx⟩
      have : x ∈ qLine x β := ⟨0, by simp⟩
      have hx' : qLine x β = ∅ := hx
      rw [hx'] at this
      exact this
    · intro a
      refine ⟨qLine a β, ⟨⟨a, rfl⟩, ⟨0, by simp⟩⟩, ?_⟩
      rintro b ⟨⟨x, rfl⟩, hab⟩
      obtain ⟨c₀, hc₀⟩ := hab
      ext Y
      constructor
      · rintro ⟨c, rfl⟩
        refine ⟨c - c₀, ?_⟩
        rw [hc₀, Matrix.sub_vecMulVec]
        abel
      · rintro ⟨c, rfl⟩
        refine ⟨c + c₀, ?_⟩
        rw [hc₀, Matrix.add_vecMulVec]
        abel
  · intro Bs hBs
    exact P2M_e60f2a36.card_projReps_real Bs hBs
