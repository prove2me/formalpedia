-- Prove2me | solution 1 for FTQLPhases.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:15:36.09611+00:00
-- url     : https://prove2.me/submissions/8c2ba13c-132d-4ffa-bf8d-b0fed124514d

import Mathlib
import Definitions.hex_10.hex_a3.Def_FTQLPhases_Basic
import Definitions.hex_cb.hex_0a.Def_FTQLPhases_Noise
import Theorems.hex_c8.hex_54.Thm_FTQLPhases_proposition_1

open Matrix
open FTQLPhases

namespace P2

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} [NeZero d]

/-- The Kraus channel `{√pr(α) K_{α,j}}` of a valid decomposition. -/
noncomputable def toQChannel (D : KDecomp V d) (hD : D.IsValid) :
    WildeQIT.QChannel (Cfg V d) (Cfg V d) where
  ι := Σ i : D.ι, D.κ i
  K := fun p => ((Real.sqrt (D.pr p.1) : ℝ) : ℂ) • D.K p.1 p.2
  complete := by
    rw [Fintype.sum_sigma]
    have h : ∀ i : D.ι, ∑ j : D.κ i, (((Real.sqrt (D.pr i) : ℝ) : ℂ) • D.K i j)ᴴ *
        (((Real.sqrt (D.pr i) : ℝ) : ℂ) • D.K i j) = ((D.pr i : ℝ) : ℂ) • 1 := by
      intro i
      simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [← Finset.smul_sum, hD.2.2 i]
      congr 1
      rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hD.1 i)]
    simp_rw [h]
    rw [← Finset.sum_smul]
    have : ∑ i, ((D.pr i : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_sum, hD.2.1]; simp
    rw [this, one_smul]

lemma toQChannel_apply (D : KDecomp V d) (hD : D.IsValid) (X : Op V d) :
    (toQChannel D hD).apply X = D.apply X := by
  unfold WildeQIT.QChannel.apply toQChannel KDecomp.apply KDecomp.chan
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (hD.1 i)]

lemma isChannel_of_represents (D : KDecomp V d) (N : SupOp (Cfg V d) (Cfg V d))
    (hD : D.Represents N) : IsChannel N :=
  ⟨toQChannel D hD.1, fun X => by rw [toQChannel_apply, hD.2]⟩


/-- Products of operators supported in `A` and in `B` are supported in `A ∪ B`. -/
lemma opSuppIn_mul (K J : Op V d) (A B : Finset V) (hK : OpSuppIn K A) (hJ : OpSuppIn J B) :
    OpSuppIn (K * J) (A ∪ B) := by
  constructor
  · rintro x y ⟨q, hq, hxy⟩
    rw [Finset.mem_union, not_or] at hq
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero (fun z _ => ?_)
    by_cases hxz : x q = z q
    · have : J z y = 0 := hJ.1 z y ⟨q, hq.2, fun h => hxy (hxz.trans h)⟩
      rw [this, mul_zero]
    · have : K x z = 0 := hK.1 x z ⟨q, hq.1, hxz⟩
      rw [this, zero_mul]
  · intro x y x' y' hagree hxy hxy'
    rw [Matrix.mul_apply, Matrix.mul_apply]
    set δ : Cfg V d := fun q => if q ∈ A ∪ B then 0 else x' q - x q with hδ
    refine Fintype.sum_equiv (Equiv.addRight δ) _ _ (fun z => ?_)
    simp only [Equiv.coe_addRight]
    have hzδ : ∀ q, (z + δ) q = if q ∈ A ∪ B then z q else z q + x' q - x q := by
      intro q
      simp only [Pi.add_apply, hδ]
      split_ifs <;> ring
    have hKeq : K x z = K x' (z + δ) := by
      by_cases hoff : ∀ q, q ∉ A → x q = z q
      · apply hK.2 x z x' (z + δ)
        · intro q hq
          refine ⟨(hagree q (Finset.mem_union_left _ hq)).1, ?_⟩
          rw [hzδ, if_pos (Finset.mem_union_left _ hq)]
        · exact hoff
        · intro q hq
          rw [hzδ]
          split_ifs with hAB
          · have hqB : q ∈ B := by
              rcases Finset.mem_union.mp hAB with h | h
              · exact absurd h hq
              · exact h
            rw [← (hagree q hAB).1]; exact hoff q hq
          · rw [← hoff q hq]; ring
      · push_neg at hoff
        obtain ⟨q, hqA, hne⟩ := hoff
        rw [hK.1 x z ⟨q, hqA, hne⟩, hK.1 x' (z + δ) ⟨q, hqA, ?_⟩]
        rw [hzδ]
        split_ifs with hAB
        · rw [← (hagree q hAB).1]; exact hne
        · intro h; apply hne; linear_combination h
    have hJeq : J z y = J (z + δ) y' := by
      by_cases hoff : ∀ q, q ∉ B → z q = y q
      · apply hJ.2 z y (z + δ) y'
        · intro q hq
          refine ⟨?_, (hagree q (Finset.mem_union_right _ hq)).2⟩
          rw [hzδ, if_pos (Finset.mem_union_right _ hq)]
        · exact hoff
        · intro q hq
          rw [hzδ]
          split_ifs with hAB
          · rw [← (hagree q hAB).2]; exact hoff q hq
          · have h1 := hxy q hAB
            have h2 := hxy' q hAB
            rw [hoff q hq, ← h2, ← h1]; ring
      · push_neg at hoff
        obtain ⟨q, hqB, hne⟩ := hoff
        rw [hJ.1 z y ⟨q, hqB, hne⟩, hJ.1 (z + δ) y' ⟨q, hqB, ?_⟩]
        rw [hzδ]
        split_ifs with hAB
        · rw [← (hagree q hAB).2]; exact hne
        · have h1 := hxy q hAB
          have h2 := hxy' q hAB
          intro h; apply hne
          rw [← h1]
          linear_combination h - h2
    rw [hKeq, hJeq]

/-- The composition of two Kraus channels. -/
noncomputable def prodQChannel (N₁ N₂ : WildeQIT.QChannel (Cfg V d) (Cfg V d)) :
    WildeQIT.QChannel (Cfg V d) (Cfg V d) where
  ι := N₁.ι × N₂.ι
  K := fun p => N₁.K p.1 * N₂.K p.2
  complete := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have : ∀ b, ∑ a, (N₁.K a * N₂.K b)ᴴ * (N₁.K a * N₂.K b) = (N₂.K b)ᴴ * N₂.K b := by
      intro b
      have e : ∀ a, (N₁.K a * N₂.K b)ᴴ * (N₁.K a * N₂.K b) =
          (N₂.K b)ᴴ * ((N₁.K a)ᴴ * N₁.K a) * N₂.K b := by
        intro a
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      simp_rw [e]
      rw [← Finset.sum_mul, ← Finset.mul_sum, N₁.complete, Matrix.mul_one]
    simp_rw [this]
    exact N₂.complete

lemma prodQChannel_apply (N₁ N₂ : WildeQIT.QChannel (Cfg V d) (Cfg V d)) (X : Op V d) :
    (prodQChannel N₁ N₂).apply X = N₁.apply (N₂.apply X) := by
  unfold WildeQIT.QChannel.apply prodQChannel
  simp only
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

lemma channelSuppIn_comp (f g : SupOp (Cfg V d) (Cfg V d)) (A B : Finset V)
    (hf : ChannelSuppIn f A) (hg : ChannelSuppIn g B) : ChannelSuppIn (f ∘ g) (A ∪ B) := by
  obtain ⟨N₁, h1, h1s⟩ := hf
  obtain ⟨N₂, h2, h2s⟩ := hg
  refine ⟨prodQChannel N₁ N₂, fun X => ?_, fun p => ?_⟩
  · rw [prodQChannel_apply, h2, h1]; rfl
  · exact opSuppIn_mul _ _ A B (h1s p.1) (h2s p.2)

lemma chanSupp_comp_subset (f g : SupOp (Cfg V d) (Cfg V d)) :
    chanSupp (f ∘ g) ⊆ chanSupp f ∪ chanSupp g := by
  intro q hq
  by_contra hcon
  rw [Finset.mem_union, not_or] at hcon
  unfold chanSupp at hcon hq
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hcon hq
  obtain ⟨⟨A, hA, hqA⟩, ⟨B, hB, hqB⟩⟩ := hcon
  have := hq (A ∪ B) (channelSuppIn_comp f g A B hA hB)
  rw [Finset.mem_union] at this
  tauto


lemma comp_chan (D₁ D₂ : KDecomp V d) (p : D₁.ι × D₂.ι) :
    (D₁.comp D₂).chan p = D₁.chan p.1 ∘ D₂.chan p.2 := by
  funext X
  unfold KDecomp.chan KDecomp.comp
  simp only [Function.comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

lemma chan_linear (D : KDecomp V d) (i : D.ι) {σ : Type} (s : Finset σ) (c : σ → ℂ)
    (Y : σ → Op V d) : D.chan i (∑ a ∈ s, c a • Y a) = ∑ a ∈ s, c a • D.chan i (Y a) := by
  unfold KDecomp.chan
  simp_rw [Matrix.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  rw [Finset.sum_comm]

lemma comp_valid (D₁ D₂ : KDecomp V d) (h1 : D₁.IsValid) (h2 : D₂.IsValid) :
    (D₁.comp D₂).IsValid := by
  refine ⟨fun p => mul_nonneg (h1.1 p.1) (h2.1 p.2), ?_, fun p => ?_⟩
  · show ∑ p : D₁.ι × D₂.ι, D₁.pr p.1 * D₂.pr p.2 = 1
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [h2.2.1, ← Finset.sum_mul, h1.2.1, one_mul]
  · show ∑ q : D₁.κ p.1 × D₂.κ p.2, (D₁.K p.1 q.1 * D₂.K p.2 q.2)ᴴ *
        (D₁.K p.1 q.1 * D₂.K p.2 q.2) = 1
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have : ∀ b, ∑ a, (D₁.K p.1 a * D₂.K p.2 b)ᴴ * (D₁.K p.1 a * D₂.K p.2 b) =
        (D₂.K p.2 b)ᴴ * D₂.K p.2 b := by
      intro b
      have e : ∀ a, (D₁.K p.1 a * D₂.K p.2 b)ᴴ * (D₁.K p.1 a * D₂.K p.2 b) =
          (D₂.K p.2 b)ᴴ * ((D₁.K p.1 a)ᴴ * D₁.K p.1 a) * D₂.K p.2 b := by
        intro a
        rw [Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      simp_rw [e]
      rw [← Finset.sum_mul, ← Finset.mul_sum, h1.2.2 p.1, Matrix.mul_one]
    simp_rw [this]
    exact h2.2.2 p.2

lemma comp_apply (D₁ D₂ : KDecomp V d) (X : Op V d) :
    (D₁.comp D₂).apply X = D₁.apply (D₂.apply X) := by
  show ∑ p : D₁.ι × D₂.ι, (((D₁.pr p.1 * D₂.pr p.2 : ℝ)) : ℂ) • (D₁.comp D₂).chan p X =
    ∑ i, ((D₁.pr i : ℝ) : ℂ) • D₁.chan i (∑ i', ((D₂.pr i' : ℝ) : ℂ) • D₂.chan i' X)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [chan_linear, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i' _ => ?_)
  rw [comp_chan, smul_smul]
  push_cast
  rfl

lemma comp_bounded (D₁ D₂ : KDecomp V d) (h1 : D₁.IsValid) (h2 : D₂.IsValid) (τ₁ τ₂ : ℝ)
    (hb1 : IsBoundedDist D₁.pr (fun i => chanSupp (D₁.chan i)) τ₁)
    (hb2 : IsBoundedDist D₂.pr (fun i => chanSupp (D₂.chan i)) τ₂) :
    IsBoundedDist (D₁.comp D₂).pr (fun p => chanSupp ((D₁.comp D₂).chan p)) (τ₁ + τ₂) := by
  intro A
  have hs1 : HasSum D₁.pr 1 := by
    have := hasSum_fintype D₁.pr; rwa [h1.2.1] at this
  have hs2 : HasSum D₂.pr 1 := by
    have := hasSum_fintype D₂.pr; rwa [h2.2.1] at this
  have hP1 := FTQLPhases.proposition_1 D₁.pr D₂.pr h1.1 h2.1 hs1 hs2
    (fun i => chanSupp (D₁.chan i)) (fun i => chanSupp (D₂.chan i)) τ₁ τ₂
    (fun A => by rw [tsum_fintype]; exact hb1 A) (fun A => by rw [tsum_fintype]; exact hb2 A) A
  rw [tsum_fintype] at hP1
  show (∑ p : D₁.ι × D₂.ι,
      if A ⊆ chanSupp ((D₁.comp D₂).chan p) then D₁.pr p.1 * D₂.pr p.2 else 0) ≤ _
  refine le_trans (Finset.sum_le_sum (fun p _ => ?_)) hP1
  rw [comp_chan]
  split_ifs with ha hb
  · exact le_rfl
  · exact absurd (ha.trans (chanSupp_comp_subset _ _)) hb
  · exact mul_nonneg (h1.1 _) (h2.1 _)
  · exact le_rfl

lemma locStoch_comp (τ₁ τ₂ : ℝ) (N₁ N₂ : SupOp (Cfg V d) (Cfg V d))
    (h1 : N₁ ∈ LocStoch (V := V) (d := d) τ₁) (h2 : N₂ ∈ LocStoch (V := V) (d := d) τ₂) :
    N₁ ∘ N₂ ∈ LocStoch (V := V) (d := d) (τ₁ + τ₂) := by
  obtain ⟨D₁, hD₁, hb₁⟩ := h1
  obtain ⟨D₂, hD₂, hb₂⟩ := h2
  refine ⟨D₁.comp D₂, ⟨comp_valid D₁ D₂ hD₁.1 hD₂.1, fun X => ?_⟩,
    comp_bounded D₁ D₂ hD₁.1 hD₂.1 τ₁ τ₂ hb₁ hb₂⟩
  rw [comp_apply, hD₂.2, hD₁.2]
  rfl

end P2

/-- **Proposition 2.** The class of local stochastic noise `L_λ` satisfies Definition 5; moreover
`L_{τ₁} ∘ L_{τ₂} ⊆ L_{τ₁+τ₂}` for all `τ₁, τ₂ ≥ 0`. -/
theorem solution {V : ℕ → Type} [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)] {d : ℕ} [NeZero d] :
    IsParametrizedClass (V := V) (d := d) (fun τ k => LocStoch τ) ∧
    ∀ τ₁ τ₂ : ℝ, 0 ≤ τ₁ → 0 ≤ τ₂ → ∀ k,
      ∀ N₁ ∈ LocStoch (V := V k) (d := d) τ₁, ∀ N₂ ∈ LocStoch (V := V k) (d := d) τ₂,
        N₁ ∘ N₂ ∈ LocStoch (V := V k) (d := d) (τ₁ + τ₂) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro τ k N hN
    obtain ⟨D, hD, _⟩ := hN
    exact P2.isChannel_of_represents D N hD
  · intro κ τ hκ hκτ _ k N hN
    obtain ⟨D, hD, hb⟩ := hN
    exact ⟨D, hD, fun A => (hb A).trans (pow_le_pow_left₀ hκ hκτ _)⟩
  · intro τ hτ _
    exact ⟨τ, hτ, fun k => subset_rfl⟩
  · intro τ₁ τ₂ _ _ _ k N₁ h₁ N₂ h₂
    exact P2.locStoch_comp τ₁ τ₂ N₁ N₂ h₁ h₂
  · intro τ₁ τ₂ _ _ k N₁ h₁ N₂ h₂
    exact P2.locStoch_comp τ₁ τ₂ N₁ N₂ h₁ h₂
