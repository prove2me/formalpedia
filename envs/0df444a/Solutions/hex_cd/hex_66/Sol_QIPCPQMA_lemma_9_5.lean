-- Prove2me | solution 1 for QIPCPQMA.lemma_9_5
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T21:52:46.12357+00:00
-- url     : https://prove2.me/submissions/f5f96251-71b0-4635-b4b5-3dfd9b5ae7d0

import Definitions.hex_21.hex_e6.Def_QIPCPQMA_PCPP
import Definitions.hex_4c.hex_97.Def_QIPCPQMA_Extract

namespace Sol
open Matrix QIPCPQMA
open Classical

lemma acc_nonneg {Inst : Type*} {ly lw lr : ℕ} (T : PCPPVerifier Inst ly lw lr) (u : Inst)
    (y : F2Vec ly) (π : F2Vec lw) : 0 ≤ T.accProb u y π := by
  unfold PCPPVerifier.accProb; positivity

lemma acc_le_one {Inst : Type*} {ly lw lr : ℕ} (T : PCPPVerifier Inst ly lw lr) (u : Inst)
    (y : F2Vec ly) (π : F2Vec lw) : T.accProb u y π ≤ 1 := by
  unfold PCPPVerifier.accProb
  rw [div_le_one (by positivity)]
  have h := Finset.card_le_univ (Finset.univ.filter fun ρ : Fin lr → Bool => T.decide u y π ρ = true)
  have h2 : Fintype.card (Fin lr → Bool) = 2 ^ lr := by simp
  rw [h2] at h
  exact_mod_cast h

lemma far_lt {Inst : Type*} {ly lw lr : ℕ} (T : PCPPVerifier Inst ly lw lr)
    (L : Inst → F2Vec ly → Prop) (δ s : ℝ) (hT : IsPCPP T L δ s) (g : Inst → F2Vec ly → Prop)
    (hcond : ∀ u e, (∃ z, L u z ∧ relDist e z ≤ δ) → g u e) (u : Inst) (e : F2Vec ly)
    (hg : ¬ g u e) (π : F2Vec lw) : T.accProb u e π < s := by
  apply hT.2.2.2.2.2 u e
  intro z hz
  by_contra hle
  exact hg (hcond u e ⟨z, hz, not_lt.1 hle⟩)

lemma hw_le0 {n : ℕ} (y : F2Vec n) (hn : n = 0) : hw y = 0 := by
  subst hn; simp [hw]

theorem l64 (C : CodeSetup) (W : PauliBasis) (u v : F2Vec C.M)
    (hu : C.H W *ᵥ u = 0) (hv : C.H W *ᵥ v = 0) (huv : (hamming u v : ℕ∞) < C.dW W) :
    C.K W *ᵥ u = C.K W *ᵥ v := by
  have hw0 : C.H W *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, hu, hv, sub_zero]
  have hmem : (u - v) ∈ Set.range (fun y => (C.H' W)ᵀ *ᵥ y) := by
    by_contra hn
    have : C.dW W ≤ (hw (u - v) : ℕ∞) := by
      unfold CodeSetup.dW dqW
      exact iInf₂_le (u - v) ⟨hw0, hn⟩
    exact absurd huv (not_lt.2 this)
  obtain ⟨y, hy⟩ := hmem
  have hK : C.K W * (C.H' W)ᵀ = 0 := by
    cases W
    · exact C.logical.2.2.2.2.2.2.2.1
    · exact C.logical.2.2.2.2.2.2.2.2
  have : C.K W *ᵥ (u - v) = 0 := by
    rw [← hy]; simp only []; rw [Matrix.mulVec_mulVec, hK, Matrix.zero_mulVec]
  rw [Matrix.mulVec_sub] at this; exact sub_eq_zero.1 this

theorem l65 (C : CodeSetup) (W : PauliBasis) (p : F2Vec C.M)
    (hp : BelowEtaD (C.η W) (C.dW W) (hw p)) (v : F2Vec (C.BW W)) :
    C.K W *ᵥ (C.E W *ᵥ C.D W (p + C.E W *ᵥ v)) = C.K W *ᵥ (C.E W *ᵥ v) := by
  have hgen : IsGenerator (C.H W) (C.E W) := by
    cases W
    · exact C.genX
    · exact C.genZ
  have hloc : IsLocalDecoder (C.H W) (C.H' W) (C.E W) (C.D W) (C.η W) := by
    cases W
    · exact C.locX
    · exact C.locZ
  obtain ⟨hη, hl⟩ := hloc
  have h1 := hl p v hp
  apply l64 C W _ _ (hgen.1 _) (hgen.1 _)
  have hham : hamming (C.E W *ᵥ C.D W (p + C.E W *ᵥ v)) (C.E W *ᵥ v)
      = hw (C.E W *ᵥ v + C.E W *ᵥ C.D W (C.E W *ᵥ v + p)) := by
    unfold hamming; congr 1
    rw [add_comm p]
    ext i; simp only [Pi.sub_apply, Pi.add_apply]; rw [CharTwo.sub_eq_add, add_comm]
  rw [hham, ← ENat.toENNReal_lt, ENat.toENNReal_coe]
  unfold BelowEtaD at hp
  calc ((hw (C.E W *ᵥ v + C.E W *ᵥ C.D W (C.E W *ᵥ v + p)) : ℕ) : ENNReal)
      = ENNReal.ofReal (hw (C.E W *ᵥ v + C.E W *ᵥ C.D W (C.E W *ᵥ v + p)) : ℕ) :=
        (ENNReal.ofReal_natCast _).symm
    _ ≤ ENNReal.ofReal ((hw p : ℝ) / C.η W) := ENNReal.ofReal_le_ofReal h1
    _ = ENNReal.ofReal (hw p) / ENNReal.ofReal (C.η W) := ENNReal.ofReal_div_of_pos hη
    _ < _ := by
        rw [ENNReal.div_lt_iff (Or.inl (by simpa using hη)) (Or.inl ENNReal.ofReal_ne_top)]
        rwa [mul_comm]


theorem l95 (C : CodeSetup) (W : PauliBasis) {P : Type*} [Fintype P] {la lr : ℕ}
    (f : F2Vec C.B → ZMod 2) (h : F2Vec C.M → ZMod 2)
    (hh : ∀ x, h x = f (C.K W *ᵥ (C.E W *ᵥ C.D W x)))
    (T : PCPPVerifier (ZMod 2) C.M la lr) (δ s : ℝ)
    (hT : IsPCPP T (fun b x => f (C.K W *ᵥ (C.E W *ᵥ C.D W x)) = b ∧ C.H W *ᵥ x = 0) δ s)
    (hδ : BelowEtaD (C.η W) (C.dW W) (δ * C.M))
    (α : (P × F2Vec C.M) × ZMod 2 × F2Vec C.M × F2Vec la → ℂ) (hα : nsq α = 1) :
    -s + ∑ q, ‖α q‖ ^ 2 * (if h q.2.2.1 ≠ q.2.1 then 1 else 0) ≤ pcppReject T α := by
  have hs : 0 ≤ s := hT.2.2.1
  have hgen : IsGenerator (C.H W) (C.E W) := by
    cases W
    · exact C.genX
    · exact C.genZ
  have hcond : ∀ (b : ZMod 2) (x : F2Vec C.M),
      (∃ z, (f (C.K W *ᵥ (C.E W *ᵥ C.D W z)) = b ∧ C.H W *ᵥ z = 0) ∧ relDist x z ≤ δ) →
        h x = b := by
    rintro b x ⟨z, ⟨hzb, hz⟩, hd⟩
    obtain ⟨v, rfl⟩ := hgen.2.2 z hz
    have hham : (hamming x (C.E W *ᵥ v) : ℝ) ≤ δ * C.M := by
      unfold relDist at hd
      rcases Nat.eq_zero_or_pos C.M with hM | hM
      · have h0 : hamming x (C.E W *ᵥ v) = 0 := by
          have := hw_le0 (x - C.E W *ᵥ v) hM
          exact this
        rw [h0, hM]; simp
      · have hM' : (0:ℝ) < C.M := by exact_mod_cast hM
        exact (div_le_iff₀ hM').1 hd
    have hp : BelowEtaD (C.η W) (C.dW W) (hw (x - C.E W *ᵥ v)) := by
      unfold BelowEtaD at hδ ⊢
      exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hham) hδ
    have hp0 : BelowEtaD (C.η W) (C.dW W) (hw (0 : F2Vec C.M)) := by
      unfold BelowEtaD at hδ ⊢
      have : (hw (0 : F2Vec C.M) : ℝ) = 0 := by simp [hw]
      rw [this]
      exact lt_of_le_of_lt (by simp) hδ
    have e1 := l65 C W _ hp v
    have e2 := l65 C W _ hp0 v
    rw [sub_add_cancel] at e1
    rw [zero_add] at e2
    rw [hh, e1, ← e2, hzb]
  have hfar := far_lt T _ δ s hT (fun b x => h x = b) hcond
  unfold pcppReject
  have key : ∑ q, ‖α q‖ ^ 2 * (if h q.2.2.1 ≠ q.2.1 then (1:ℝ) else 0) ≤
      ∑ q, (‖α q‖ ^ 2 * (1 - T.accProb q.2.1 q.2.2.1 q.2.2.2) + s * ‖α q‖ ^ 2) := by
    apply Finset.sum_le_sum; intro q _
    have hn : 0 ≤ ‖α q‖ ^ 2 := by positivity
    by_cases hg : h q.2.2.1 = q.2.1
    · rw [if_neg (not_not.2 hg)]
      have := acc_le_one T q.2.1 q.2.2.1 q.2.2.2
      nlinarith
    · rw [if_pos hg]
      have := hfar _ _ hg q.2.2.2
      nlinarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at key
  unfold nsq at hα
  rw [hα] at key
  linarith

end Sol

open Classical Matrix QIPCPQMA in
theorem solution (C : CodeSetup) (W : PauliBasis) {P : Type*} [Fintype P] {la lr : ℕ}
    (f : F2Vec C.B → ZMod 2) (h : F2Vec C.M → ZMod 2)
    (hh : ∀ x, h x = f (C.K W *ᵥ (C.E W *ᵥ C.D W x)))
    (T : PCPPVerifier (ZMod 2) C.M la lr) (δ s : ℝ)
    (hT : IsPCPP T (fun b x => f (C.K W *ᵥ (C.E W *ᵥ C.D W x)) = b ∧ C.H W *ᵥ x = 0) δ s)
    (hδ : BelowEtaD (C.η W) (C.dW W) (δ * C.M))
    (α : (P × F2Vec C.M) × ZMod 2 × F2Vec C.M × F2Vec la → ℂ) (hα : nsq α = 1) :
    -s + ∑ q, ‖α q‖ ^ 2 * (if h q.2.2.1 ≠ q.2.1 then 1 else 0) ≤ pcppReject T α :=
  Sol.l95 C W f h hh T δ s hT hδ α hα
