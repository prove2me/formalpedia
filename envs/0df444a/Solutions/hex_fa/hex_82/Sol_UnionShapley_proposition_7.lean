-- Prove2me | solution 1 for UnionShapley.proposition_7
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-18T03:20:11.398164+00:00
-- url     : https://prove2.me/submissions/733fb980-78c7-4af5-ac33-81c350c79a01

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core
namespace UnionShapley

/-- Kępczyński–Skibski, Proposition 7. -/
theorem _root_.solution (φ : GroupValue) :
    GroupLinearity φ ↔
      ∀ N : Finset ℕ, ∃ p : Finset ℕ → Finset ℕ → ℝ,
        ∀ (v : Game) (S : Finset ℕ), S ⊆ N → S.Nonempty →
          φ N v S = ∑ T ∈ N.powerset.filter Finset.Nonempty, p S T * dividend v T := by
  constructor
  · intro hlin N
    refine ⟨fun S T => φ N (unanimity T) S, fun v S hSN hSne => ?_⟩
    have hpow0 : ∀ (A : Finset ℕ), A.Nonempty → ∑ R ∈ A.powerset, (-1 : ℝ) ^ R.card = 0 := by
      intro A hA
      obtain ⟨a, ha⟩ := hA
      have hAeq : A = insert a (A.erase a) := (Finset.insert_erase ha).symm
      have hnot : a ∉ A.erase a := Finset.notMem_erase a A
      rw [hAeq, Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image]
        · rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun R hR => ?_
          have haR : a ∉ R := fun h => hnot (Finset.mem_powerset.mp hR h)
          rw [Finset.card_insert_of_notMem haR, pow_succ]
          ring
        · intro R₁ hR₁ R₂ hR₂ hEq
          have h1 : a ∉ R₁ := fun h => hnot (Finset.mem_powerset.mp hR₁ h)
          have h2 : a ∉ R₂ := fun h => hnot (Finset.mem_powerset.mp hR₂ h)
          have := congrArg (fun X => X.erase a) hEq
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
      · rw [Finset.disjoint_left]
        intro R hR1 hR2
        rw [Finset.mem_image] at hR2
        obtain ⟨R', _, rfl⟩ := hR2
        exact hnot (Finset.mem_powerset.mp hR1 (Finset.mem_insert_self a R'))
    have hmob : ∀ (Q : Finset ℕ), Q ⊆ N →
        ∑ T ∈ N.powerset.filter Finset.Nonempty, dividend v T * unanimity T Q = v Q := by
      intro Q hQN
      have h1 : ∑ T ∈ N.powerset.filter Finset.Nonempty, dividend v T * unanimity T Q =
          ∑ T ∈ Q.powerset, dividend v T := by
        have hfilt : ∑ T ∈ N.powerset.filter Finset.Nonempty, dividend v T * unanimity T Q =
            ∑ T ∈ Q.powerset.filter Finset.Nonempty, dividend v T := by
          trans (∑ T ∈ N.powerset.filter Finset.Nonempty, if T ⊆ Q then dividend v T else 0)
          · refine Finset.sum_congr rfl fun T hT => ?_
            rw [Finset.mem_filter] at hT
            unfold unanimity; dsimp only
            split_ifs with h1 h2 h2
            · ring
            · exact absurd h1.2 h2
            · exact absurd ⟨hT.2, h2⟩ h1
            · ring
          · rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext T; simp only [Finset.mem_filter, Finset.mem_powerset]
            exact ⟨fun ⟨⟨_, hne⟩, hTQ⟩ => ⟨hTQ, hne⟩, fun ⟨hTQ, hne⟩ => ⟨⟨hTQ.trans hQN, hne⟩, hTQ⟩⟩
        rw [hfilt, ← Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr (Finset.empty_subset Q))]
        have h0 : dividend v ∅ = 0 := by simp [dividend, v.empty_worth]
        rw [h0, zero_add]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext T; simp [Finset.nonempty_iff_ne_empty]; tauto
      rw [h1]
      unfold dividend
      have hswap : ∑ T ∈ Q.powerset, ∑ U ∈ T.powerset, (-1 : ℝ) ^ (T.card - U.card) * v U =
          ∑ U ∈ Q.powerset, (∑ T ∈ Q.powerset.filter (fun T => U ⊆ T), (-1 : ℝ) ^ (T.card - U.card)) * v U := by
        simp_rw [Finset.sum_mul, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [Finset.mem_powerset] at hT
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext U; simp only [Finset.mem_powerset, Finset.mem_filter]
        exact ⟨fun hUT => ⟨hUT.trans hT, hUT⟩, fun h => h.2⟩
      rw [hswap, Finset.sum_eq_single Q]
      · have hfilt : Q.powerset.filter (fun T => Q ⊆ T) = {Q} := by
          ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
          exact ⟨fun ⟨h1, h2⟩ => Finset.Subset.antisymm h1 h2, fun h => h ▸ ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩⟩
        rw [hfilt]; simp
      · intro U hU hUQ
        rw [Finset.mem_powerset] at hU
        have hbij : ∑ T ∈ Q.powerset.filter (fun T => U ⊆ T), (-1 : ℝ) ^ (T.card - U.card) =
            ∑ R ∈ (Q \ U).powerset, (-1 : ℝ) ^ R.card := by
          refine Finset.sum_bij (fun T _ => T \ U) ?_ ?_ ?_ ?_
          · intro T hT
            rw [Finset.mem_filter, Finset.mem_powerset] at hT
            rw [Finset.mem_powerset]
            exact Finset.sdiff_subset_sdiff hT.1 Finset.Subset.rfl
          · intro T₁ hT₁ T₂ hT₂ hEq
            rw [Finset.mem_filter] at hT₁ hT₂
            rw [← Finset.sdiff_union_of_subset hT₁.2, ← Finset.sdiff_union_of_subset hT₂.2, hEq]
          · intro R hR
            rw [Finset.mem_powerset] at hR
            refine ⟨R ∪ U, ?_, ?_⟩
            · rw [Finset.mem_filter, Finset.mem_powerset]
              exact ⟨Finset.union_subset (hR.trans Finset.sdiff_subset) hU, Finset.subset_union_right⟩
            · exact Finset.union_sdiff_cancel_right (Finset.sdiff_disjoint.mono_left hR)
          · intro T hT
            rw [Finset.mem_filter] at hT
            rw [Finset.card_sdiff_of_subset hT.2]
        rw [hbij]
        have hne : (Q \ U).Nonempty := by
          rw [Finset.sdiff_nonempty]; intro hQU; exact hUQ (Finset.Subset.antisymm hU hQU)
        rw [hpow0 (Q \ U) hne, zero_mul]
      · intro hQmem
        exact absurd (Finset.mem_powerset.mpr Finset.Subset.rfl) hQmem
    -- build linear combination game over Finset (Finset ℕ)
    let linGame : Finset (Finset ℕ) → Game := fun F =>
      ⟨fun Q => ∑ T ∈ F, dividend v T * unanimity T Q, Finset.sum_eq_zero fun T _ => by simp [unanimity, Finset.nonempty_iff_ne_empty]⟩
    have hzero : φ N zeroGame S = 0 := by
      have hz := (hlin N zeroGame zeroGame 0 S hSN hSne).2
      have hsm : smulGame 0 zeroGame = zeroGame := by
        simp [smulGame, zeroGame]
      rw [hsm, zero_mul] at hz
      exact hz
    have hphi_lin : ∀ F : Finset (Finset ℕ),
        φ N (linGame F) S = ∑ T ∈ F, φ N (unanimity T) S * dividend v T := by
      intro F
      induction F using Finset.induction_on with
      | empty =>
        have heq : linGame ∅ = zeroGame := by
          simp [linGame, zeroGame]
        rw [heq, hzero, Finset.sum_empty]
      | insert a F ha ih =>
        have heq : linGame (insert a F) = addGame (smulGame (dividend v a) (unanimity a)) (linGame F) := by
          simp only [linGame, addGame, smulGame, Game.mk.injEq]
          funext Q
          rw [Finset.sum_insert ha]
        rw [heq, (hlin N _ _ 1 S hSN hSne).1, (hlin N _ (unanimity a) (dividend v a) S hSN hSne).2,
            ih, Finset.sum_insert ha]
        ring
    have hres_eq : restrictGame N v = restrictGame N (linGame (N.powerset.filter Finset.Nonempty)) := by
      simp only [restrictGame, linGame, Game.mk.injEq]
      funext Q
      exact (hmob (Q ∩ N) Finset.inter_subset_right).symm
    rw [φ.is_local N v S, hres_eq, ← φ.is_local N _ S, hphi_lin]
  · intro hrep N v w c S hSN hSne
    obtain ⟨p, hp⟩ := hrep N
    have hdiv_add : ∀ T, dividend (addGame v w) T = dividend v T + dividend w T := by
      intro T
      unfold dividend addGame; dsimp only
      simp_rw [mul_add, Finset.sum_add_distrib]
    have hdiv_smul : ∀ T, dividend (smulGame c v) T = c * dividend v T := by
      intro T
      unfold dividend smulGame; dsimp only
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U _ => by ring
    constructor
    · rw [hp (addGame v w) S hSN hSne, hp v S hSN hSne, hp w S hSN hSne]
      simp_rw [hdiv_add, mul_add, Finset.sum_add_distrib]
    · rw [hp (smulGame c v) S hSN hSne, hp v S hSN hSne, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T _ => by rw [hdiv_smul]; ring

end UnionShapley

