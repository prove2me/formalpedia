-- Prove2me | solution 1 for IntroDelayAMDP.lemma_A_15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:00:26.011129+00:00
-- url     : https://prove2.me/submissions/5f40bc93-d819-4702-b6dd-4e56f304413a

import Mathlib
import Definitions.hex_87.hex_17.Def_IntroDelayAMDP_LayeredSpace
import Definitions.hex_09.hex_c0.Def_IntroDelayAMDP_IsTransition
import Definitions.hex_88.hex_df.Def_IntroDelayAMDP_IsPolicy
import Definitions.hex_4a.hex_7e.Def_IntroDelayAMDP_tabParams
import Definitions.hex_83.hex_15.Def_IntroDelayAMDP_Tape
import Definitions.hex_fa.hex_6a.Def_IntroDelayAMDP_coverEvent
import Definitions.hex_ae.hex_03.Def_IntroDelayAMDP_eventA14
import Definitions.hex_4f.hex_fb.Def_IntroDelayAMDP_bonusTerm
import Definitions.hex_ed.hex_6d.Def_IntroDelayAMDP_alg1Bonus
import Definitions.hex_43.hex_d2.Def_IntroDelayAMDP_occS
import Definitions.hex_0d.hex_81.Def_IntroDelayAMDP_bonusQ
import Definitions.hex_76.hex_f4.Def_IntroDelayAMDP_bonus
import Definitions.hex_33.hex_b5.Def_IntroDelayAMDP_qLow
import Definitions.hex_5e.hex_23.Def_IntroDelayAMDP_confSet
import Theorems.hex_7a.hex_01.Thm_IntroDelayAMDP_lemma_A_12
import Theorems.hex_73.hex_1f.Thm_IntroDelayAMDP_lemma_A_13
set_option linter.unusedSectionVars false

namespace A15Aux
open IntroDelayAMDP

section
variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] {H : ℕ}

theorem row_le_one (L : LayeredSpace St H) (Q : St → A → St → ℝ) (hQ : IsTransition L Q) (s : St)
    (a : A) : ∑ s', Q s a s' ≤ 1 := by
  by_cases h : L.layer s + 1 < H
  · rw [hQ.2.2 s a h]
  · have : ∀ s', Q s a s' = 0 := by
      intro s'; by_contra h0
      have := hQ.2.1 s a s' h0; have := L.layer_lt s'; omega
    simp [this]

theorem entry_le_one (L : LayeredSpace St H) (Q : St → A → St → ℝ) (hQ : IsTransition L Q) (s : St)
    (a : A) (s' : St) : Q s a s' ≤ 1 :=
  le_trans (Finset.single_le_sum (f := fun j => Q s a j) (fun j _ => hQ.1 s a j)
    (Finset.mem_univ s')) (row_le_one L Q hQ s a)

theorem occIter_nonneg' (Q : St → A → St → ℝ) (hQ : ∀ s a s', 0 ≤ Q s a s') (π : St → A → ℝ)
    (hπ : ∀ s a, 0 ≤ π s a) (s0 : St) : ∀ n s, 0 ≤ occIter Q π s0 n s := by
  intro n; induction n with
  | zero => intro s; simp only [occIter]; split_ifs <;> norm_num
  | succ n ih =>
    intro s'; simp only [occIter]
    exact Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun a _ =>
      mul_nonneg (mul_nonneg (ih s) (hπ s a)) (hQ s a s')

theorem bdd_row (L : LayeredSpace St H) (cs : Set (St → A → St → ℝ))
    (hcs : ∀ Q ∈ cs, IsTransition L Q) (s : St) (a : A) (f : St → ℝ) :
    BddAbove (Set.range fun Q : cs => ∑ s', (Q : St → A → St → ℝ) s a s' * f s') := by
  refine ⟨∑ s', |f s'|, ?_⟩
  rintro _ ⟨⟨Q, hQ⟩, rfl⟩
  apply Finset.sum_le_sum; intro s' _
  have h0 := (hcs Q hQ).1 s a s'; have h1 := entry_le_one L Q (hcs Q hQ) s a s'
  calc Q s a s' * f s' ≤ Q s a s' * |f s'| := mul_le_mul_of_nonneg_left (le_abs_self _) h0
    _ ≤ 1 * |f s'| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = |f s'| := one_mul _

/-- one-step unfolding of `bonusQ` -/
theorem bonusQ_eq (L : LayeredSpace St H) (cs : Set (St → A → St → ℝ)) (π : St → A → ℝ)
    (b : St → ℝ) (s : St) (a : A) :
    bonusQ L cs π b s a = b s + ⨆ Q : cs, ∑ s', (Q : St → A → St → ℝ) s a s' *
      ∑ a', π s' a' * bonusIter cs π b (H - L.layer s - 1) s' a' := by
  unfold bonusQ
  obtain ⟨m, hm⟩ : ∃ m, H - L.layer s = m + 1 := ⟨H - L.layer s - 1, by have := L.layer_lt s; omega⟩
  rw [hm, show m + 1 - 1 = m by omega]; rfl

theorem sum_next (L : LayeredSpace St H) (Q : St → A → St → ℝ) (hQ : IsTransition L Q)
    (s : St) (a : A) (F : ℕ → St → ℝ) :
    ∑ s', Q s a s' * F (H - L.layer s') s' = ∑ s', Q s a s' * F (H - L.layer s - 1) s' := by
  apply Finset.sum_congr rfl; intro s' _
  by_cases h : Q s a s' = 0
  · simp [h]
  · have := hQ.2.1 s a s' h; rw [show H - L.layer s' = H - L.layer s - 1 by omega]

/-- the optimistic bonus Q-function dominates the Bellman backup under any element of `cs` -/
theorem bonusQ_ge (L : LayeredSpace St H) (cs : Set (St → A → St → ℝ))
    (hcs : ∀ Q ∈ cs, IsTransition L Q) (π : St → A → ℝ) (b : St → ℝ) (P : St → A → St → ℝ)
    (hPcs : P ∈ cs) (s : St) (a : A) :
    b s + ∑ s', P s a s' * ∑ a', π s' a' * bonusQ L cs π b s' a' ≤ bonusQ L cs π b s a := by
  rw [bonusQ_eq]
  have e := sum_next L P (hcs P hPcs) s a (fun n s' => ∑ a', π s' a' * bonusIter cs π b n s' a')
  simp only [bonusQ]
  rw [e]
  have := le_ciSup (bdd_row L cs hcs s a
    (fun s' => ∑ a', π s' a' * bonusIter cs π b (H - L.layer s - 1) s' a')) ⟨P, hPcs⟩
  simp only at this
  linarith

/-- splice rows of members of `confSet` -/
theorem splice_mem (L : LayeredSpace St H) (β : ℝ) (obs : St → A → List St)
    (ch : St → A → (confSet L β obs)) :
    (fun s a s' => (ch s a : St → A → St → ℝ) s a s') ∈ confSet L β obs := by
  refine ⟨⟨fun s a s' => (ch s a).2.1.1 s a s', fun s a s' h => (ch s a).2.1.2.1 s a s' h,
    fun s a h => (ch s a).2.1.2.2 s a h⟩, fun s a h => (ch s a).2.2 s a h⟩

/-- ε-optimal element of the confidence set for the bonus value -/
theorem eps_opt (L : LayeredSpace St H) (β : ℝ) (obs : St → A → List St) (π : St → A → ℝ)
    (hπ : IsPolicy π) (b : St → ℝ) (P : St → A → St → ℝ) (hPcs : P ∈ confSet L β obs)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ P' ∈ confSet L β obs, ∑ a, π L.s0 a * bonusQ L (confSet L β obs) π b L.s0 a ≤
      ∑ s, occS L P' π s * b s + H * ε := by
  classical
  set cs := confSet L β obs with hcs_def
  have hcs : ∀ Q ∈ cs, IsTransition L Q := fun Q hQ => hQ.1
  have hπ0 : ∀ s a, 0 ≤ π s a := fun s a => (hπ s).1 a
  have hne : Nonempty cs := ⟨⟨P, hPcs⟩⟩
  have hch : ∀ s a, ∃ Q : cs, (⨆ Q : cs, ∑ s', (Q : St → A → St → ℝ) s a s' *
      ∑ a', π s' a' * bonusIter cs π b (H - L.layer s - 1) s' a') - ε <
      ∑ s', (Q : St → A → St → ℝ) s a s' *
      ∑ a', π s' a' * bonusIter cs π b (H - L.layer s - 1) s' a' := by
    intro s a
    exact exists_lt_of_lt_ciSup (by linarith)
  choose ch hch using hch
  set P' : St → A → St → ℝ := fun s a s' => (ch s a : St → A → St → ℝ) s a s' with hP'_def
  have hP'cs : P' ∈ cs := splice_mem L β obs ch
  have hP'T := hcs P' hP'cs
  -- Q-iteration under P'
  let qI : ℕ → St → A → ℝ := fun n => Nat.rec (fun _ _ => 0)
    (fun _ f s a => b s + ∑ s', P' s a s' * ∑ a', π s' a' * f s' a') n
  have qI0 : ∀ s a, qI 0 s a = 0 := fun _ _ => rfl
  have qIs : ∀ n s a, qI (n + 1) s a = b s + ∑ s', P' s a s' * ∑ a', π s' a' * qI n s' a' :=
    fun _ _ _ => rfl
  have claim : ∀ m s a, L.layer s + m = H → bonusIter cs π b m s a ≤ qI m s a + m * ε := by
    intro m; induction m with
    | zero => intro s a _; simp [bonusIter, qI0]
    | succ m ih =>
      intro s a hsm
      have hidx : H - L.layer s - 1 = m := by omega
      have h1 := hch s a
      rw [hidx] at h1
      simp only [bonusIter]
      rw [qIs]
      have h2 : ∑ s', P' s a s' * ∑ a', π s' a' * bonusIter cs π b m s' a' ≤
          ∑ s', P' s a s' * ∑ a', π s' a' * qI m s' a' + m * ε := by
        calc ∑ s', P' s a s' * ∑ a', π s' a' * bonusIter cs π b m s' a'
            ≤ ∑ s', P' s a s' * (∑ a', π s' a' * qI m s' a' + m * ε) := by
              apply Finset.sum_le_sum; intro s' _
              by_cases h0 : P' s a s' = 0
              · simp [h0]
              · have hl := hP'T.2.1 s a s' h0
                apply mul_le_mul_of_nonneg_left _ (hP'T.1 s a s')
                calc ∑ a', π s' a' * bonusIter cs π b m s' a'
                    ≤ ∑ a', π s' a' * (qI m s' a' + m * ε) := by
                      apply Finset.sum_le_sum; intro a' _
                      exact mul_le_mul_of_nonneg_left (ih s' a' (by omega)) (hπ0 s' a')
                  _ = ∑ a', π s' a' * qI m s' a' + m * ε := by
                      rw [Finset.sum_congr rfl (fun a' _ => mul_add (π s' a') _ _),
                        Finset.sum_add_distrib, ← Finset.sum_mul, (hπ s').2, one_mul]
          _ = ∑ s', P' s a s' * ∑ a', π s' a' * qI m s' a' + (∑ s', P' s a s') * (m * ε) := by
              rw [Finset.sum_mul, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro s' _; ring
          _ ≤ ∑ s', P' s a s' * ∑ a', π s' a' * qI m s' a' + 1 * (m * ε) := by
              gcongr; exact row_le_one L P' hP'T s a
          _ = _ := by ring
      have h3 : (⨆ Q : cs, ∑ s', (Q : St → A → St → ℝ) s a s' *
          ∑ a', π s' a' * bonusIter cs π b m s' a') <
          ∑ s', P' s a s' * ∑ a', π s' a' * bonusIter cs π b m s' a' + ε := by
        simp only [hP'_def]; linarith
      push_cast
      linarith
  -- equality case of Lemma A.12 under P'
  have hB : ∀ s a, qI (H - L.layer s) s a =
      b s + ∑ s', P' s a s' * ∑ a', π s' a' * qI (H - L.layer s') s' a' := by
    intro s a
    obtain ⟨m, hm⟩ : ∃ m, H - L.layer s = m + 1 := ⟨H - L.layer s - 1, by have := L.layer_lt s; omega⟩
    rw [hm, qIs]
    have := sum_next L P' hP'T s a (fun n s' => ∑ a', π s' a' * qI n s' a')
    rw [this, show H - L.layer s - 1 = m by omega]
  have hA12 := (IntroDelayAMDP.lemma_A_12 L P' hP'T π π hπ hπ b
    (fun s a => qI (H - L.layer s) s a)).2 hB
  rw [L.layer_s0, Nat.sub_zero] at hA12
  refine ⟨P', hP'cs, ?_⟩
  rw [← hA12]
  have hle : ∀ a, bonusQ L cs π b L.s0 a ≤ qI H L.s0 a + H * ε := by
    intro a; unfold bonusQ; rw [L.layer_s0, Nat.sub_zero]
    exact claim H L.s0 a (by rw [L.layer_s0]; omega)
  calc ∑ a, π L.s0 a * bonusQ L cs π b L.s0 a ≤ ∑ a, π L.s0 a * (qI H L.s0 a + H * ε) :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hle a) (hπ0 _ a)
    _ = ∑ a, π L.s0 a * qI H L.s0 a + H * ε := by
        rw [Finset.sum_congr rfl (fun a _ => mul_add (π L.s0 a) _ _),
          Finset.sum_add_distrib, ← Finset.sum_mul, (hπ L.s0).2, one_mul]

end
end A15Aux

namespace A15Aux
open IntroDelayAMDP

section
variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] {H : ℕ}

theorem qLow_nonneg (L : LayeredSpace St H) (cs : Set (St → A → St → ℝ))
    (hcs : ∀ Q ∈ cs, IsTransition L Q) (hne : cs.Nonempty) (π : St → A → ℝ)
    (hπ0 : ∀ s a, 0 ≤ π s a) (s : St) (a : A) : 0 ≤ qLow L cs π s a := by
  haveI : Nonempty cs := hne.to_subtype
  unfold qLow; apply le_ciInf; rintro ⟨Q, hQ⟩
  exact mul_nonneg (occIter_nonneg' Q (hcs Q hQ).1 π hπ0 _ _ s) (hπ0 s a)

theorem value_bound (L : LayeredSpace St H) (cs : Set (St → A → St → ℝ))
    (hcs : ∀ Q ∈ cs, IsTransition L Q) (hne : cs.Nonempty) (π : St → A → ℝ) (hπ : IsPolicy π)
    (c1 η θ : ℝ) (hθ : 0 < θ) (hc0 : 0 ≤ c1 * η * (H : ℝ) ^ 3)
    (hc1 : c1 * η * (H : ℝ) ^ 3 ≤ H * θ) (P' : St → A → St → ℝ) (hP' : P' ∈ cs) :
    ∑ s, occS L P' π s * bonus c1 η θ H π (qLow L cs π) s ≤
      Real.exp 2 * (Fintype.card St : ℝ) * (Fintype.card A : ℝ) * (c1 * η * (H : ℝ) ^ 3 + H * θ) +
        H * ∑ s, ∑ a, max 0 (occ L P' π s a - Real.exp 2 * qLow L cs π s a) := by
  classical
  have hπ0 : ∀ s a, 0 ≤ π s a := fun s a => (hπ s).1 a
  set q := qLow L cs π with hq_def
  have hq0 : ∀ s a, 0 ≤ q s a := qLow_nonneg L cs hcs hne π hπ0
  have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  set w : St → A → ℝ := fun s a => if θ ≤ q s a then c1 * η * (H : ℝ) ^ 3 / q s a else H with hw_def
  have hw : ∀ s a, 0 ≤ w s a ∧ w s a ≤ H ∧ q s a * w s a ≤ c1 * η * (H : ℝ) ^ 3 + H * θ := by
    intro s a; simp only [hw_def]; split_ifs with h
    · have hqp : 0 < q s a := lt_of_lt_of_le hθ h
      refine ⟨div_nonneg hc0 hqp.le, ?_, ?_⟩
      · rw [div_le_iff₀ hqp]
        calc c1 * η * (H : ℝ) ^ 3 ≤ H * θ := hc1
          _ ≤ H * q s a := mul_le_mul_of_nonneg_left h hH0
      · rw [mul_div_cancel₀ _ hqp.ne']; nlinarith [mul_nonneg hH0 hθ.le]
    · push Not at h
      refine ⟨hH0, le_refl _, ?_⟩
      nlinarith [hq0 s a]
  have e1 : ∀ s, occS L P' π s * bonus c1 η θ H π q s = ∑ a, occ L P' π s a * w s a := by
    intro s; unfold bonus occ; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _; simp only [hw_def]; ring
  simp_rw [e1]
  have key : ∀ s a, occ L P' π s a * w s a ≤
      Real.exp 2 * (c1 * η * (H : ℝ) ^ 3 + H * θ) +
        H * max 0 (occ L P' π s a - Real.exp 2 * q s a) := by
    intro s a
    obtain ⟨hw0, hwH, hqw⟩ := hw s a
    set M := max 0 (occ L P' π s a - Real.exp 2 * q s a)
    have hM0 : 0 ≤ M := le_max_left _ _
    have hoc : occ L P' π s a ≤ Real.exp 2 * q s a + M := by
      have := le_max_right 0 (occ L P' π s a - Real.exp 2 * q s a); linarith
    calc occ L P' π s a * w s a ≤ (Real.exp 2 * q s a + M) * w s a :=
          mul_le_mul_of_nonneg_right hoc hw0
      _ = Real.exp 2 * (q s a * w s a) + M * w s a := by ring
      _ ≤ Real.exp 2 * (c1 * η * (H : ℝ) ^ 3 + H * θ) + M * H := by
          gcongr
      _ = _ := by ring
  calc ∑ s, ∑ a, occ L P' π s a * w s a
      ≤ ∑ s, ∑ a, (Real.exp 2 * (c1 * η * (H : ℝ) ^ 3 + H * θ) +
          H * max 0 (occ L P' π s a - Real.exp 2 * q s a)) :=
        Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun a _ => key s a
    _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Finset.mul_sum]
        ring

theorem episode_bound (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P)
    (obs : St → A → List St) (N : St → A → ℕ) (π : St → A → ℝ) (hπ : IsPolicy π) (β : ℝ)
    (hPc : ∀ s a, pairConstr L β (obs s a) (L.layer s) (P s a))
    (πstar : St → A → ℝ) (hπstar : IsPolicy πstar)
    (c1 η θ : ℝ) (hθ : 0 < θ) (hc0 : 0 ≤ c1 * η * (H : ℝ) ^ 3)
    (hc1 : c1 * η * (H : ℝ) ^ 3 ≤ H * θ) (c13 : ℝ)
    (h13 : ∀ P' ∈ confSet L β obs,
        ∑ s, ∑ a, max 0 (occ L P' π s a - Real.exp 2 * qLow L (confSet L β obs) π s a) ≤
          c13 * (Fintype.card St : ℝ) * (H : ℝ) ^ 3 * β *
            ∑ s, ∑ a, occ L P π s a / max 1 (N s a : ℝ)) :
    ∑ s, occS L P πstar s * bonus c1 η θ H π (qLow L (confSet L β obs) π) s +
      ∑ s, ∑ a, occS L P πstar s * (π s a - πstar s a) *
        bonusQ L (confSet L β obs) π (bonus c1 η θ H π (qLow L (confSet L β obs) π)) s a ≤
      Real.exp 2 * (Fintype.card St : ℝ) * (Fintype.card A : ℝ) * (c1 * η * (H : ℝ) ^ 3 + H * θ) +
        H * (c13 * (Fintype.card St : ℝ) * (H : ℝ) ^ 3 * β *
            ∑ s, ∑ a, occ L P π s a / max 1 (N s a : ℝ)) := by
  set cs := confSet L β obs with hcs_def
  set b := bonus c1 η θ H π (qLow L cs π) with hb_def
  set B := bonusQ L cs π b with hB_def
  have hcs : ∀ Q ∈ cs, IsTransition L Q := fun Q hQ => hQ.1
  have hPcs : P ∈ cs := ⟨hP, fun s a _ => hPc s a⟩
  have hne : cs.Nonempty := ⟨P, hPcs⟩
  have h12 := (IntroDelayAMDP.lemma_A_12 L P hP π πstar hπ hπstar b B).1
    (fun s a => bonusQ_ge L cs hcs π b P hPcs s a)
  have e2 : ∑ s, ∑ a, occS L P πstar s * (π s a - πstar s a) * B s a =
      ∑ s, occS L P πstar s * ∑ a, (π s a - πstar s a) * B s a := by
    apply Finset.sum_congr rfl; intro s _; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _; ring
  rw [e2]
  set Y := Real.exp 2 * (Fintype.card St : ℝ) * (Fintype.card A : ℝ) *
      (c1 * η * (H : ℝ) ^ 3 + H * θ) + H * (c13 * (Fintype.card St : ℝ) * (H : ℝ) ^ 3 * β *
            ∑ s, ∑ a, occ L P π s a / max 1 (N s a : ℝ))
  have hmain : ∀ ε > 0, ∑ a, π L.s0 a * B L.s0 a ≤ Y + H * ε := by
    intro ε hε
    obtain ⟨P', hP'cs, hP'⟩ := eps_opt L β obs π hπ b P hPcs ε hε
    have hv := value_bound L cs hcs hne π hπ c1 η θ hθ hc0 hc1 P' hP'cs
    have h3 := h13 P' hP'cs
    have hH0 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
    have : (H : ℝ) * ∑ s, ∑ a, max 0 (occ L P' π s a - Real.exp 2 * qLow L cs π s a) ≤
        H * (c13 * (Fintype.card St : ℝ) * (H : ℝ) ^ 3 * β *
            ∑ s, ∑ a, occ L P π s a / max 1 (N s a : ℝ)) := mul_le_mul_of_nonneg_left h3 hH0
    have := le_trans hP' (by linarith : ∑ s, occS L P' π s * b s + H * ε ≤ Y + H * ε)
    exact this
  have hfin : ∑ a, π L.s0 a * B L.s0 a ≤ Y := by
    rcases Nat.eq_zero_or_pos H with h0 | hpos
    · have := hmain 1 one_pos; simp [h0] at this ⊢; linarith
    · apply le_of_forall_pos_le_add; intro ε hε
      have hHp : (0 : ℝ) < H := by exact_mod_cast hpos
      have := hmain (ε / H) (div_pos hε hHp)
      rwa [mul_div_cancel₀ _ hHp.ne'] at this
  linarith

end
end A15Aux
open IntroDelayAMDP

namespace A15Aux
open IntroDelayAMDP

theorem final_arith (S A H K C ν η ι β c13 Z X Lk : ℝ) (hS : 1 ≤ S) (hA : 1 ≤ A) (hH : 0 ≤ H)
    (hSH : H ≤ S) (hK : 0 ≤ K) (hC : 1 ≤ C) (hν : 0 ≤ ν) (hη : 0 ≤ η) (hι : 1 ≤ ι) (hβ : 0 ≤ β)
    (hc13 : 0 ≤ c13) (hZ : Z ≤ 2 * S * A * (2 + Lk) + 2 * H * ι) (hlogK : 2 + Lk ≤ ι)
    (hX : X ≤ K * (Real.exp 2 * S * A * (C * ν * η * H ^ 3 + H * (C ^ 2 * η * H ^ 2 * (ν + H) * ι)))
      + c13 * S * H ^ 4 * β * Z) :
    X ≤ (Real.exp 2 * (C + C ^ 2) + 4 * c13) *
      (η * H ^ 3 * (ν + H) * ι * S * A * K + H ^ 4 * S ^ 2 * A * β * ι) := by
  set T1 := η * H ^ 3 * (ν + H) * ι * S * A * K
  set T2 := H ^ 4 * S ^ 2 * A * β * ι
  have hT1 : 0 ≤ T1 := by positivity
  have hT2 : 0 ≤ T2 := by positivity
  have t1 : ν ≤ (ν + H) * ι := by nlinarith
  have hE : 0 ≤ Real.exp 2 := (Real.exp_pos 2).le
  have a1 : K * (Real.exp 2 * S * A * (C * ν * η * H ^ 3)) ≤ Real.exp 2 * C * T1 := by
    have h0 : 0 ≤ K * Real.exp 2 * S * A * C * η * H ^ 3 := by positivity
    have := mul_le_mul_of_nonneg_left t1 h0
    calc K * (Real.exp 2 * S * A * (C * ν * η * H ^ 3)) = K * Real.exp 2 * S * A * C * η * H ^ 3 * ν := by ring
      _ ≤ K * Real.exp 2 * S * A * C * η * H ^ 3 * ((ν + H) * ι) := this
      _ = Real.exp 2 * C * T1 := by ring
  have a2 : K * (Real.exp 2 * S * A * (H * (C ^ 2 * η * H ^ 2 * (ν + H) * ι))) =
      Real.exp 2 * C ^ 2 * T1 := by ring
  have hSA : H ≤ S * A := le_trans hSH (by nlinarith)
  have hZ' : Z ≤ 4 * S * A * ι := by nlinarith
  have a3 : c13 * S * H ^ 4 * β * Z ≤ 4 * c13 * T2 := by
    have h0 : 0 ≤ c13 * S * H ^ 4 * β := by positivity
    calc c13 * S * H ^ 4 * β * Z ≤ c13 * S * H ^ 4 * β * (4 * S * A * ι) :=
          mul_le_mul_of_nonneg_left hZ' h0
      _ = 4 * c13 * T2 := by ring
  have hsplit : K * (Real.exp 2 * S * A * (C * ν * η * H ^ 3 + H * (C ^ 2 * η * H ^ 2 * (ν + H) * ι)))
      = K * (Real.exp 2 * S * A * (C * ν * η * H ^ 3)) +
        K * (Real.exp 2 * S * A * (H * (C ^ 2 * η * H ^ 2 * (ν + H) * ι))) := by ring
  rw [hsplit] at hX
  have hC2 : 0 ≤ Real.exp 2 * (C + C ^ 2) := by positivity
  nlinarith [mul_nonneg hC2 hT2, mul_nonneg hc13 hT1]

section
variable {St A : Type} [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] {H K : ℕ}

theorem visits_obs (L : LayeredSpace St H) (P : St → A → St → ℝ) (ℓ : ℕ → St → A → ℝ)
    (p : AlgParams) (ω : Tape St A K H) :
    ∀ κ s a, L.layer s + 1 < H →
      (runState L P ℓ p ω κ).visits s a = ((runState L P ℓ p ω κ).obs s a).length := by
  intro κ; induction κ with
  | zero => intro s a _; simp [runState, initState]
  | succ κ ih =>
    intro s a hl
    have := ih s a hl
    simp only [runState, algStep]
    split_ifs <;> simp_all

theorem expPolicy_isPolicy (η : ℝ) (G : St → A → ℝ) : IsPolicy (expPolicy η G) := by
  intro s
  have hpos : 0 < ∑ a', Real.exp (-η * G s a') :=
    Finset.sum_pos (fun a _ => Real.exp_pos _) Finset.univ_nonempty
  refine ⟨fun a => div_nonneg (Real.exp_pos _).le hpos.le, ?_⟩
  unfold expPolicy; rw [← Finset.sum_div, div_self hpos.ne']

theorem card_ge_H (L : LayeredSpace St H) (P : St → A → St → ℝ) (hP : IsTransition L P) :
    H ≤ Fintype.card St := by
  have hex : ∀ h, h < H → ∃ s, L.layer s = h := by
    intro h; induction h with
    | zero => intro _; exact ⟨L.s0, L.layer_s0⟩
    | succ h ih =>
      intro hh
      obtain ⟨s, hs⟩ := ih (by omega)
      have hsum := hP.2.2 s (Classical.arbitrary A) (by omega)
      obtain ⟨s', _, hs'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum]; norm_num :
        ∑ s', P s (Classical.arbitrary A) s' ≠ 0)
      exact ⟨s', by rw [hP.2.1 _ _ _ hs', hs]⟩
  choose f hf using hex
  let g : Fin H → St := fun h => f h.1 h.2
  have hg : Function.Injective g := by
    intro x y hxy
    have := congrArg L.layer hxy
    simp only [g, hf] at this
    exact Fin.ext this
  simpa using Fintype.card_le_of_injective g hg

end
end A15Aux

open A15Aux in
theorem solution :
    ∃ C₀ : ℝ, ∀ C ≥ C₀, ∃ c > (0 : ℝ),
      ∀ (St A : Type) [Fintype St] [DecidableEq St] [Fintype A] [Nonempty A] (H K : ℕ)
      (L : LayeredSpace St H) (P : St → A → St → ℝ), IsTransition L P →
      ∀ ℓ : ℕ → St → A → ℝ, (∀ k < K, ∀ s a, 0 ≤ ℓ k s a ∧ ℓ k s a ≤ 1) →
      ∀ δ : ℝ, 0 < δ → δ < 1 → 1 ≤ K →
      ∀ πstar : St → A → ℝ, IsPolicy πstar →
      let p := tabParams C 0 (Fintype.card St) (Fintype.card A) H K δ
      ∀ ω ∈ coverEvent K L P ℓ p (K - 1) ∩ eventA14 K L P ℓ p,
        ∑ k ∈ Finset.range K, ∑ s, occS L P πstar s * alg1Bonus L P ℓ p ω k s +
            bonusTerm L P ℓ p ω πstar ≤
          c * (p.eta * (H : ℝ) ^ 3 * (p.nu + H) * p.iota * (Fintype.card St : ℝ) *
              (Fintype.card A : ℝ) * K +
            (H : ℝ) ^ 4 * (Fintype.card St : ℝ) ^ 2 * (Fintype.card A : ℝ) * p.beta * p.iota) := by
  obtain ⟨c13, hc13, h13⟩ := IntroDelayAMDP.lemma_A_13
  refine ⟨3, fun C hC => ⟨Real.exp 2 * (C + C ^ 2) + 4 * c13, by positivity, ?_⟩⟩
  intro St A _ _ _ _ H K L P hP ℓ hℓ δ hδ hδ1 hK πstar hπstar p ω hω
  obtain ⟨hcov, h14⟩ := hω
  have hH : 1 ≤ H := by have := L.layer_lt L.s0; omega
  have hSH := card_ge_H L P hP
  set S : ℝ := (Fintype.card St : ℝ) with hS_def
  set Ar : ℝ := (Fintype.card A : ℝ) with hA_def
  have hS1 : (1 : ℝ) ≤ S := by
    have : 1 ≤ Fintype.card St := le_trans hH hSH
    rw [hS_def]; exact_mod_cast this
  have hA1 : (1 : ℝ) ≤ Ar := by
    rw [hA_def]; exact_mod_cast Fintype.card_pos
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hSHr : (H : ℝ) ≤ S := by rw [hS_def]; exact_mod_cast hSH
  -- parameters
  have hι_def : p.iota = 2 * Real.log (C * S * Ar * H * K / δ) := rfl
  have hν_def : p.nu = 10 * p.iota ^ 2 := rfl
  have hc1_def : p.c1 = C * p.nu := rfl
  have hθ_def : p.theta = C ^ 2 * p.eta * (H : ℝ) ^ 2 * (p.nu + H) * p.iota := rfl
  have hη_def : p.eta = min (1 / (C ^ 3 * (H : ℝ) ^ 2 * (p.nu + H) * (p.iota + ((0 : ℕ) : ℝ))))
      (Real.sqrt ((H * Real.log Ar + p.iota ^ 3) / ((H : ℝ) ^ 3 * (p.nu + H) * p.iota * S * Ar * K))) :=
    rfl
  have hβ_def : p.beta = Real.log (16 * S ^ 2 * Ar * K / δ) := rfl
  clear_value p
  have hC1 : (1 : ℝ) ≤ C := by linarith
  have hlogC : 1 ≤ Real.log C := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hX1 : C * K ≤ C * S * Ar * H * K / δ := by
    rw [le_div_iff₀ hδ]
    have h1 : C * K * δ ≤ C * K * 1 := mul_le_mul_of_nonneg_left hδ1.le (by positivity)
    have h2 : C * K * 1 ≤ C * S * Ar * H * K := by
      have : 1 ≤ S * Ar * H := by
        have := mul_le_mul hS1 hA1 zero_le_one (by linarith)
        nlinarith
      nlinarith [mul_pos (by linarith : (0:ℝ) < C) (by linarith : (0:ℝ) < K)]
    linarith
  have hlogCK : Real.log C + Real.log K ≤ Real.log (C * S * Ar * H * K / δ) := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_le_log (by positivity) hX1
  have hlogK0 : 0 ≤ Real.log K := Real.log_nonneg hKr
  have hι2 : 2 ≤ p.iota := by rw [hι_def]; linarith
  have hιK : 2 + Real.log K ≤ p.iota := by rw [hι_def]; linarith
  have hν0 : 0 ≤ p.nu := by rw [hν_def]; positivity
  have hη0 : 0 < p.eta := by
    rw [hη_def]
    apply lt_min
    · have : 0 < C ^ 3 * (H : ℝ) ^ 2 * (p.nu + H) * (p.iota + ((0 : ℕ) : ℝ)) := by
        have : 0 < p.iota + ((0 : ℕ) : ℝ) := by simp; linarith
        positivity
      positivity
    · apply Real.sqrt_pos.2
      have : 0 ≤ Real.log Ar := Real.log_nonneg hA1
      have : 0 < (H : ℝ) * Real.log Ar + p.iota ^ 3 := by positivity
      have : 0 < (H : ℝ) ^ 3 * (p.nu + H) * p.iota * S * Ar * K := by positivity
      positivity
  have hβ1 : 1 ≤ p.beta := by
    rw [hβ_def, Real.le_log_iff_exp_le (by positivity)]
    have h16 : 16 ≤ 16 * S ^ 2 * Ar * K / δ := by
      rw [le_div_iff₀ hδ]
      have : 1 ≤ S ^ 2 * Ar * K := by
        have := mul_le_mul (one_le_pow₀ hS1 (n := 2)) hA1 zero_le_one (by positivity)
        nlinarith
      nlinarith
    have := Real.exp_one_lt_d9; linarith
  have hθ0 : 0 < p.theta := by rw [hθ_def]; positivity
  have hc0 : 0 ≤ p.c1 * p.eta * (H : ℝ) ^ 3 := by rw [hc1_def]; positivity
  have hc1le : p.c1 * p.eta * (H : ℝ) ^ 3 ≤ H * p.theta := by
    rw [hc1_def, hθ_def]
    have hνH : p.nu ≤ (p.nu + H) * p.iota := by
      have a1 := mul_nonneg hν0 (by linarith : (0:ℝ) ≤ p.iota - 1)
      have a2 := mul_nonneg (Nat.cast_nonneg H) (by linarith : (0:ℝ) ≤ p.iota)
      have : (p.nu + H) * p.iota - p.nu = p.nu * (p.iota - 1) + (H : ℝ) * p.iota := by ring
      linarith
    have h1 : C * p.nu ≤ C ^ 2 * ((p.nu + H) * p.iota) := by
      have e1 : C * p.nu ≤ C * ((p.nu + H) * p.iota) := mul_le_mul_of_nonneg_left hνH (by linarith)
      have e2 : C * ((p.nu + H) * p.iota) ≤ C ^ 2 * ((p.nu + H) * p.iota) := by
        have : 0 ≤ (p.nu + H) * p.iota := by positivity
        have : C ≤ C ^ 2 := by
          have hC1 : (1:ℝ) ≤ C := by linarith
          have := mul_le_mul_of_nonneg_left hC1 (by linarith : (0:ℝ) ≤ C)
          nlinarith
        exact mul_le_mul_of_nonneg_right this (by positivity)
      linarith
    have h0 : 0 ≤ p.eta * (H : ℝ) ^ 3 := mul_nonneg hη0.le (pow_nonneg (Nat.cast_nonneg H) 3)
    have h2 := mul_le_mul_of_nonneg_left h1 h0
    have e1 : C * p.nu * p.eta * (H : ℝ) ^ 3 = p.eta * (H : ℝ) ^ 3 * (C * p.nu) := by ring
    have e2 : p.eta * (H : ℝ) ^ 3 * (C ^ 2 * ((p.nu + H) * p.iota)) =
        H * (C ^ 2 * p.eta * (H : ℝ) ^ 2 * (p.nu + H) * p.iota) := by ring
    rw [e1, ← e2]; exact h2
  -- per-episode bound
  have hep : ∀ k ∈ Finset.range K,
      ∑ s, occS L P πstar s * alg1Bonus L P ℓ p ω k s +
        ∑ s, ∑ a, occS L P πstar s * (alg1Policy L P ℓ p ω k s a - πstar s a) *
          alg1BonusQ L P ℓ p ω k s a ≤
      Real.exp 2 * S * Ar * (p.c1 * p.eta * (H : ℝ) ^ 3 + H * p.theta) +
        H * (c13 * S * (H : ℝ) ^ 3 * p.beta *
          ∑ s, ∑ a, occ L P (alg1Policy L P ℓ p ω k) s a /
            max 1 (alg1Visits L P ℓ p ω k s a : ℝ)) := by
    intro k hk
    have hkK : k ≤ K - 1 := by have := Finset.mem_range.1 hk; omega
    have hPc := fun s a => hcov k hkK s a
    have hπk := expPolicy_isPolicy p.eta (runState L P ℓ p ω k).cumG
    exact episode_bound L P hP (runState L P ℓ p ω k).obs (fun s a => alg1Visits L P ℓ p ω k s a)
      (alg1Policy L P ℓ p ω k) hπk p.beta hPc πstar hπstar p.c1 p.eta p.theta hθ0 hc0 hc1le c13
      (fun P' hP' => h13 St A H L P hP (runState L P ℓ p ω k).obs
        (fun s a => alg1Visits L P ℓ p ω k s a) (fun s a hl => visits_obs L P ℓ p ω k s a hl)
        (alg1Policy L P ℓ p ω k) hπk p.beta hβ1 hPc P' hP')
  have hsum : ∑ k ∈ Finset.range K, ∑ s, occS L P πstar s * alg1Bonus L P ℓ p ω k s +
      bonusTerm L P ℓ p ω πstar ≤
      K * (Real.exp 2 * S * Ar * (p.c1 * p.eta * (H : ℝ) ^ 3 + H * p.theta)) +
        c13 * S * (H : ℝ) ^ 4 * p.beta *
          ∑ k ∈ Finset.range K, ∑ s, ∑ a, occ L P (alg1Policy L P ℓ p ω k) s a /
            max 1 (alg1Visits L P ℓ p ω k s a : ℝ) := by
    unfold bonusTerm
    rw [← Finset.sum_add_distrib]
    calc _ ≤ ∑ k ∈ Finset.range K, (Real.exp 2 * S * Ar * (p.c1 * p.eta * (H : ℝ) ^ 3 + H * p.theta) +
        H * (c13 * S * (H : ℝ) ^ 3 * p.beta *
          ∑ s, ∑ a, occ L P (alg1Policy L P ℓ p ω k) s a /
            max 1 (alg1Visits L P ℓ p ω k s a : ℝ))) := Finset.sum_le_sum hep
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Finset.mul_sum]
        congr 1; apply Finset.sum_congr rfl; intro k _; ring
  have h14' : ∑ k ∈ Finset.range K, ∑ s, ∑ a, occ L P (alg1Policy L P ℓ p ω k) s a /
      max 1 (alg1Visits L P ℓ p ω k s a : ℝ) ≤
      2 * S * Ar * (2 + Real.log K) + 2 * (H : ℝ) * p.iota := h14
  rw [hc1_def, hθ_def] at hsum
  exact final_arith S Ar H K C p.nu p.eta p.iota p.beta c13 _ _ (Real.log K) hS1 hA1
    (by positivity) hSHr (by positivity) hC1 hν0 hη0.le (by linarith) (by linarith) hc13.le h14' hιK
    hsum
