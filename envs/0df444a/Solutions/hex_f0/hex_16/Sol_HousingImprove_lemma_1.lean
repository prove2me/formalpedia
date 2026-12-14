-- Prove2me | solution 1 for HousingImprove.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-14T16:24:51.09829+00:00
-- url     : https://prove2.me/submissions/4356fa25-0584-4375-986f-e9cd1b9e5d4f

import Mathlib
import Definitions.hex_de.hex_83.Def_HousingImprove_IsPImprovement
import Definitions.hex_da.hex_b0.Def_HousingImprove_Step
import Theorems.hex_5d.hex_a3.Thm_HousingImprove_new_augmenting_arcs
import Theorems.hex_ec.hex_99.Thm_HousingImprove_init_subAllocation
import Theorems.hex_4f.hex_9d.Thm_HousingImprove_step_invariants

open HousingImprove

universe u

private lemma tildeAcc_refl {N : Type u} (H' : Market N) (p : N) (X : Equiv.Perm N)
    (Q : Set N) (hQ : Q ⊆ Qset H' X p) (x : Tilde Q) :
    tildeAcc H' p Q x x := by
  cases x with
  | inl a =>
    refine ⟨(H'.isStrictOrder a).irrefl a, ?_⟩
    rintro ⟨haQ, rfl⟩
    exact (hQ haQ).1 rfl
  | inr q => rfl

private lemma acceptable_imp_tildeAcc {N : Type u} (H' : Market N) (p : N) (X : Equiv.Perm N)
    (Q : Set N) (hQ : Q ⊆ Qset H' X p) {x y : Tilde Q}
    (hacc : (tildeMarket H' p Q).Acceptable x y) :
    tildeAcc H' p Q x y := by
  by_contra hnot
  exact hacc (Or.inr ⟨hnot, tildeAcc_refl H' p X Q hQ x⟩)

private lemma init_aug_target_inl {N : Type u} [Fintype N] (H H' : Market N) (p : N)
    (X : Equiv.Perm N) (Q : Set N) (hQ : IsQChoice H H' X p Q)
    {a b : Tilde Q} (haug : IsAugmenting (tildeMarket H' p Q) Set.univ (hmInit X Q).Y a b) :
    ∃ b₀ : N, b = .inl b₀ := by
  cases b with
  | inl b₀ => exact ⟨b₀, rfl⟩
  | inr q =>
    exfalso
    have hacc : tildeAcc H' p Q a (.inr q) :=
      acceptable_imp_tildeAcc H' p X Q hQ.2 haug.2.2.1
    cases a with
    | inr q' =>
      have hqq : q' = q := hacc
      subst hqq
      rcases haug.2.2.2 with ⟨_, hne⟩ | ⟨c, hc, _⟩
      · exact hne rfl
      · simp [hmInit] at hc
    | inl a₀ =>
      have hqa : q.1 = a₀ := hacc
      have haQ : a₀ ∈ Q := hqa ▸ q.2
      have hYa : (hmInit X Q).Y (.inl a₀) = some (.inr q) := by
        have hqeq : (⟨a₀, haQ⟩ : {x : N // x ∈ Q}) = q := Subtype.ext hqa.symm
        simp [hmInit, haQ, hqeq]
      rcases haug.2.2.2 with ⟨hV, _⟩ | ⟨c, hc, hlt⟩
      · cases (hYa.symm.trans hV.2)
      · rw [hYa] at hc
        cases hc
        exact ((tildeMarket H' p Q).isStrictOrder (.inl a₀)).irrefl (.inr q) hlt

private lemma init_aug_inl_imp_H_lt {N : Type u} [Fintype N] (H H' : Market N) (p : N)
    (X : Equiv.Perm N) (hX : H.IsCore X) (hH : IsPImprovement p H H')
    (Q : Set N) (hQ : IsQChoice H H' X p Q)
    {a b : N} (haug : IsAugmenting (tildeMarket H' p Q) Set.univ (hmInit X Q).Y (.inl a) (.inl b)) :
    H.lt a (X a) b := by
  have hinit := init_subAllocation H H' p X hX hH Q hQ
  have hacc_ab : tildeAcc H' p Q (.inl a) (.inl b) :=
    acceptable_imp_tildeAcc H' p X Q hQ.2 haug.2.2.1
  have hnot_qp : ¬ (a ∈ Q ∧ b = p) := hacc_ab.2
  have hltH' : H'.lt a (X a) b := by
    by_cases haQ : a ∈ Q
    · have hYa : (hmInit X Q).Y (.inl a) = some (.inr ⟨a, haQ⟩) := by simp [hmInit, haQ]
      rcases haug.2.2.2 with ⟨hV, _⟩ | ⟨c, hc, hlt⟩
      · cases (hYa.symm.trans hV.2)
      · rw [hYa] at hc
        cases hc
        have hacc_c : tildeAcc H' p Q (.inl a) (.inr ⟨a, haQ⟩) := rfl
        have hrel : tildeRel H' p Q (.inl a) (.inr ⟨a, haQ⟩) (.inl b) := by
          rcases hlt with ⟨_, _, hrel⟩ | ⟨hnot, _⟩
          · exact hrel
          · exact absurd hacc_c hnot
        have hpb : H'.lt a p b := hrel
        have hXp : H'.lt a (X a) p := (hQ.2 haQ).2
        exact (H'.isStrictOrder a).trans (X a) p b hXp hpb
    · have hYa : (hmInit X Q).Y (.inl a) = some (.inl (X a)) := by simp [hmInit, haQ]
      rcases haug.2.2.2 with ⟨hV, _⟩ | ⟨c, hc, hlt⟩
      · cases (hYa.symm.trans hV.2)
      · rw [hYa] at hc
        cases hc
        have hacc_c : tildeAcc H' p Q (.inl a) (.inl (X a)) :=
          acceptable_imp_tildeAcc H' p X Q hQ.2 (hinit.1.1 _ _ hYa).2.2
        rcases hlt with ⟨_, _, hrel⟩ | ⟨hnot, _⟩
        · exact hrel
        · exact absurd hacc_c hnot
  by_contra hnotH
  exact hnot_qp (new_augmenting_arcs H H' p X hX hH Q hQ a b hltH' hnotH)

private lemma init_stable {N : Type u} [Fintype N] (H H' : Market N) (p : N)
    (X : Equiv.Perm N) (hX : H.IsCore X) (hH : IsPImprovement p H H')
    (Q : Set N) (hQ : IsQChoice H H' X p Q) :
    IsStable (tildeMarket H' p Q) (hmInit X Q).alive (hmInit X Q).Y := by
  have halive : (hmInit X Q).alive = Set.univ := by simp [HMState.alive, hmInit]
  rw [halive]
  have hpath : ∀ {x y : Tilde Q},
      Relation.TransGen (IsAugmenting (tildeMarket H' p Q) Set.univ (hmInit X Q).Y) x y →
      ∀ a : N, x = .inl a →
      ∃ b : N, y = .inl b ∧ Relation.TransGen (fun u v => H.lt u (X u) v) a b := by
    intro x y h
    induction h with
    | single hxy =>
      intro a hx
      subst hx
      obtain ⟨b, rfl⟩ := init_aug_target_inl H H' p X Q hQ hxy
      exact ⟨b, rfl, Relation.TransGen.single (init_aug_inl_imp_H_lt H H' p X hX hH Q hQ hxy)⟩
    | tail hxz hzy ih =>
      intro a hx
      obtain ⟨c, hc, hpath_ac⟩ := ih a hx
      subst hc
      obtain ⟨b, rfl⟩ := init_aug_target_inl H H' p X Q hQ hzy
      exact ⟨b, rfl, Relation.TransGen.tail hpath_ac (init_aug_inl_imp_H_lt H H' p X hX hH Q hQ hzy)⟩
  intro x hcyc
  have hxinl : ∃ a : N, x = .inl a := by
    cases hcyc with
    | single hxx => exact init_aug_target_inl H H' p X Q hQ hxx
    | tail _ hzx => exact init_aug_target_inl H H' p X Q hQ hzx
  obtain ⟨a, rfl⟩ := hxinl
  obtain ⟨b, hba, hcycH⟩ := hpath hcyc a rfl
  cases hba
  exact hX.2 a hcycH

private lemma step_aug_mono {N : Type u} [Fintype N] (H H' : Market N) (p : N)
    (X : Equiv.Perm N) (hX : H.IsCore X) (hH : IsPImprovement p H H')
    (Q : Set N) (hQ : IsQChoice H H' X p Q)
    {s s' : HMState Q} (hs : HMReachable H' X p Q s) (hstep : HMStep H' p Q s s')
    {x y : Tilde Q} (haug' : s'.Aug H' p x y) :
    s.Aug H' p x y := by
  classical
  have hinv := step_invariants H H' p X hX hH Q hQ s hs
  cases hstep with
  | step2a a u u' hne hu haug haV hYa =>
    by_cases hxa : x = a
    · subst hxa
      have hlt_uy : (tildeMarket H' p Q).lt x u y := by
        rcases haug'.2.2.2 with ⟨hV', _⟩ | ⟨c, hc, hlt⟩
        · have hnone : Function.update s.Y x (some u) x = none := hV'.2
          simp at hnone
        · simp only [Function.update_self, Option.some.injEq] at hc
          subst hc
          exact hlt
      have hlt_u'u : (tildeMarket H' p Q).lt x u' u := by
        rcases haug.2.2.2 with ⟨hVx, _⟩ | ⟨c, hc, hlt⟩
        · exact absurd hVx haV
        · rw [hYa] at hc
          cases hc
          exact hlt
      exact ⟨haug'.1, haug'.2.1, haug'.2.2.1,
        Or.inr ⟨u', hYa, ((tildeMarket H' p Q).isStrictOrder x).trans u' u y hlt_u'u hlt_uy⟩⟩
    · refine ⟨haug'.1, haug'.2.1, haug'.2.2.1, ?_⟩
      rcases haug'.2.2.2 with ⟨hV', hne'⟩ | ⟨c, hc, hlt⟩
      · refine Or.inl ⟨⟨hV'.1, ?_⟩, hne'⟩
        have hnone : Function.update s.Y a (some u) x = none := hV'.2
        simpa [Function.update_of_ne hxa] using hnone
      · refine Or.inr ⟨c, ?_, hlt⟩
        simpa [Function.update_of_ne hxa] using hc
  | step2b a u hne hu haug haV =>
    by_cases hxa : x = a
    · subst hxa
      exfalso
      obtain ⟨q, hq⟩ := hinv.2.1 haV
      subst hq
      have hacc_u : tildeAcc H' p Q (.inr q) u :=
        acceptable_imp_tildeAcc H' p X Q hQ.2 haug.2.2.1
      have hne_u : (Sum.inr q : Tilde Q) ≠ u := by
        rcases haug.2.2.2 with ⟨_, hne'⟩ | ⟨c, hc, _⟩
        · exact hne'
        · rw [haV.2] at hc
          cases hc
      have hu_eq : u = .inl p := by
        cases u with
        | inl b =>
          have hbp : b = p := hacc_u
          rw [hbp]
        | inr q' =>
          have hqq : q = q' := hacc_u
          exact absurd (congrArg Sum.inr hqq) hne_u
      subst hu_eq
      have hlt_py : (tildeMarket H' p Q).lt (.inr q) (.inl p) y := by
        rcases haug'.2.2.2 with ⟨hV', _⟩ | ⟨c, hc, hlt⟩
        · have hnone : Function.update s.Y (.inr q) (some (.inl p)) (.inr q) = none := hV'.2
          simp at hnone
        · simp only [Function.update_self, Option.some.injEq] at hc
          subst hc
          exact hlt
      rcases hlt_py with ⟨_, _, hrel⟩ | ⟨hnot, _⟩
      · cases hrel.1
      · exact hnot rfl
    · refine ⟨haug'.1, haug'.2.1, haug'.2.2.1, ?_⟩
      rcases haug'.2.2.2 with ⟨hV', hne'⟩ | ⟨c, hc, hlt⟩
      · refine Or.inl ⟨⟨hV'.1, ?_⟩, hne'⟩
        have hnone : Function.update s.Y a (some u) x = none := hV'.2
        simpa [Function.update_of_ne hxa] using hnone
      · refine Or.inr ⟨c, ?_, hlt⟩
        simpa [Function.update_of_ne hxa] using hc
  | step3 u u' hne hnoaug hu huV hYu =>
    have hxu : x ≠ u := by
      intro heq
      subst heq
      have hx' : x ∉ insert x s.R := haug'.1
      simp at hx'
    have hxalive : x ∈ s.alive := fun hR => haug'.1 (Set.mem_insert_of_mem u hR)
    have hyalive : y ∈ s.alive := fun hR => haug'.2.1 (Set.mem_insert_of_mem u hR)
    refine ⟨hxalive, hyalive, haug'.2.2.1, ?_⟩
    rcases haug'.2.2.2 with ⟨hV', hne'⟩ | ⟨c, hc, hlt⟩
    · refine Or.inl ⟨⟨hxalive, ?_⟩, hne'⟩
      have hnone : Function.update s.Y u none x = none := hV'.2
      simpa [Function.update_of_ne hxu] using hnone
    · refine Or.inr ⟨c, ?_, hlt⟩
      simpa [Function.update_of_ne hxu] using hc

theorem solution {N : Type u} [Fintype N] (H H' : Market N) (p : N) (X : Equiv.Perm N)
    (hX : H.IsCore X) (hH : IsPImprovement p H H')
    (Q : Set N) (hQ : IsQChoice H H' X p Q) (s : HMState Q) (hs : HMReachable H' X p Q s) :
    IsStable (tildeMarket H' p Q) s.alive s.Y := by
  induction hs with
  | refl =>
    exact init_stable H H' p X hX hH Q hQ
  | tail hs₁ hstep ih =>
    intro x hcyc
    exact ih x (Relation.TransGen.mono (fun _ _ hab =>
      step_aug_mono H H' p X hX hH Q hQ hs₁ hstep hab) x x hcyc)
