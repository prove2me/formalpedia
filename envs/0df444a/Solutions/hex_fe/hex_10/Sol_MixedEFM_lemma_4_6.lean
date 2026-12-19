-- Prove2me | solution 1 for MixedEFM.lemma_4_6
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:54:36.691047+00:00
-- url     : https://prove2.me/submissions/592c2d49-e544-447a-884f-98913f2deffa

import Definitions.hex_78.hex_a5.Def_MixedEFM_Algorithm4Execution

open MixedEFM
noncomputable section

variable {Agent Item : Type} [Fintype Agent] [Nonempty Agent] [DecidableEq Agent]
  [Fintype Item] [DecidableEq Item]

private theorem transfer (I : Model Agent Item) (Z : Finset Item) (B : Finset (Finset Item))
    (q b : ℕ) (F : RoundFlow Agent Item) (R : CandidateRound Agent Item)
    (enc : F.Encodes R) (valid : ∀ i S, R.metaGood i = some S → (R.chore i).isSome) :
    (F.Feasible Z B q b ↔ R.Valid Z B q b) ∧ F.profit I = R.value I := by
  classical
  have none : ∀ i, R.chore i = Option.none → R.metaGood i = Option.none := by
    intro i hi
    cases hm : R.metaGood i with
    | none => rfl
    | some S => have h := valid i S hm; simp [hi] at h
  have count : F.value = R.realCount := by
    unfold RoundFlow.value CandidateRound.realCount
    congr 1; ext i; simp [enc i]
  have unpaired : F.unpaired = R.realCount - R.attachedCount := by
    let C := Finset.univ.filter fun i => (R.chore i).isSome
    let M := Finset.univ.filter fun i => (R.metaGood i).isSome
    have sub : M ⊆ C := by
      intro i hi
      obtain ⟨S,hS⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, valid i S hS⟩
    change _ = C.card - M.card
    rw [← Finset.card_sdiff_of_subset sub]
    unfold RoundFlow.unpaired
    congr 1; ext i
    cases hc : R.chore i <;> cases hm : R.metaGood i <;> simp [C,M,enc i,hc,hm]
  have route (i : Agent) (c : Item) (S : Option (Finset Item)) :
      F.route i = some (c,S) ↔ R.chore i = some c ∧ R.metaGood i = S := by
    cases hc : R.chore i <;> simp [enc i,hc]
  constructor
  · unfold RoundFlow.Feasible
    simp only [count, unpaired, route]
    constructor
    · rintro ⟨he,hb,hmem,hc,hm⟩
      refine ⟨he, fun i c hi => (hmem i c _ ⟨hi,rfl⟩).1, ?_, ?_, ?_, he ▸ hb⟩
      · intro i S hi
        obtain ⟨c,hci⟩ := Option.isSome_iff_exists.mp (valid i S hi)
        exact ⟨(hmem i c _ ⟨hci,rfl⟩).2 S hi, valid i S hi⟩
      · exact fun i j c hi hj => hc i j c _ _ ⟨hi,rfl⟩ ⟨hj,rfl⟩
      · intro i j S hi hj
        obtain ⟨c,hci⟩ := Option.isSome_iff_exists.mp (valid i S hi)
        obtain ⟨d,hcj⟩ := Option.isSome_iff_exists.mp (valid j S hj)
        exact hm i j c d S ⟨hci,hi⟩ ⟨hcj,hj⟩
    · rintro ⟨he,hc,hm,hci,hmi,hb⟩
      exact ⟨he, he.symm ▸ hb, fun i c S hi => ⟨hc i c hi.1,
        fun T hT => (hm i T (hi.2.trans hT)).1⟩,
        fun i j c _ _ hi hj => hci i j c hi.1 hj.1,
        fun i j _ _ S hi hj => hmi i j S hi.2 hj.2⟩
  · apply Finset.sum_congr rfl
    intro i _
    cases hc : R.chore i with
    | none => simp [enc i, hc, none i hc]
    | some c => simp [enc i,hc]

theorem solution {Agent Item : Type} [Fintype Agent] [Nonempty Agent]
    [DecidableEq Agent] [Fintype Item] [DecidableEq Item]
    (I : Model Agent Item) (Z : Finset Item) (B : Finset (Finset Item)) (q b : ℕ) :
    (∀ F : RoundFlow Agent Item, F.Feasible Z B q b →
      ∃ R : CandidateRound Agent Item,
        R.Valid Z B q b ∧ F.Encodes R ∧ F.profit I = R.value I) ∧
    (∀ R : CandidateRound Agent Item, R.Valid Z B q b →
      ∃ F : RoundFlow Agent Item,
        F.Feasible Z B q b ∧ F.Encodes R ∧ F.profit I = R.value I) := by
  constructor
  · intro F hF
    let R : CandidateRound Agent Item :=
      ⟨fun i => (F.route i).map Prod.fst, fun i => (F.route i).bind Prod.snd⟩
    have enc : F.Encodes R := by
      intro i; cases h : F.route i <;> simp [R,h]
    have hv : ∀ i S, R.metaGood i = some S → (R.chore i).isSome := by
      intro i S; cases h : F.route i <;> simp [R,h]
    have h := transfer I Z B q b F R enc hv
    exact ⟨R,h.1.mp hF,enc,h.2⟩
  · intro R hR
    let F : RoundFlow Agent Item := ⟨fun i => (R.chore i).map fun c => (c,R.metaGood i)⟩
    have enc : F.Encodes R := fun _ => rfl
    have h := transfer I Z B q b F R enc (fun i S hi => (hR.2.2.1 i S hi).2)
    exact ⟨F,h.1.mpr hR,enc,h.2⟩
