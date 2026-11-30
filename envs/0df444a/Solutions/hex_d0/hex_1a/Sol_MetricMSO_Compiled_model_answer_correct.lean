-- Prove2me | solution 1 for MetricMSO.Compiled.model_answer_correct
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-28T07:46:27.627108+00:00
-- url     : https://prove2.me/submissions/234bbc88-93dc-4cd5-a092-344580d915f5

import Mathlib
import Definitions.hex_da.hex_71.Def_MetricMSO_CompiledModel
import Theorems.hex_74.hex_71.Thm_BinaryTreeAutomata_Automaton_weightedTotal_eq
import Theorems.hex_fa.hex_02.Thm_BinaryTreeAutomata_Automaton_weighted_optimum

namespace MetricMSO.Compiled

open BinaryTreeAutomata
open ExponomialAssortment.FPTAS (encodeNat encodeInt)

private theorem oneWeight {L B : Type} (t : Term L B) (z : t.Marking) :
    t.markingWeight (fun _ _ => (1:ℕ)) z = 1 := by
  induction t with
  | leaf => rfl
  | node b l r il ir => simp [Term.markingWeight,il,ir]

private theorem count_eq (p : Model) : p.count = p.accepted.card := by
  unfold Model.count
  rw [Automaton.weightedTotal_eq]
  simp_rw [oneWeight]
  rw [← Finset.sum_filter]
  change (∑ _z ∈ p.accepted, (1:ℕ)) = p.accepted.card
  simp

private theorem mem_accept (p : Model) (z : p.tree.Marking) :
    z ∈ p.accepted ↔ p.automaton.accept (p.automaton.eval (p.tree.marked z)) = true := by
  simp [Model.accepted]

private theorem sign_scores {B : Type} (t : Term Leaf B) (z : t.Marking) (m : Bool) :
    t.scores (leafScores m) z =
      (objective m (t.scores (leafScores false) z).1, (t.scores (leafScores false) z).2) := by
  induction t with
  | leaf l => cases z <;> cases m <;> simp [Term.scores,leafScores,objective]
  | node b l r il ir =>
    simp only [Term.scores,il z.1,ir z.2,Prod.fst_add,Prod.snd_add]
    cases m <;> simp [objective,neg_add,add_comm] <;> rfl

private def better (m : Bool) {I : Instance} {φ : Formula} {rV rE : ℕ}
    (w : Weights I rV rE) : Set (Assignment I rV rE) :=
  {A | A ∈ Sol I φ rV rE ∧ ∀ B ∈ Sol I φ rV rE, objective m (weight w A) ≤ objective m (weight w B)}

private theorem better_false {I : Instance} {φ : Formula} {rV rE : ℕ} (w : Weights I rV rE) :
    better false (φ:=φ) w = MinSol I φ rV rE w := rfl

private theorem better_true {I : Instance} {φ : Formula} {rV rE : ℕ} (w : Weights I rV rE) :
    better true (φ:=φ) w = MaxSol I φ rV rE w := by
  ext A
  simp [better,MaxSol,objective]

private theorem empty_stats (p : Model) (m : Bool) (h : p.accepted = ∅) : p.stats m = .impossible := by
  unfold Model.stats
  rw [Automaton.weightedTotal_eq,← Finset.sum_filter]
  change (∑ z ∈ p.accepted, _) = _
  rw [h,Finset.sum_empty]
  rfl

private theorem best_data {p : Model} {I : Instance} {φ : Formula} {rV rE : ℕ} {w : Weights I rV rE}
    (e : ↥p.accepted ≃ ↥(Sol I φ rV rE))
    (keys : ∀ z, keyWord p.witnessLength (p.tree.scores (leafScores false) z.val).2 = encodeAssignment (e z).val)
    (weights : ∀ z, (p.tree.scores (leafScores false) z.val).1 = weight w (e z).val)
    (m : Bool) (hn : p.accepted.Nonempty) :
    ∃ c n k A, p.stats m = .value c n k ∧ n = (better m (φ:=φ) w).ncard ∧
      A ∈ better m (φ:=φ) w ∧ objective m c = weight w A ∧ keyWord p.witnessLength k = encodeAssignment A := by
  classical
  let sc := fun z : p.tree.Marking => (p.tree.scores (leafScores m) z).1
  let key := fun z : p.tree.Marking => (p.tree.scores (leafScores m) z).2
  obtain ⟨u,hu,low⟩ := p.accepted.exists_min_image sc hn
  let c := sc u
  let K := p.accepted.filter (fun z => sc z = c)
  have uK : u ∈ K := Finset.mem_filter.mpr ⟨hu,rfl⟩
  have eh (z : ↥p.accepted) : sc z.val = objective m (weight w (e z).val) := by
    dsimp only [sc]
    rw [sign_scores,weights z]
  have ek (z : ↥p.accepted) : keyWord p.witnessLength (key z.val) = encodeAssignment (e z).val := by
    dsimp only [key]
    rw [sign_scores]
    exact keys z
  have opt (z : ↥p.accepted) : z.val ∈ K ↔ (e z).val ∈ better m (φ:=φ) w := by
    constructor
    · intro h
      have eqc := (Finset.mem_filter.mp h).2
      refine ⟨(e z).property,?_⟩
      intro B hB
      let y := e.symm ⟨B,hB⟩
      have hy : (e y).val = B := by simp [y]
      rw [← hy,← eh z,← eh y,eqc]
      exact low _ y.property
    · intro h
      apply Finset.mem_filter.mpr
      refine ⟨z.property,le_antisymm ?_ (low _ z.property)⟩
      have hh := h.2 (e ⟨u,hu⟩).val (e ⟨u,hu⟩).property
      change sc z.val ≤ sc u
      rwa [eh z,eh ⟨u,hu⟩]
  let eqv : ↥K ≃ ↥(better m (φ:=φ) w) :=
    { toFun := fun z =>
        let y : ↥p.accepted := ⟨z.val,(Finset.mem_filter.mp z.property).1⟩
        ⟨(e y).val,(opt y).mp z.property⟩
      invFun := fun A =>
        let y := e.symm ⟨A.val,A.property.1⟩
        ⟨y.val,(opt y).mpr (by simpa [y] using A.property)⟩
      left_inv := by intro z; apply Subtype.ext; simp
      right_inv := by intro A; apply Subtype.ext; simp }
  obtain ⟨z,hz,hkey⟩ := Finset.exists_mem_eq_sup K ⟨u,uK⟩ key
  let v : ↥p.accepted := ⟨z,(Finset.mem_filter.mp hz).1⟩
  have hval : p.stats m = .value c K.card (K.sup key) := by
    have h := Automaton.weighted_optimum p.automaton (leafScores m) p.tree c
      (fun x hx => low x ((mem_accept p x).mpr hx)) ⟨u,(mem_accept p u).mp hu,rfl⟩
    simpa only [Model.stats,K,Model.accepted,Finset.filter_filter,sc,key] using h
  refine ⟨c,K.card,K.sup key,(e v).val,hval,?_,(opt v).mp hz,?_,?_⟩
  · change K.card = Nat.card ↥(better m (φ:=φ) w)
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_congr eqv
  · have hh := (Finset.mem_filter.mp hz).2
    have eqc : c = objective m (weight w (e v).val) := hh.symm.trans (eh v)
    rw [eqc]; cases m <;> simp [objective]
  · rw [hkey]; exact ek v

/-- The DP answer, including the public optimum witness and the counts of all ties,
is a correct answer on every instance represented by the compiled model. -/
theorem certified_model_answer_correct (p : Model) (task : Task) (I : Instance) (φ : Formula)
    (rV rE : ℕ) (w : Weights I rV rE) (h : Presents p task I φ rV rE w) :
    CorrectAnswer task I φ rV rE w (p.answer task) := by
  classical
  obtain ⟨e,keys,weights⟩ := h
  have card : p.count = (Sol I φ rV rE).ncard := by
    rw [count_eq]
    change p.accepted.card = Nat.card ↥(Sol I φ rV rE)
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_congr e
  have pos : 0 < p.count ↔ (Sol I φ rV rE).Nonempty := card ▸ Set.ncard_pos (Set.toFinite _)
  by_cases hn : p.accepted.Nonempty
  · have get (m : Bool) (h : task.weighted = true) := best_data e keys (weights h) m hn
    cases task with
    | decide => simp only [CorrectAnswer,Model.answer,pos]
    | count => simp only [CorrectAnswer,Model.answer,card]
    | minimize =>
      obtain ⟨c,n,k,A,hs,_,ha,hc,hk⟩ := get false rfl
      exact Or.inr ⟨A,ha,by simp [Model.answer,optimumWord,hs,hc,hk]⟩
    | maximize =>
      obtain ⟨c,n,k,A,hs,_,ha,hc,hk⟩ := get true rfl
      exact Or.inr ⟨A,better_true (φ:=φ) w ▸ ha,by simp [Model.answer,optimumWord,hs,hc,hk]⟩
    | countMin =>
      obtain ⟨c,n,k,A,hs,hc,_,_,_⟩ := get false rfl
      simp [CorrectAnswer,Model.answer,optimumWord,hs,hc,better_false]
    | countMax =>
      obtain ⟨c,n,k,A,hs,hc,_,_,_⟩ := get true rfl
      simp [CorrectAnswer,Model.answer,optimumWord,hs,hc,better_true]
  · have he := Finset.not_nonempty_iff_eq_empty.mp hn
    have hc : p.count = 0 := by rw [count_eq,he,Finset.card_empty]
    have no : Sol I φ rV rE = ∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      intro hh
      have := pos.mpr hh
      omega
    have lo : MinSol I φ rV rE w = ∅ := by ext A; simp [MinSol,no]
    have hi : MaxSol I φ rV rE w = ∅ := by ext A; simp [MaxSol,no]
    cases task <;> simp [CorrectAnswer,Model.answer,optimumWord,empty_stats p _ he,no,hc,lo,hi]

end MetricMSO.Compiled

open MetricMSO.Compiled
open MetricMSO MetricMSO.Compiled

theorem solution (p : Model) (task : Task) (I : Instance) (φ : Formula)
    (rV rE : ℕ) (w : Weights I rV rE) (h : Presents p task I φ rV rE w) :
    CorrectAnswer task I φ rV rE w (p.answer task) := by
  apply MetricMSO.Compiled.certified_model_answer_correct <;> assumption
