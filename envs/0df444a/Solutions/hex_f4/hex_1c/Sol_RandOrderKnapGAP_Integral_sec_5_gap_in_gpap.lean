-- Prove2me | solution 1 for RandOrderKnapGAP.Integral.sec_5_gap_in_gpap
-- status  : ACCEPTED   (prove)
-- author  : @DLamdata
-- created : 2026-12-03T06:14:38.922157+00:00
-- url     : https://prove2.me/submissions/657efe3c-7061-467e-90b3-54643342cfd3

import Definitions.hex_fd.hex_d2.Def_RandOrderKnapGAP_Integral_Instances

open RandOrderKnapGAP.Integral

private theorem actionValue {n m : ℕ} (I : GAPInstance n m) (i : Fin n) (a : Fin (m + 1)) :
    (I.toGPAP.item i).val a =
      match finSuccEquiv m a with
      | none => 0
      | some b => I.value i b := by
  refine Fin.cases ?_ (fun j => ?_) a <;> simp [GAPInstance.toGPAP]

private theorem actionLoad {n m : ℕ} (I : GAPInstance n m) (i : Fin n)
    (a : Fin (m + 1)) (b : Fin m) :
    (I.toGPAP.item i).cons a b = if finSuccEquiv m a = some b then I.size i b else 0 := by
  refine Fin.cases ?_ (fun j => ?_) a <;> simp [GAPInstance.toGPAP, eq_comm]

private theorem resourceDeletion {n m : ℕ} (I : GAPInstance n m) :
    I.toGPAP.ResourceDeletion := by
  classical
  intro i
  let w (a : Fin (m + 1)) (b : Fin m) := if finSuccEquiv m a = some b then I.value i b else 0
  let retain (a : Fin (m + 1)) (T : Finset (Fin m)) : Fin (m + 1) :=
    Fin.cases 0 (fun b => if b ∈ T then b.succ else 0) a
  refine ⟨w, retain, ?_, ?_, ?_, ?_⟩
  · intro a b
    dsimp only [w]
    split <;> first | exact I.value_nonneg i b | exact le_rfl
  · intro a
    refine Fin.cases ?_ (fun j => ?_) a
    · simp [w, actionValue, fun b : Fin m => (Fin.succ_ne_zero b).symm]
    · simp [w, actionValue]
  · intro a
    refine Fin.cases ?_ (fun j => ?_) a
    · intro T b
      simp [retain, actionLoad]
    · intro T b
      by_cases h : j ∈ T <;> by_cases e : j = b
      all_goals first | subst b; simp [retain, actionLoad, h] | simp [retain, actionLoad, h, e]
  · intro a
    refine Fin.cases ?_ (fun j => ?_) a
    · intro T
      simp [w, retain, actionValue, fun b : Fin m => (Fin.succ_ne_zero b).symm]
    · intro T
      by_cases h : j ∈ T <;> simp [w, retain, actionValue, h]

private theorem sameMaximum {α β : Type*} {s : Finset α} {t : Finset β}
    {hs : s.Nonempty} {ht : t.Nonempty} {v : α → ℝ} {w : β → ℝ}
    (forth : ∀ x ∈ s, ∃ y ∈ t, v x = w y) (back : ∀ y ∈ t, ∃ x ∈ s, v x = w y) :
    s.sup' hs v = t.sup' ht w := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro x hx
    obtain ⟨y, hy, h⟩ := forth x hx
    exact h.le.trans (Finset.le_sup' w hy)
  · apply Finset.sup'_le
    intro y hy
    obtain ⟨x, hx, h⟩ := back y hy
    exact h.ge.trans (Finset.le_sup' v hx)

private theorem gapOpt {n m : ℕ} (I : GAPInstance n m) : I.toGPAP.OPT = I.OPT := by
  classical
  have feasible (a : Fin n → Fin (m + 1)) :
      I.toGPAP.Feasible a ↔ I.Feasible (fun i => finSuccEquiv m (a i)) := by
    simp only [GPAPInstance.Feasible, GAPInstance.Feasible, GAPInstance.load, actionLoad]
    rfl
  have value (a : Fin n → Fin (m + 1)) :
      ∑ i, (I.toGPAP.item i).val (a i) = I.assignValue (fun i => finSuccEquiv m (a i)) := by
    simp only [GAPInstance.assignValue, actionValue]
    apply Finset.sum_congr rfl
    intro i _
    cases finSuccEquiv m (a i) <;> rfl
  unfold GPAPInstance.OPT GAPInstance.OPT
  apply sameMaximum
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ⟨_, (feasible a).mp ha, value a⟩
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    let g (i : Fin n) := (finSuccEquiv m).symm (a i)
    have hg : (fun i => finSuccEquiv m (g i)) = a := funext (fun i => (finSuccEquiv m).apply_symm_apply (a i))
    refine ⟨g, (feasible g).mpr ?_, ?_⟩
    · rwa [hg]
    · exact (value g).trans (congrArg I.assignValue hg)

private theorem knapsackOpt {n : ℕ} (I : KnapsackInstance n) : I.toGAP.OPT = I.OPT := by
  classical
  let chosen (a : Fin n → Option (Fin 1)) := Finset.univ.filter (fun i => a i = some 0)
  have feasible (a : Fin n → Option (Fin 1)) : I.toGAP.Feasible a ↔ I.Feasible (chosen a) := by
    simp only [GAPInstance.Feasible, GAPInstance.load, KnapsackInstance.Feasible, chosen,
      Finset.sum_filter]
    constructor
    · intro h
      exact h 0
    · intro h b
      obtain rfl : b = 0 := Subsingleton.elim _ _
      exact h
  have value (a : Fin n → Option (Fin 1)) :
      I.toGAP.assignValue a = ∑ i ∈ chosen a, I.value i := by
    simp only [GAPInstance.assignValue, chosen, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    cases h : a i with
    | none => simp
    | some b =>
      obtain rfl : b = 0 := Subsingleton.elim _ _
      simp [KnapsackInstance.toGAP]
  unfold GAPInstance.OPT KnapsackInstance.OPT
  apply sameMaximum
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ⟨chosen a, (feasible a).mp ha, value a⟩
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    let a (i : Fin n) : Option (Fin 1) := if i ∈ S then some 0 else none
    have h : chosen a = S := by
      ext i
      by_cases hi : i ∈ S <;> simp [chosen, a, hi]
    refine ⟨a, (feasible a).mpr ?_, ?_⟩
    · rwa [h]
    · simpa only [h] using value a

theorem solution :
    (∀ (n m : ℕ) (I : GAPInstance n m),
      I.toGPAP.ResourceDeletion ∧ I.toGPAP.OPT = I.OPT) ∧
    (∀ (n : ℕ) (I : KnapsackInstance n), I.toGAP.OPT = I.OPT) :=
  ⟨fun _ _ I => ⟨resourceDeletion I, gapOpt I⟩, fun _ I => knapsackOpt I⟩
