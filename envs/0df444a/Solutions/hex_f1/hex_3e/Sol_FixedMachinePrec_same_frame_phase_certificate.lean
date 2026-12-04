-- Prove2me | solution 1 for FixedMachinePrec.same_frame_phase_certificate
-- status  : ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-04T14:53:36.502261+00:00
-- url     : https://prove2.me/submissions/6a5080d3-2f6b-45ea-9797-8e3004667d41

import Definitions.hex_05.hex_0f.Def_FixedMachinePrec_RecursiveRecipeCertificates
import Theorems.hex_74.hex_43.Thm_FixedMachinePrec_grouped_strict_child_bounds

set_option maxHeartbeats 2000000

namespace FixedMachinePrec

private theorem shape_sublist {N : ℕ} {m : ℕ}
    {old next : List (RankedEntryRecipe N)} (shape : RecipeShape m old) (sub : next.Sublist old) :
    RecipeShape m next :=
  ⟨fun e he => shape.1 e (sub.subset he),shape.2.sublist sub⟩

private theorem shape_restrict_head {N : ℕ} {m : ℕ} (h : ℕ)
    (entries : List (RankedEntryRecipe N)) (shape : RecipeShape m entries) :
    RecipeShape m (entries.modifyHead (restrictRecipe h)) := by
  cases entries with
  | nil => exact shape
  | cons e rest =>
    obtain ⟨bounds,sorted⟩ := shape
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    refine ⟨?_,List.pairwise_cons.mpr ⟨head,tail⟩⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact bounds e (by simp)
    · exact bounds f (by simp [hf])

private theorem shape_append_injection {N : ℕ} {m : ℕ}
    (entries : List (RankedEntryRecipe N)) (shape : RecipeShape m entries)
    (fresh : Formula N) (small : fresh.leaves ≤ 2) :
    RecipeShape m (entries ++ [(fresh,none)]) := by
  refine ⟨?_,List.pairwise_append.mpr ⟨shape.2,by simp,?_⟩⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact shape.1 e he
    · obtain rfl := List.mem_singleton.mp he
      simpa using small.trans (show 2 ≤ m+2 by omega)
  · intro e _ f hf
    obtain rfl := List.mem_singleton.mp hf
    exact ⟨small,rfl⟩

theorem recipe_shape_along_updates {N : ℕ} (m : ℕ)
    (initial entries : List (RankedEntryRecipe N)) (initialShape : RecipeShape m initial)
    (path : Relation.ReflTransGen (RecipeStep m) initial entries) : RecipeShape m entries := by
  induction path with
  | refl => exact initialShape
  | tail path step ih =>
    obtain ⟨i,h,fresh,keep,_,_,small,rfl⟩ := step
    exact shape_sublist (shape_append_injection _
      (shape_restrict_head h _ (shape_sublist ih (List.drop_sublist _ _))) fresh small)
      List.filter_sublist

theorem restrictRecipe_exact {N : ℕ} (p : Fin N → Fin N → Prop) [DecidableRel p]
    (rank : Fin N → ℕ) (e : RankedEntryRecipe N) (h : ℕ) :
    (recipeFormula (restrictRecipe h e)).eval p rank =
      (recipeFormula e).eval p rank ∩ Atom.rankSuffixSet rank h := by
  rcases e with ⟨base,threshold⟩
  cases threshold with
  | none => rfl
  | some old =>
    ext x
    simp only [recipeFormula,restrictRecipe,Formula.eval,Atom.eval,Atom.rankSuffixSet,
      Finset.mem_inter,Finset.mem_filter,Finset.mem_univ,true_and,max_le_iff]
    tauto

theorem restrictRecipe_valid {N : ℕ} (m h : ℕ) (e : RankedEntryRecipe N)
    (valid : (recipeFormula e).Valid m) (range : 1 ≤ h ∧ h ≤ N+1) :
    (recipeFormula (restrictRecipe h e)).Valid m := by
  rcases e with ⟨base,threshold⟩
  cases threshold with
  | none => exact ⟨valid,range⟩
  | some old =>
    obtain ⟨baseValid,oldRange⟩ := valid
    refine ⟨baseValid,?_,?_⟩
    · exact range.1.trans (le_max_right _ _)
    · exact max_le oldRange.2 range.2

theorem recipe_budget_along_updates {N : ℕ} (m : ℕ)
    (initial entries : List (RankedEntryRecipe N)) (initialShape : RecipeShape m initial)
    (path : Relation.ReflTransGen (RecipeStep m) initial entries) :
    (∀ e ∈ entries, (recipeFormula e).leaves ≤ m+3) ∧
    ∀ first rest, entries = first :: rest →
      ∀ e ∈ rest, e.2 = none ∧ (recipeFormula e).leaves ≤ 2 := by
  have shape := recipe_shape_along_updates m initial entries initialShape path
  constructor
  · intro e he
    have bound := shape.1 e he
    rcases e with ⟨base,threshold⟩
    change base.leaves ≤ m+2 at bound
    cases threshold <;> simp only [recipeFormula,Formula.leaves] <;> omega
  · intro first rest eq e he
    have h := (List.pairwise_cons.mp (eq ▸ shape.2)).1 e he
    exact ⟨h.2,by simpa only [recipeFormula,h.2] using h.1⟩

theorem recipe_valid_along_updates {N : ℕ} (m : ℕ)
    (initial entries : List (RankedEntryRecipe N))
    (initialValid : ∀ e ∈ initial, (recipeFormula e).Valid m)
    (path : Relation.ReflTransGen (RecipeStep m) initial entries) :
    ∀ e ∈ entries, (recipeFormula e).Valid m := by
  induction path with
  | refl => exact initialValid
  | @tail a b path step ih =>
    obtain ⟨i,h,fresh,keep,range,freshValid,_,rfl⟩ := step
    have dropValid : ∀ e ∈ a.drop i, (recipeFormula e).Valid m :=
      fun e he => ih e ((List.drop_sublist i a).subset he)
    have restrictValid : ∀ e ∈ (a.drop i).modifyHead (restrictRecipe h), (recipeFormula e).Valid m := by
      cases eq : a.drop i with
      | nil => simp [eq,List.modifyHead]
      | cons first rest =>
        intro e he
        simp only [eq,List.modifyHead,List.mem_cons] at he
        rcases he with rfl | he
        · exact restrictRecipe_valid m h first (dropValid first (by simp [eq])) range
        · exact dropValid e (by simp [eq,he])
    intro e he
    rcases List.mem_append.mp (List.mem_filter.mp he).1 with he | he
    · exact restrictValid e he
    · obtain rfl := List.mem_singleton.mp he
      exact freshValid

theorem recipe_family_witnesses {N : ℕ} (m : ℕ)
    (p : Fin N → Fin N → Prop) [DecidableRel p] (rank : Fin N → ℕ)
    (initial entries : List (RankedEntryRecipe N)) (initialShape : RecipeShape m initial)
    (initialValid : ∀ e ∈ initial, (recipeFormula e).Valid m)
    (path : Relation.ReflTransGen (RecipeStep m) initial entries) :
    (∀ e ∈ entries, (recipeFormula e).eval p rank ∈ family p rank m (m+3)) ∧
    ∀ first rest, entries = first :: rest →
      ∀ e ∈ rest, (recipeFormula e).eval p rank ∈ family p rank m 2 := by
  classical
  have bounds := recipe_budget_along_updates m initial entries initialShape path
  have valid := recipe_valid_along_updates m initial entries initialValid path
  constructor
  · intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,recipeFormula e,valid e he,bounds.1 e he,rfl⟩
  · intro first rest eq e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,recipeFormula e,
      valid e (eq ▸ List.mem_cons_of_mem first he),(bounds.2 first rest eq e he).2,rfl⟩

private theorem good_sublist {N : ℕ} {m : ℕ} {A B : List (RankedEntryRecipe N)}
    (good : GoodRecipeGroup m B) (sub : A.Sublist B) : GoodRecipeGroup m A :=
  ⟨sub.length_le.trans good.1,fun e he => good.2.1 e (sub.subset he),good.2.2.sublist sub⟩

private theorem simple_sublist {N : ℕ} {A B : List (RankedEntryRecipe N)}
    (good : SimpleRecipeGroup B) (sub : A.Sublist B) : SimpleRecipeGroup A :=
  ⟨sub.length_le.trans good.1,fun e he => good.2 e (sub.subset he)⟩

private theorem good_trim {N : ℕ} {m : ℕ} (d h : ℕ) (B : List (RankedEntryRecipe N))
    (good : GoodRecipeGroup m B) : GoodRecipeGroup m (trimRecipeGroup d h B) := by
  have dropped := good_sublist good (List.drop_sublist d B)
  unfold trimRecipeGroup
  cases eq : B.drop d with
  | nil => simpa [eq,List.modifyHead] using dropped
  | cons first rest =>
    change GoodRecipeGroup m (restrictRecipe h first :: rest)
    have old : GoodRecipeGroup m (first :: rest) := eq ▸ dropped
    refine ⟨old.1,?_,?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact old.2.1 first (by simp)
      · exact old.2.1 e (by simp [he])
    · exact List.pairwise_cons.mpr (List.pairwise_cons.mp old.2.2)

private theorem grouped_sublist {N : ℕ} {m : ℕ}
    {old next : List (List (RankedEntryRecipe N))} (shape : GroupedRecipeShape m old)
    (sub : next.Sublist old) : GroupedRecipeShape m next :=
  ⟨fun B hb => shape.1 B (sub.subset hb),shape.2.sublist sub⟩

private theorem grouped_trim_head {N : ℕ} {m : ℕ} (d h : ℕ)
    (groups : List (List (RankedEntryRecipe N))) (shape : GroupedRecipeShape m groups) :
    GroupedRecipeShape m (groups.modifyHead (trimRecipeGroup d h)) := by
  cases groups with
  | nil => exact shape
  | cons B rest =>
    refine ⟨?_,List.pairwise_cons.mpr (List.pairwise_cons.mp shape.2)⟩
    intro C hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact good_trim d h B (shape.1 B (by simp))
    · exact shape.1 C (by simp [hc])

private theorem grouped_filter_entries {N : ℕ} {m : ℕ}
    (keep : RankedEntryRecipe N → Bool) (groups : List (List (RankedEntryRecipe N)))
    (shape : GroupedRecipeShape m groups) :
    GroupedRecipeShape m (groups.map fun B => B.filter keep) := by
  constructor
  · intro B hb
    obtain ⟨C,hc,rfl⟩ := List.mem_map.mp hb
    exact good_sublist (shape.1 C hc) List.filter_sublist
  · apply List.pairwise_map.mpr
    exact shape.2.imp (fun h => simple_sublist h List.filter_sublist)

private theorem grouped_append_fresh {N : ℕ} {m : ℕ}
    (fresh : Formula N) (small : fresh.leaves ≤ 2)
    (groups : List (List (RankedEntryRecipe N))) (shape : GroupedRecipeShape m groups) :
    GroupedRecipeShape m (groups ++ [[(fresh,none)]]) := by
  have simple : SimpleRecipeGroup [(fresh,none)] := by
    refine ⟨by simp,?_⟩
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨small,rfl⟩
  have good : GoodRecipeGroup m [(fresh,none)] := by
    refine ⟨by simp,?_,by simp⟩
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact small.trans (by omega)
  refine ⟨?_,List.pairwise_append.mpr ⟨shape.2,by simp,?_⟩⟩
  · intro B hb
    rcases List.mem_append.mp hb with hb | hb
    · exact shape.1 B hb
    · obtain rfl := List.mem_singleton.mp hb
      exact good
  · intro B _ C hc
    obtain rfl := List.mem_singleton.mp hc
    exact simple

theorem grouped_recipe_shape_along_updates {N : ℕ} (m : ℕ)
    (initial groups : List (List (RankedEntryRecipe N)))
    (initialShape : GroupedRecipeShape m initial)
    (path : Relation.ReflTransGen (GroupedRecipeStep m) initial groups) :
    GroupedRecipeShape m groups := by
  induction path with
  | refl => exact initialShape
  | tail path step ih =>
    obtain ⟨i,d,h,fresh,keepEntry,keepGroup,_,_,small,rfl⟩ := step
    exact grouped_sublist (grouped_append_fresh fresh small _
      (grouped_filter_entries keepEntry _ (grouped_trim_head d h _
        (grouped_sublist ih (List.drop_sublist _ _))))) List.filter_sublist

theorem grouped_recipe_leaf_budgets {N : ℕ} (m : ℕ)
    (initial groups : List (List (RankedEntryRecipe N)))
    (initialShape : GroupedRecipeShape m initial)
    (path : Relation.ReflTransGen (GroupedRecipeStep m) initial groups) :
    (∀ B ∈ groups, (groupRecipeFormula B).leaves ≤ m+4) ∧
    ∀ first rest, groups = first :: rest → ∀ B ∈ rest, (groupRecipeFormula B).leaves ≤ 2 := by
  have shape := grouped_recipe_shape_along_updates m initial groups initialShape path
  have firstBudget (B : List (RankedEntryRecipe N)) (good : GoodRecipeGroup m B) :
      (groupRecipeFormula B).leaves ≤ m+4 := by
    cases B with
    | nil => simp [groupRecipeFormula,Formula.leaves]
    | cons e rest =>
      have head := good.2.1 e (by simp)
      have headBudget : (recipeFormula e).leaves ≤ m+3 := by
        rcases e with ⟨base,threshold⟩
        change base.leaves ≤ m+2 at head
        cases threshold <;> simp [recipeFormula,Formula.leaves] <;> omega
      cases rest with
      | nil => simpa only [groupRecipeFormula] using headBudget.trans (by omega)
      | cons f tail =>
        have companion := (List.pairwise_cons.mp good.2.2).1 f (by simp)
        have emptyTail : tail = [] := by
          have len := good.1
          simp only [List.length_cons] at len
          exact List.length_eq_zero_iff.mp (by omega)
        subst tail
        have fBudget : (recipeFormula f).leaves ≤ 1 := by
          simpa only [recipeFormula,companion.2] using companion.1
        simp only [groupRecipeFormula,Formula.leaves]
        omega
  refine ⟨fun B hb => firstBudget B (shape.1 B hb),?_⟩
  intro first rest eq B hb
  have simple := (List.pairwise_cons.mp (eq ▸ shape.2)).1 B hb
  cases B with
  | nil => simp [groupRecipeFormula,Formula.leaves]
  | cons e tail =>
    have tailEmpty : tail = [] := by
      have len := simple.1
      simp only [List.length_cons] at len
      exact List.length_eq_zero_iff.mp (by omega)
    subst tail
    have bound := simple.2 e (by simp)
    simpa only [groupRecipeFormula,recipeFormula,bound.2] using bound.1

private theorem valid_trim_recipe_group {N : ℕ} (m d h : ℕ)
    (range : 1 ≤ h ∧ h ≤ N+1) (B : List (RankedEntryRecipe N))
    (valid : ∀ e ∈ B, (recipeFormula e).Valid m) :
    ∀ e ∈ trimRecipeGroup d h B, (recipeFormula e).Valid m := by
  have dropped : ∀ e ∈ B.drop d, (recipeFormula e).Valid m :=
    fun e he => valid e ((List.drop_sublist d B).subset he)
  unfold trimRecipeGroup
  cases eq : B.drop d with
  | nil => simp [eq,List.modifyHead]
  | cons first rest =>
    intro e he
    simp only [eq,List.modifyHead,List.mem_cons] at he
    rcases he with rfl | he
    · exact restrictRecipe_valid m h first (dropped first (by simp [eq])) range
    · exact dropped e (by simp [eq,he])

theorem grouped_recipe_valid_along_updates {N : ℕ} (m : ℕ)
    (initial groups : List (List (RankedEntryRecipe N)))
    (initialValid : ∀ B ∈ initial, ∀ e ∈ B, (recipeFormula e).Valid m)
    (path : Relation.ReflTransGen (GroupedRecipeStep m) initial groups) :
    ∀ B ∈ groups, ∀ e ∈ B, (recipeFormula e).Valid m := by
  induction path with
  | refl => exact initialValid
  | @tail a b path step ih =>
    obtain ⟨i,d,h,fresh,keepEntry,keepGroup,range,freshValid,_,rfl⟩ := step
    have dropValid : ∀ B ∈ a.drop i, ∀ e ∈ B, (recipeFormula e).Valid m :=
      fun B hb e he => ih B ((List.drop_sublist i a).subset hb) e he
    have trimmed : ∀ B ∈ (a.drop i).modifyHead (trimRecipeGroup d h),
        ∀ e ∈ B, (recipeFormula e).Valid m := by
      cases eq : a.drop i with
      | nil => simp [eq,List.modifyHead]
      | cons first rest =>
        intro B hb
        simp only [eq,List.modifyHead,List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact valid_trim_recipe_group m d h range first (dropValid first (by simp [eq]))
        · exact dropValid B (by simp [eq,hb])
    intro B hb e he
    rcases List.mem_append.mp (List.mem_filter.mp hb).1 with existing | freshBlock
    · obtain ⟨C,hc,rfl⟩ := List.mem_map.mp existing
      exact trimmed C hc e (List.mem_filter.mp he).1
    · obtain rfl := List.mem_singleton.mp freshBlock
      obtain rfl := List.mem_singleton.mp he
      exact freshValid

private theorem group_formula_valid {N : ℕ} (m : ℕ) (B : List (RankedEntryRecipe N))
    (valid : ∀ e ∈ B, (recipeFormula e).Valid m) : (groupRecipeFormula B).Valid m := by
  induction B with
  | nil => trivial
  | cons e rest ih =>
    cases rest with
    | nil => exact valid e (by simp)
    | cons f tail =>
      exact ⟨valid e (by simp),ih (fun g hg => valid g (by simp [hg]))⟩

theorem grouped_recipe_family_witnesses {N : ℕ} (m : ℕ)
    (p : Fin N → Fin N → Prop) [DecidableRel p] (rank : Fin N → ℕ)
    (initial groups : List (List (RankedEntryRecipe N)))
    (initialShape : GroupedRecipeShape m initial)
    (initialValid : ∀ B ∈ initial, ∀ e ∈ B, (recipeFormula e).Valid m)
    (path : Relation.ReflTransGen (GroupedRecipeStep m) initial groups) :
    (∀ B ∈ groups, (groupRecipeFormula B).eval p rank ∈ family p rank m (m+4)) ∧
    ∀ first rest, groups = first :: rest → ∀ B ∈ rest,
      (groupRecipeFormula B).eval p rank ∈ family p rank m 2 := by
  classical
  have bounds := grouped_recipe_leaf_budgets m initial groups initialShape path
  have valid := grouped_recipe_valid_along_updates m initial groups initialValid path
  constructor
  · intro B hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,groupRecipeFormula B,
      group_formula_valid m B (valid B hb),bounds.1 B hb,rfl⟩
  · intro first rest eq B hb
    have member : B ∈ groups := eq.symm ▸ List.mem_cons_of_mem first hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,groupRecipeFormula B,
      group_formula_valid m B (valid B member),bounds.2 first rest eq B hb,rfl⟩

theorem group_recipe_exact_union {N : ℕ} (p : Fin N → Fin N → Prop) [DecidableRel p]
    (rank : Fin N → ℕ) (B : List (RankedEntryRecipe N)) :
    (groupRecipeFormula B).eval p rank =
      (B.map fun e => (recipeFormula e).eval p rank).foldr (· ∪ ·) ∅ := by
  induction B with
  | nil => rfl
  | cons e rest ih =>
    cases rest with
    | nil => simp [groupRecipeFormula,Formula.eval]
    | cons f tail =>
      simpa only [groupRecipeFormula,Formula.eval,List.map_cons,List.foldr_cons] using
        congrArg ((recipeFormula e).eval p rank ∪ ·) ih

private theorem fold_union_with_head {N : ℕ} (entries : List (Finset (Fin N))) (head : Finset (Fin N)) :
    entries.foldl (· ∪ ·) head = head ∪ entries.foldr (· ∪ ·) ∅ := by
  induction entries generalizing head with
  | nil => simp
  | cons A rest ih => simpa [List.foldl_cons,Finset.union_assoc] using ih (head ∪ A)

private theorem grouped_union_flatten {N : ℕ} (p : Fin N → Fin N → Prop) [DecidableRel p]
    (rank : Fin N → ℕ) (groups : List (List (RankedEntryRecipe N))) :
    (groups.map fun B => (groupRecipeFormula B).eval p rank).foldr (· ∪ ·) ∅ =
      (groups.flatten.map fun e => (recipeFormula e).eval p rank).foldr (· ∪ ·) ∅ := by
  induction groups with
  | nil => rfl
  | cons B rest ih =>
    simp only [List.map_cons,List.foldr_cons,List.flatten_cons,List.map_append,List.foldr_append]
    rw [group_recipe_exact_union,← ih]
    have shift (l : List (Finset (Fin N))) (endSet : Finset (Fin N)) :
        l.foldr (· ∪ ·) endSet = l.foldr (· ∪ ·) ∅ ∪ endSet := by
      induction l with
      | nil => simp
      | cons A tail induction => simp [induction,Finset.union_assoc]
    exact (shift _ _).symm

theorem exact_grouped_qualifier_witness {N : ℕ} (m : ℕ)
    (p : Fin N → Fin N → Prop) [DecidableRel p] (rank : Fin N → ℕ)
    (initial groups : List (List (RankedEntryRecipe N)))
    (initialShape : GroupedRecipeShape m initial)
    (initialValid : ∀ B ∈ initial, ∀ e ∈ B, (recipeFormula e).Valid m)
    (path : Relation.ReflTransGen (GroupedRecipeStep m) initial groups)
    (charged : ℕ → Prop) (one : charged 1) (charge : charged groups.length) :
    ∃ head ∈ family p rank m (m+4), ∃ tail : List (Finset (Fin N)),
      charged (tail.length+1) ∧ (∀ A ∈ tail, A ∈ family p rank m 2) ∧
      (groups.flatten.map fun e => (recipeFormula e).eval p rank).foldr (· ∪ ·) ∅ =
        tail.foldl (· ∪ ·) head := by
  classical
  have witnesses := grouped_recipe_family_witnesses m p rank initial groups initialShape initialValid path
  cases groups with
  | nil =>
    refine ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Formula.atom .empty,trivial,?_,rfl⟩,
      [],one,by simp,rfl⟩
    simp [Formula.leaves]
  | cons first rest =>
    let head := (groupRecipeFormula first).eval p rank
    let tail := rest.map fun B => (groupRecipeFormula B).eval p rank
    refine ⟨head,witnesses.1 first (by simp),tail,?_,?_,?_⟩
    · simpa [tail] using charge
    · intro A ha
      obtain ⟨B,hb,rfl⟩ := List.mem_map.mp ha
      exact witnesses.2 first rest rfl B hb
    · rw [← grouped_union_flatten]
      simpa only [head,tail,List.map_cons,List.foldr_cons] using
        (fold_union_with_head tail head).symm

private theorem recipe_union_cost {N} (p : Fin N → Fin N → Prop) [DecidableRel p] (r : Fin N → ℕ) (m i j : ℕ) (l : List (Finset (Fin N))) (A : Finset (Fin N))
    (ha : A ∈ family p r m i) (hl : ∀ B ∈ l, B ∈ family p r m j) :
    l.foldl (· ∪ ·) A ∈ family p r m (i+l.length*j) := by
  induction l generalizing i A with
  | nil => simpa using ha
  | cons b l ih =>
    have hb := hl b (by simp)
    have h : A ∪ b ∈ family p r m (i+j) := by
      simp only [family,Finset.mem_filter,Finset.mem_univ,true_and] at ha hb ⊢
      obtain ⟨f,hf,lf,rfl⟩ := ha; obtain ⟨g,hg,lg,rfl⟩ := hb
      exact ⟨.union f g,⟨hf,hg⟩,Nat.add_le_add lf lg,rfl⟩
    simpa [Nat.add_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (i+j) _ h (fun B hB => hl B (by simp [hB]))

theorem exact_recipe_union_budget {N : ℕ} (m : ℕ) (hm : 3 ≤ m)
    (p : Fin N → Fin N → Prop) [DecidableRel p] (rank : Fin N → ℕ)
    (initial groups : List (List (RankedEntryRecipe N)))
    (initialShape : GroupedRecipeShape m initial)
    (initialValid : ∀ B ∈ initial, ∀ e ∈ B, (recipeFormula e).Valid m)
    (path : Relation.ReflTransGen (GroupedRecipeStep m) initial groups)
    (count : groups.length ≤ m-1) :
    (groups.flatten.map fun e => (recipeFormula e).eval p rank).foldr (· ∪ ·) ∅ ∈
      family p rank m (3*m) := by
  obtain ⟨head,headFamily,tail,tailBound,tailFamily,exactUnion⟩ :=
    exact_grouped_qualifier_witness m p rank initial groups initialShape initialValid path
      (fun g => g ≤ m-1) (by omega) count
  rw [exactUnion]
  have cost := recipe_union_cost p rank m (m+4) 2 tail head headFamily tailFamily
  simp only [family,Finset.mem_filter,Finset.mem_univ,true_and] at cost ⊢
  obtain ⟨φ,valid,budget,exactFormula⟩ := cost
  exact ⟨φ,valid,budget.trans (by omega),exactFormula⟩

private theorem suffix_blocks_refine {N : ℕ} (p : Fin N → Fin N → Prop)
    (old : List (List (Finset (Fin N)))) (i : ℕ)
    (f g : List (Finset (Fin N)) → List (Finset (Fin N)))
    (hi : i ≤ old.length)
    (fLen : ∀ B, (f B).length ≤ B.length)
    (gLen : ∀ B, (g B).length ≤ B.length)
    (fSub : ∀ B, entryUnion (f B) ⊆ entryUnion B)
    (gSub : ∀ B, entryUnion (g B) ⊆ entryUnion B)
    (gUp : ∀ B ∈ old, BirthGroupUpset p (entryUnion (g B)))
    (gfUp : ∀ B ∈ old, BirthGroupUpset p (entryUnion (g (f B)))) :
    List.Forall₂ (fun B A => B.length ≤ A.length ∧ entryUnion B ⊆ entryUnion A ∧
      BirthGroupUpset p (entryUnion B))
      (List.replicate i [] ++ ((old.drop i).modifyHead f).map g) old := by
  have same (blocks : List (List (Finset (Fin N))))
      (ups : ∀ B ∈ blocks, BirthGroupUpset p (entryUnion (g B))) :
      List.Forall₂ (fun B A => B.length ≤ A.length ∧ entryUnion B ⊆ entryUnion A ∧
        BirthGroupUpset p (entryUnion B)) (blocks.map g) blocks := by
    induction blocks with
    | nil => exact List.Forall₂.nil
    | cons B bs ih =>
      exact List.Forall₂.cons ⟨gLen B,gSub B,ups B (by simp)⟩
        (ih (fun C hc => ups C (by simp [hc])))
  induction old generalizing i with
  | nil =>
    have eq : i = 0 := by simpa using hi
    subst i
    exact List.Forall₂.nil
  | cons B bs ih =>
    cases i with
    | zero =>
      simp only [List.replicate_zero,List.nil_append,List.drop_zero,List.modifyHead,List.map_cons]
      exact List.Forall₂.cons ⟨(gLen _).trans (fLen B),
        (gSub _).trans (fSub B),gfUp B (by simp)⟩ (same bs (fun C hc => gUp C (by simp [hc])))
    | succ i =>
      simp only [List.replicate_succ,List.cons_append,List.drop_succ_cons]
      exact List.Forall₂.cons ⟨by simp,by simp [entryUnion],by simp [BirthGroupUpset,entryUnion]⟩
        (ih i (by simpa using hi) (fun C hc => gUp C (by simp [hc]))
          (fun C hc => gfUp C (by simp [hc])))

theorem grouped_step_of_suffix {N : ℕ} (p : Fin N → Fin N → Prop)
    (W V P J : Finset (Fin N)) (old : List (List (Finset (Fin N)))) (i : ℕ)
    (f g : List (Finset (Fin N)) → List (Finset (Fin N)))
    (hi : i ≤ old.length) (inside : V ⊆ W)
    (fLen : ∀ B, (f B).length ≤ B.length)
    (gLen : ∀ B, (g B).length ≤ B.length)
    (fSub : ∀ B, entryUnion (f B) ⊆ entryUnion B)
    (gSub : ∀ B, entryUnion (g B) ⊆ entryUnion B)
    (gUp : ∀ B ∈ old, BirthGroupUpset p (entryUnion (g B)))
    (gfUp : ∀ B ∈ old, BirthGroupUpset p (entryUnion (g (f B))))
    (cover : ∀ B ∈ old, entryUnion B ∩ W ⊆ P)
    (fresh : Disjoint J P) (up : BirthGroupUpset p J) :
    GroupedBirthStep p (W,old)
      (V,pruneEntryGroups V ((((old.drop i).modifyHead f).map g) ++ [[J]])) := by
  classical
  let retained := List.replicate i [] ++ ((old.drop i).modifyHead f).map g
  have step := GroupedBirthStep.carry W V P J old retained inside
    (suffix_blocks_refine p old i f g hi fLen gLen fSub gSub gUp gfUp) cover fresh up
  have equality : pruneEntryGroups V (retained ++ [[J]]) =
      pruneEntryGroups V ((((old.drop i).modifyHead f).map g) ++ [[J]]) := by
    simp [retained,pruneEntryGroups,List.filter_append,List.append_assoc,entryUnion]
  simpa only [equality] using step

private theorem union_member {N : ℕ} (B : List (Finset (Fin N))) (x : Fin N) :
    x ∈ entryUnion B ↔ ∃ A ∈ B, x ∈ A := by
  induction B with
  | nil => simp [entryUnion]
  | cons A B ih => simpa [entryUnion] using
      (show (x ∈ A ∨ x ∈ entryUnion B) ↔ x ∈ A ∨ ∃ C ∈ B, x ∈ C from or_congr Iff.rfl ih)

private theorem union_up {N : ℕ} {p : Fin N → Fin N → Prop}
    {B : List (Finset (Fin N))} (ups : ∀ A ∈ B, BirthGroupUpset p A) :
    BirthGroupUpset p (entryUnion B) := by
  intro x hx y hxy
  obtain ⟨A,ha,hx⟩ := (union_member B x).mp hx
  exact (union_member B y).mpr ⟨A,ha,ups A ha x hx y hxy⟩

private theorem trim_member {N : ℕ} (B : List (Finset (Fin N))) (d : ℕ)
    (R A : Finset (Fin N)) (ha : A ∈ trimEntryBlock d R B) :
    ∃ C ∈ B, A ⊆ C ∧ (A = C ∨ A = C ∩ R) := by
  unfold trimEntryBlock at ha
  have sub : (B.drop d).Sublist B := List.drop_sublist d B
  cases eq : B.drop d with
  | nil => simp [eq,List.modifyHead] at ha
  | cons C tail =>
    simp only [eq,List.modifyHead,List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact ⟨C,sub.subset (by simp [eq]),Finset.inter_subset_left,Or.inr rfl⟩
    · exact ⟨A,sub.subset (by simp [eq,ha]),Finset.Subset.refl _,Or.inl rfl⟩

theorem concrete_block_operations {N : ℕ} (p : Fin N → Fin N → Prop)
    (R V : Finset (Fin N)) (d : ℕ) (Rup : BirthGroupUpset p R) :
    (∀ B : List (Finset (Fin N)), (trimEntryBlock d R B).length ≤ B.length ∧
      entryUnion (trimEntryBlock d R B) ⊆ entryUnion B) ∧
    (∀ B : List (Finset (Fin N)), (pruneEntryBlock V B).length ≤ B.length ∧
      entryUnion (pruneEntryBlock V B) ⊆ entryUnion B) ∧
    ∀ B : List (Finset (Fin N)), (∀ A ∈ B, BirthGroupUpset p A) →
      BirthGroupUpset p (entryUnion (pruneEntryBlock V B)) ∧
      BirthGroupUpset p (entryUnion (pruneEntryBlock V (trimEntryBlock d R B))) := by
  classical
  have trimUp (B : List (Finset (Fin N))) (ups : ∀ A ∈ B, BirthGroupUpset p A) :
      ∀ A ∈ trimEntryBlock d R B, BirthGroupUpset p A := by
    intro A ha x hx y hxy
    obtain ⟨C,hc,_,same | same⟩ := trim_member B d R A ha
    · subst A
      exact ups C hc x hx y hxy
    · subst A
      obtain ⟨xc,xr⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_inter.mpr ⟨ups C hc x xc y hxy,Rup x xr y hxy⟩
  refine ⟨?_,?_,?_⟩
  · intro B
    constructor
    · simpa [trimEntryBlock] using (List.length_drop_le B d)
    · intro x hx
      obtain ⟨A,ha,hx⟩ := (union_member _ x).mp hx
      obtain ⟨C,hc,sub,_⟩ := trim_member B d R A ha
      exact (union_member B x).mpr ⟨C,hc,sub hx⟩
  · intro B
    refine ⟨List.length_filter_le _ _,?_⟩
    intro x hx
    obtain ⟨A,ha,hx⟩ := (union_member _ x).mp hx
    exact (union_member B x).mpr ⟨A,(List.mem_filter.mp ha).1,hx⟩
  · intro B ups
    constructor
    · exact union_up (fun A ha => ups A (List.mem_filter.mp ha).1)
    · exact union_up (fun A ha => trimUp B ups A (List.mem_filter.mp ha).1)

theorem grouped_concrete_carry_step {N : ℕ} (p : Fin N → Fin N → Prop)
    (W V P J R : Finset (Fin N)) (old : List (List (Finset (Fin N))))
    (i d : ℕ) (hi : i ≤ old.length) (inside : V ⊆ W)
    (Rup : BirthGroupUpset p R)
    (oldUp : ∀ B ∈ old, ∀ A ∈ B, BirthGroupUpset p A)
    (cover : ∀ B ∈ old, entryUnion B ∩ W ⊆ P)
    (fresh : Disjoint J P) (up : BirthGroupUpset p J) :
    GroupedBirthStep p (W,old)
      (V,pruneEntryGroups V
        ((((old.drop i).modifyHead (trimEntryBlock d R)).map (pruneEntryBlock V)) ++ [[J]])) := by
  have ops := concrete_block_operations p R V d Rup
  exact grouped_step_of_suffix p W V P J old i (trimEntryBlock d R)
    (pruneEntryBlock V) hi inside
    (fun B => (ops.1 B).1) (fun B => (ops.2.1 B).1)
    (fun B => (ops.1 B).2) (fun B => (ops.2.1 B).2)
    (fun B hb => (ops.2.2 B (oldUp B hb)).1)
    (fun B hb => (ops.2.2 B (oldUp B hb)).2) cover fresh up

private theorem map_head_compatible {α β : Type*} (f : α → β) (g : α → α) (h : β → β)
    (compatible : ∀ a, f (g a) = h (f a)) (l : List α) :
    (l.modifyHead g).map f = (l.map f).modifyHead h := by
  cases l with
  | nil => rfl
  | cons a rest => simp only [List.modifyHead,List.map_cons,compatible]

private theorem block_trim_exact {N : ℕ} (p : Fin N → Fin N → Prop) [DecidableRel p]
    (rank : Fin N → ℕ) (d h : ℕ) (B : List (RankedEntryRecipe N)) :
    recipeBlockSets p rank (trimRecipeGroup d h B) =
      trimEntryBlock d (Atom.rankSuffixSet rank h) (recipeBlockSets p rank B) := by
  unfold recipeBlockSets trimRecipeGroup trimEntryBlock
  rw [map_head_compatible (fun e => (recipeFormula e).eval p rank) (restrictRecipe h)
    (fun A => A ∩ Atom.rankSuffixSet rank h) (fun e => restrictRecipe_exact p rank e h)]
  rw [List.map_drop]

private theorem block_prune_exact {N : ℕ} (p : Fin N → Fin N → Prop) [DecidableRel p]
    (rank : Fin N → ℕ) (V : Finset (Fin N)) (B : List (RankedEntryRecipe N)) :
    recipeBlockSets p rank (B.filter fun e => decide (((recipeFormula e).eval p rank ∩ V).Nonempty)) =
      pruneEntryBlock V (recipeBlockSets p rank B) := by
  simpa only [recipeBlockSets,pruneEntryBlock,Function.comp_def] using
    (List.filter_map (f := fun e : RankedEntryRecipe N => (recipeFormula e).eval p rank)
      (p := fun A : Finset (Fin N) => decide ((A ∩ V).Nonempty)) (l := B)).symm

theorem concrete_recipe_update_exact {N : ℕ} (p : Fin N → Fin N → Prop) [DecidableRel p]
    (rank : Fin N → ℕ) (V : Finset (Fin N)) (old : List (List (RankedEntryRecipe N)))
    (i d h : ℕ) (fresh : Formula N) :
    (concreteRecipeUpdate p rank V old i d h fresh).map (recipeBlockSets p rank) =
      pruneEntryGroups V (((((old.map (recipeBlockSets p rank)).drop i).modifyHead
        (trimEntryBlock d (Atom.rankSuffixSet rank h))).map (pruneEntryBlock V)) ++ [[fresh.eval p rank]]) := by
  classical
  let E := recipeBlockSets p rank
  let trimmed := (old.drop i).modifyHead (trimRecipeGroup d h)
  let pruned := trimmed.map (fun B => B.filter fun e =>
    decide (((recipeFormula e).eval p rank ∩ V).Nonempty))
  have groupFilter (l : List (List (RankedEntryRecipe N))) :
      (l.filter (fun B => decide ((entryUnion (E B) ∩ V).Nonempty))).map E =
      pruneEntryGroups V (l.map E) := by
    simpa only [pruneEntryGroups,Function.comp_def] using
      (List.filter_map (f := E)
        (p := fun B : List (Finset (Fin N)) => decide ((entryUnion B ∩ V).Nonempty))
        (l := l)).symm
  have trimExact : trimmed.map E = ((old.map E).drop i).modifyHead
      (trimEntryBlock d (Atom.rankSuffixSet rank h)) := by
    dsimp only [trimmed]
    rw [map_head_compatible E (trimRecipeGroup d h)
      (trimEntryBlock d (Atom.rankSuffixSet rank h)) (fun B => block_trim_exact p rank d h B)]
    rw [List.map_drop]
  have pruneExact : pruned.map E = (trimmed.map E).map (pruneEntryBlock V) := by
    simp only [pruned,List.map_map]
    apply List.map_congr_left
    intro B _
    exact block_prune_exact p rank V B
  change ((pruned ++ [[(fresh,none)]]).filter
    (fun B => decide ((entryUnion (E B) ∩ V).Nonempty))).map E = _
  rw [groupFilter,List.map_append,pruneExact,trimExact]
  rfl

theorem concrete_recipe_update_both_steps {N : ℕ} (m : ℕ)
    (p : Fin N → Fin N → Prop) [DecidableRel p] (rank : Fin N → ℕ)
    (W V P : Finset (Fin N)) (old : List (List (RankedEntryRecipe N))) (i d h : ℕ)
    (fresh : Formula N) (range : 1 ≤ h ∧ h ≤ N+1) (valid : fresh.Valid m)
    (small : fresh.leaves ≤ 2) (inside : V ⊆ W) (hi : i ≤ old.length)
    (rankUp : BirthGroupUpset p (Atom.rankSuffixSet rank h))
    (oldUp : ∀ B ∈ old, ∀ e ∈ B, BirthGroupUpset p ((recipeFormula e).eval p rank))
    (cover : ∀ B ∈ old, entryUnion (recipeBlockSets p rank B) ∩ W ⊆ P)
    (apart : Disjoint (fresh.eval p rank) P) (freshUp : BirthGroupUpset p (fresh.eval p rank)) :
    GroupedRecipeStep m old (concreteRecipeUpdate p rank V old i d h fresh) ∧
    GroupedBirthStep p (W,old.map (recipeBlockSets p rank))
      (V,(concreteRecipeUpdate p rank V old i d h fresh).map (recipeBlockSets p rank)) := by
  classical
  refine ⟨⟨i,d,h,fresh,_,_,range,valid,small,rfl⟩,?_⟩
  rw [concrete_recipe_update_exact]
  apply grouped_concrete_carry_step p W V P (fresh.eval p rank)
    (Atom.rankSuffixSet rank h) (old.map (recipeBlockSets p rank)) i d
    (by simpa using hi) inside rankUp
  · intro B hb A ha
    obtain ⟨C,hc,rfl⟩ := List.mem_map.mp hb
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    exact oldUp C hc e he
  · intro B hb
    obtain ⟨C,hc,rfl⟩ := List.mem_map.mp hb
    exact cover C hc
  · exact apart
  · exact freshUp

theorem grouped_step_endpoint_bounds {N : ℕ} (p : Fin N → Fin N → Prop)
    (W₀ J₀ W V L Z : Finset (Fin N)) (rootUp : BirthGroupUpset p J₀)
    (groups next : List (List (Finset (Fin N))))
    (path : Relation.ReflTransGen (GroupedBirthStep p)
      (W₀,pruneEntryGroups W₀ [[J₀]]) (W,groups))
    (step : GroupedBirthStep p (W,groups) (V,next))
    (m : ℕ) (hm : 3 ≤ m) (domain : Z ⊆ W) (size : Z.card = m)
    (high : ∀ B ∈ next, ∀ x ∈ entryUnion B ∩ V, x ∉ L)
    (reach : ∀ x ∈ V \ L, ∃ y ∈ Z, p x y)
    (spare : ∃ e ∈ Z, ∀ x ∈ W \ L, ¬p x e) :
    next.length ≤ m-1 ∧ next.flatten.length ≤ m := by
  classical
  cases step with
  | switch W V old pair inside pairSize up =>
    by_cases hit : (entryUnion pair ∩ V).Nonempty
    · simp [pruneEntryGroups,hit]
      constructor <;> omega
    · simp [pruneEntryGroups,hit]
  | carry W V P J old retained inside refines cover fresh up =>
    have allHigh : ∀ B ∈ retained ++ [[J]], ∀ x ∈ entryUnion B ∩ V, x ∉ L := by
      intro B hb x hx
      have kept : B ∈ pruneEntryGroups V (retained ++ [[J]]) :=
        List.mem_filter.mpr ⟨hb,decide_eq_true ⟨x,hx⟩⟩
      exact high B kept x hx
    have result := grouped_strict_child_bounds p W₀ J₀ W V L Z P J rootUp _ retained
      path refines inside cover fresh up m (by omega) domain size allHigh reach spare
    exact result.2

private theorem coherent_step_projections {N : ℕ} (m : ℕ)
    (p : Fin N → Fin N → Prop) [DecidableRel p] (rank : Fin N → ℕ)
    {a b : Finset (Fin N) × List (List (RankedEntryRecipe N))}
    (step : CoherentRecipeStep m p rank a b) :
    GroupedRecipeStep m a.2 b.2 ∧ GroupedBirthStep p
      (a.1,a.2.map (recipeBlockSets p rank)) (b.1,b.2.map (recipeBlockSets p rank)) := by
  obtain ⟨P,i,d,h,fresh,range,valid,small,inside,hi,rankUp,oldUp,cover,apart,freshUp,eq⟩ := step
  simpa only [eq] using concrete_recipe_update_both_steps m p rank a.1 b.1 P a.2 i d h fresh
    range valid small inside hi rankUp oldUp cover apart freshUp

theorem coherent_recipe_traces {N : ℕ} (m : ℕ)
    (p : Fin N → Fin N → Prop) [DecidableRel p] (rank : Fin N → ℕ)
    (W₀ J₀ : Finset (Fin N))
    (initial current : Finset (Fin N) × List (List (RankedEntryRecipe N)))
    (initialSemantic : Relation.ReflTransGen (GroupedBirthStep p)
      (W₀,pruneEntryGroups W₀ [[J₀]]) (initial.1,initial.2.map (recipeBlockSets p rank)))
    (path : Relation.ReflTransGen (CoherentRecipeStep m p rank) initial current) :
    Relation.ReflTransGen (GroupedRecipeStep m) initial.2 current.2 ∧
    Relation.ReflTransGen (GroupedBirthStep p)
      (W₀,pruneEntryGroups W₀ [[J₀]]) (current.1,current.2.map (recipeBlockSets p rank)) := by
  induction path with
  | refl => exact ⟨Relation.ReflTransGen.refl,initialSemantic⟩
  | tail path step ih =>
    have projections := coherent_step_projections m p rank step
    exact ⟨ih.1.tail projections.1,ih.2.tail projections.2⟩

end FixedMachinePrec

open FixedMachinePrec

theorem solution {N : ℕ} (m : ℕ) (hm : 3 ≤ m)
    (p : Fin N → Fin N → Prop) [DecidableRel p] (rank : Fin N → ℕ)
    (W₀ J₀ L Z : Finset (Fin N)) (rootUp : BirthGroupUpset p J₀)
    (initial current next : Finset (Fin N) × List (List (RankedEntryRecipe N)))
    (initialShape : GroupedRecipeShape m initial.2)
    (initialValid : ∀ B ∈ initial.2, ∀ e ∈ B, (recipeFormula e).Valid m)
    (initialSemantic : Relation.ReflTransGen (GroupedBirthStep p)
      (W₀,pruneEntryGroups W₀ [[J₀]]) (initial.1,initial.2.map (recipeBlockSets p rank)))
    (path : Relation.ReflTransGen (CoherentRecipeStep m p rank) initial current)
    (step : CoherentRecipeStep m p rank current next)
    (domain : Z ⊆ current.1) (size : Z.card = m)
    (high : ∀ B ∈ next.2, ∀ x ∈ entryUnion (recipeBlockSets p rank B) ∩ next.1, x ∉ L)
    (reach : ∀ x ∈ next.1 \ L, ∃ y ∈ Z, p x y)
    (spare : ∃ e ∈ Z, ∀ x ∈ current.1 \ L, ¬p x e) :
    next.2.length ≤ m-1 ∧ next.2.flatten.length ≤ m ∧
    (next.2.flatten.map fun e => (recipeFormula e).eval p rank).foldr (· ∪ ·) ∅ ∈
      family p rank m (3*m) := by
  have traces := coherent_recipe_traces m p rank W₀ J₀ initial current initialSemantic path
  have projections := coherent_step_projections m p rank step
  have allHigh : ∀ B ∈ next.2.map (recipeBlockSets p rank),
      ∀ x ∈ entryUnion B ∩ next.1, x ∉ L := by
    intro B hb x hx
    obtain ⟨C,hc,rfl⟩ := List.mem_map.mp hb
    exact high C hc x hx
  have counts := grouped_step_endpoint_bounds p W₀ J₀ current.1 next.1 L Z rootUp
    (current.2.map (recipeBlockSets p rank)) (next.2.map (recipeBlockSets p rank))
    traces.2 projections.2 m hm domain size allHigh reach spare
  have count : next.2.length ≤ m-1 := by simpa only [List.length_map] using counts.1
  have entries : next.2.flatten.length ≤ m := by
    simpa [recipeBlockSets,List.length_flatten,List.map_map,Function.comp_def] using counts.2
  exact ⟨count,entries,exact_recipe_union_budget m hm p rank initial.2 next.2
    initialShape initialValid (traces.1.tail projections.1) count⟩
