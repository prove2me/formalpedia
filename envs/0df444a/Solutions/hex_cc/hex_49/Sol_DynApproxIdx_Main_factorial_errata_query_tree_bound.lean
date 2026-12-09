-- Prove2me | solution 1 for DynApproxIdx.Main.factorial_errata_query_tree_bound
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T16:45:36.561806+00:00
-- url     : https://prove2.me/submissions/220962d7-cc2e-48a7-8f84-0f4692e66bc2

import Definitions.hex_6e.hex_89.Def_DynApproxIdx_Main_ErrataQueryWork
import Theorems.hex_d3.hex_76.Thm_DynApproxIdx_Main_amortize_batched_errata_queries
import Theorems.hex_61.hex_89.Thm_DynApproxIdx_Main_batched_errata_light_call_halving
import Theorems.hex_c9.hex_a9.Thm_DynApproxIdx_Main_factorial_errata_rank_recurrence
open DynApproxIdx.Main ErrataDivergence BatchedErrata ErrataBuckets ErrataSpine ErrataQueryWork ErrataRankCharge ErrataRankBudget
open ErrataQueries SubstitutionErrata

private theorem reserve_mono (F : ℕ → ℕ) : Monotone (reserve F) :=
  fun _ _ hab => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) (by simp)

private def potential (F : ℕ → ℕ) (j : ℕ) :=
  let G := fun i => F (i+2)
  13*(reserve G j + reserve G (j+1))

private theorem run_empty (mode : Bool) (lower : Word → List Entry → ℕ) (f : ℕ) (p : Word) :
    jobsLayer mode lower f p []=1 := by
  cases f with
  | zero => rfl
  | succ f =>
    have em (r : Word) : requestsFor mode r p []=[] := by
      cases mode <;> simp [requestsFor,batch,requests,splitAt,bins,gather,ErrataBuckets.weights,WeightedGroups.mass,WeightedGroups.build,WeightedGroups.split,GroupRouting.route,payloads]
    simp [jobsLayer,em]

private def evaluate (lower recur : Word → List Entry → ℕ) : Call → ℕ
  | .all _ => 1
  | .less p xs => lower p xs
  | .same p xs => recur p xs
private theorem dispatch_sum (lower recur : Word → List Entry → ℕ) (F : ℕ → ℕ)
    (pos : ∀ i,1≤F i) (sub : ∀ p xs,lower p xs≤F (rank xs.length)) (cs : List Call) :
    (cs.map (evaluate lower recur)).sum ≤ work F cs+
      ((cs.filterMap continuing).map fun z => recur z.1 z.2).sum := by
  induction cs with
  | nil => simp [work]
  | cons c cs ih =>
    unfold work at ih ⊢
    cases c with
    | all xs =>
      simp only [List.map_cons,List.sum_cons,List.filterMap_cons,continuing,evaluate,score]
      have := pos (rank xs.length);omega
    | less p xs =>
      simp only [List.map_cons,List.sum_cons,List.filterMap_cons,continuing,evaluate,score]
      have := sub p xs;omega
    | same p xs =>
      simp only [List.map_cons,List.sum_cons,List.filterMap_cons,continuing,evaluate,score]
      omega

private theorem complete_layer (mode : Bool) (lower : Word → List Entry → ℕ)
    (F : ℕ → ℕ) (mon : Monotone F) (pos : ∀ i,1≤F i)
    (sub : ∀ p xs, lower p xs ≤ F (rank xs.length)) (f : ℕ) (p : Word) (xs : List Entry) :
    jobsLayer mode lower f p xs ≤ 1+potential F (rank xs.length) := by
  induction f generalizing p xs with
  | zero => simp [jobsLayer]
  | succ f ih =>
    let r := MajorityReference.heavy (xs.map Prod.snd)
    let cs := requestsFor mode r p xs
    let recur := jobsLayer mode lower f
    let W := rank xs.length
    let G := fun i => F (i+2)
    have ⟨single,pop,cost,eq⟩ := amortize_batched_errata_queries mode F mon r p xs
    change (cs.filterMap continuing).length ≤ 1 at single
    change work F cs ≤ 12*(reserve G (W+1)-reserve G (rank (childSize cs))) at cost
    have parts := dispatch_sum lower recur F pos sub cs
    change 1+(cs.map (evaluate lower recur)).sum ≤ _
    cases hc : cs.filterMap continuing with
    | nil =>
      have d0 : childSize cs=0 := by simp [childSize,hc]
      rw [hc] at parts
      simp only [List.map_nil,List.sum_nil,Nat.add_zero] at parts
      rw [d0] at cost
      change _ ≤ 1+13*(reserve G W+reserve G (W+1))
      omega
    | cons z zs =>
      rw [hc,List.length_cons] at single
      obtain rfl : zs=[] := List.length_eq_zero_iff.mp (by omega)
      rcases z with ⟨q,ys⟩
      have ds : childSize cs=ys.length := by simp [childSize,hc]
      rw [ds] at cost
      rw [hc] at parts
      simp only [List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,Nat.add_zero] at parts
      have mem : Call.same q ys∈batch r p xs := by
        have me : (q,ys)∈(batch r p xs).filterMap continuing := by rw [←eq];change _∈cs.filterMap continuing;rw [hc];simp
        obtain ⟨c,mc,rr⟩ := List.mem_filterMap.mp me
        cases c <;> simp [continuing] at rr
        obtain ⟨rfl,rfl⟩ := rr;exact mc
      have half := (batched_errata_light_call_halving p xs q ys mem).2.1
      by_cases ze : ys=[]
      · subst ys
        have emp : recur q []=1 := run_empty .. 
        rw [emp] at parts
        have plus : 1 ≤ reserve G (W+1) := by
          have a := pos (W+2)
          rw [show reserve G (W+1)=reserve G W+G W from Finset.sum_range_succ ..]
          exact a.trans (Nat.le_add_left _ _)
        change _ ≤ 1+13*(reserve G W+reserve G (W+1))
        omega
      · let S := rank ys.length
        have strict : S<W := by
          have ym := Nat.log_mono_right (show ys.length*2 ≤ xs.length by omega) (b:=2)
          rw [Nat.log_mul_base (by decide : 1<2) (List.length_pos_iff.mpr ze).ne'] at ym
          exact ym
        have monot := reserve_mono G strict
        change reserve G (S+1) ≤ reserve G W at monot
        have left : 1 ≤ G S := pos _
        have parent : reserve G (S+1)=reserve G S+G S := Finset.sum_range_succ ..
        have total : recur q ys ≤ 1+13*(reserve G S+reserve G (S+1)) := ih q ys
        have extra := reserve_mono G (show S+1≤W+1 by omega)
        change work F cs ≤ 12*(reserve G (W+1)-reserve G S) at cost
        change _ ≤ 1+13*(reserve G W+reserve G (W+1))
        omega

private theorem shift (F : ℕ → ℕ) (j : ℕ) :
    reserve (fun i => F (i+2)) j + reserve F 2 = reserve F (j+2) := by
  induction j with
  | zero => simp [reserve]
  | succ j ih =>
    change reserve (fun i => F (i+2)) (j+1) + _ = _
    have a : reserve (fun i => F (i+2)) (j+1)=reserve (fun i => F (i+2)) j+F (j+2) := Finset.sum_range_succ ..
    have b : reserve F (j+1+2)=reserve F (j+2)+F (j+2) := Finset.sum_range_succ ..
    omega
private theorem bound_pos (k j : ℕ) : 1≤bound k j := by cases k <;> simp [bound]
private theorem bound_mono (k : ℕ) : Monotone (bound k) := by
  intro i j le;cases k with
  | zero => rfl
  | succ k =>
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 26 (reserve_mono (bound k) (show i+3≤j+3 by omega))) 1
private theorem jobs_bound (mode : Bool) (k : ℕ) (p : Word) (xs : List Entry) :
    jobs mode k p xs ≤ bound k (rank xs.length) := by
  induction k generalizing p xs with
  | zero => rfl
  | succ k ih =>
    change jobsLayer mode (jobs mode k) p.length p xs ≤ _
    apply (complete_layer mode _ _ (bound_mono k) (bound_pos k) ih ..).trans
    let j := rank xs.length
    let G := fun i => bound k (i+2)
    have m := reserve_mono G (show j≤j+1 by omega)
    have a := shift (bound k) (j+1)
    change reserve G (j+1) + reserve _ 2 = reserve _ (j+3) at a
    change 1+13*(reserve G j+reserve G (j+1)) ≤ 1+26*reserve (bound k) (j+3)
    omega

private theorem ranked : RankedWork bound 26 2 1 0 := by
  constructor
  · intro j;simp [bound]
  · intro k j;simp [bound,reserve]

private theorem cap_flat {α β : Type} (ls : List α) (g : α → List β) (f : α → ℕ)
    (h : ∀ a,(g a).length ≤ f a) : (ls.flatMap g).length ≤ (ls.map f).sum := by
  induction ls with
  | nil => simp
  | cons a ls ih =>
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h a) ih

private theorem h_slices (x : Bool) (lower : Word → List Entry → List Slice)
    (work : Word → List Entry → ℕ) (hl : ∀ q ys,(lower q ys).length ≤ work q ys)
    (f : ℕ) (p : Word) (xs : List Entry) :
    (if x then layerH lower f p xs else layer lower f p xs).length ≤ jobsLayer x work f p xs := by
  induction f generalizing p xs with
  | zero => cases x <;> rfl
  | succ f ih =>
    cases x with
    | false =>
      simp only [Bool.false_eq_true,if_false,layer,jobsLayer,requestsFor]
      apply le_trans _ (Nat.le_add_left _ 1)
      apply cap_flat
      intro c;cases c with
      | all ys => rfl
      | less q ys => exact hl q ys
      | same q ys => exact ih q ys
    | true =>
      simp only [if_true,layerH,jobsLayer,requestsFor]
      apply le_trans _ (Nat.le_add_left _ 1)
      apply cap_flat
      intro c;cases c with
      | all ys => rfl
      | less q ys => exact hl q ys
      | same q ys => exact ih q ys

private theorem slices (x : Bool) (k : ℕ) (p : Word) (xs : List Entry) :
    (if x then locateH k p xs else locate k p xs).length ≤ jobs x k p xs := by
  induction k generalizing p xs with
  | zero => cases x <;> rfl
  | succ k ih =>
    cases x with
    | false => exact h_slices false (locate k) _ ih _ _ _
    | true => exact h_slices true (locateH k) _ ih _ _ _

theorem solution (substitutions : Bool) (k : ℕ) (p : Word) (xs : List Entry) (L : ℕ)
    (hk : k≤L) (hL : rank xs.length ≤ L) :
    (if substitutions then locateH k p xs else locate k p xs).length ≤ jobs substitutions k p xs ∧
    jobs substitutions k p xs ≤ bound k (rank xs.length) ∧
    jobs substitutions k p xs * k.factorial ≤ 108^k*L^k := by
  have b := jobs_bound substitutions k p xs
  have h := (factorial_errata_rank_recurrence _ _ _ _ _ ranked k (rank xs.length)).2 L hk hL
  exact ⟨slices ..,b,(Nat.mul_le_mul_right _ b).trans (by simpa using h)⟩
