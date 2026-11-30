-- Prove2me | solution 1 for ScalablePassiveQRAM.Device.parameter_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:08:37.489643+00:00
-- url     : https://prove2.me/submissions/b82dd852-add9-47db-8a77-ca15fe2572b5

import Definitions.hex_20.hex_d7.Def_ScalablePassiveQRAM_Device_Energy
import Mathlib

open scoped BigOperators Matrix
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device
namespace CountAux

def src (n : ℕ) : Operation → ℕ
  | .exchange _ _ d => d
  | .route d down _ => if down then d else d + 1
  | .read => n

lemma lsum_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

lemma lsum_range_rev (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).reverse.map f).sum = ∑ k ∈ Finset.range n, f k := by
  rw [List.map_reverse, List.sum_reverse, lsum_range]

lemma sum_flatMap_map {α : Type} (g : Operation → ℕ) (l : List α) (f : α → List Operation) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

lemma sum_schedule (n : ℕ) (g : Operation → ℕ) :
    ((schedule n).map g).sum =
      (∑ k ∈ Finset.range n, ((load k).map g).sum) + ((query n).map g).sum +
      (∑ k ∈ Finset.range n, ((unload n k).map g).sum) := by
  simp only [schedule, List.map_append, List.sum_append, sum_flatMap_map]
  rw [lsum_range (fun k => ((load k).map g).sum), lsum_range_rev (fun k => ((unload n k).map g).sum)]

lemma sum_load (k : ℕ) (g : Operation → ℕ) :
    ((load k).map g).sum = g (.exchange (.address k) true 0) +
      (∑ d ∈ Finset.range k, g (.route d true true)) + g (.exchange (.switch k 0) false k) +
      (∑ d ∈ Finset.range k, g (.route d false false)) := by
  simp only [load, List.map_append, List.sum_append, List.map_map]
  rw [lsum_range (g ∘ fun d => Operation.route d true true),
    lsum_range_rev (g ∘ fun d => Operation.route d false false)]
  simp

lemma sum_query (n : ℕ) (g : Operation → ℕ) :
    ((query n).map g).sum = g (.exchange .bus true 0) +
      (∑ d ∈ Finset.range n, g (.route d true true)) + g .read +
      (∑ d ∈ Finset.range n, g (.route d false true)) + g (.exchange .bus false 0) := by
  simp only [query, List.map_append, List.sum_append, List.map_map]
  rw [lsum_range (g ∘ fun d => Operation.route d true true),
    lsum_range_rev (g ∘ fun d => Operation.route d false true)]
  simp

lemma sum_unload (n k : ℕ) (g : Operation → ℕ) :
    ((unload n k).map g).sum =
      (∑ d ∈ Finset.range k, g (.route d true false)) + g (.exchange (.switch k (visits n k)) true k) +
      (∑ d ∈ Finset.range k, g (.route d false true)) + g (.exchange (.address k) false 0) := by
  simp only [unload, List.map_append, List.sum_append, List.map_map]
  rw [lsum_range (g ∘ fun d => Operation.route d true false),
    lsum_range_rev (g ∘ fun d => Operation.route d false true)]
  simp

lemma sum_two_mul_add (n : ℕ) : ∑ k ∈ Finset.range n, (2*k+2) = n^2 + n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

lemma geom2 (k : ℕ) : (∑ d ∈ Finset.range k, 2^d) + 1 = 2^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

lemma length_eq (n : ℕ) : length n = 2*n^2+4*n+3 := by
  have h := sum_schedule n (fun _ => 1)
  have h0 : ((schedule n).map fun _ => 1).sum = (schedule n).length := by simp
  unfold length
  rw [← h0, h]
  simp only [sum_load, sum_query, sum_unload, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have : ∑ k ∈ Finset.range n, (1 + k + 1 + k) = n^2 + n := by
    rw [← sum_two_mul_add]; apply Finset.sum_congr rfl; intro k _; ring
  have h2 : ∑ k ∈ Finset.range n, (k + 1 + k + 1) = n^2 + n := by
    rw [← sum_two_mul_add]; apply Finset.sum_congr rfl; intro k _; ring
  rw [this, h2]; ring

lemma flatMap_align {α : Type} (n : ℕ) (l : List α) (f : α → List Operation)
    (hf : ∀ a ∈ l, 0 :: (f a).map (Operation.targetDepth n) = (f a).map (src n) ++ [0]) :
    0 :: (l.flatMap f).map (Operation.targetDepth n) = (l.flatMap f).map (src n) ++ [0] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_append]
    rw [← List.cons_append, hf a (by simp), List.append_assoc, List.singleton_append,
      ih (fun b hb => hf b (by simp [hb])), List.append_assoc]

lemma range_rev_succ (k : ℕ) :
    k :: (List.range k).reverse = ((List.range k).reverse.map (· + 1)) ++ [0] := by
  have h1 : (List.range (k+1)).reverse = k :: (List.range k).reverse := by
    rw [List.range_succ]; simp
  have h2 : (List.range (k+1)).reverse = ((List.range k).map (· + 1)).reverse ++ [0] := by
    rw [List.range_succ_eq_map]; simp
  rw [← h1, h2, List.map_reverse]

lemma range_succ' (k : ℕ) :
    0 :: (List.range k).map (· + 1) = List.range k ++ [k] := by
  rw [← List.range_succ_eq_map, List.range_succ]

lemma vee (k : ℕ) (T : List ℕ) :
    0 :: ((List.range k).map (· + 1) ++ k :: ((List.range k).reverse ++ T)) =
      List.range k ++ k :: ((List.range k).reverse.map (· + 1) ++ 0 :: T) := by
  have h1 := range_succ' k
  have h2 := range_rev_succ k
  show (0 :: (List.range k).map (· + 1)) ++ ((k :: (List.range k).reverse) ++ T) = _
  rw [h1, h2]
  simp

lemma align_load (n k : ℕ) :
    0 :: (load k).map (Operation.targetDepth n) = (load k).map (src n) ++ [0] := by
  simp only [load, List.map_append, List.map_map, List.map_cons, List.map_nil]
  have e1 : (Operation.targetDepth n ∘ fun d => Operation.route d true true) = (· + 1) := by
    funext d; simp [Operation.targetDepth]
  have e2 : (Operation.targetDepth n ∘ fun d => Operation.route d false false) = id := by
    funext d; simp [Operation.targetDepth]
  have e3 : (src n ∘ fun d => Operation.route d true true) = id := by
    funext d; simp [src]
  have e4 : (src n ∘ fun d => Operation.route d false false) = (· + 1) := by
    funext d; simp [src]
  rw [e1, e2, e3, e4]
  simp only [Operation.targetDepth, src, List.map_id, List.nil_append, List.append_assoc,
    List.cons_append, List.singleton_append, List.cons.injEq, true_and]
  simpa using vee k []

lemma align_query (n : ℕ) :
    0 :: (query n).map (Operation.targetDepth n) = (query n).map (src n) ++ [0] := by
  simp only [query, List.map_append, List.map_map, List.map_cons, List.map_nil]
  have e1 : (Operation.targetDepth n ∘ fun d => Operation.route d true true) = (· + 1) := by
    funext d; simp [Operation.targetDepth]
  have e2 : (Operation.targetDepth n ∘ fun d => Operation.route d false true) = id := by
    funext d; simp [Operation.targetDepth]
  have e3 : (src n ∘ fun d => Operation.route d true true) = id := by
    funext d; simp [src]
  have e4 : (src n ∘ fun d => Operation.route d false true) = (· + 1) := by
    funext d; simp [src]
  rw [e1, e2, e3, e4]
  simp only [Operation.targetDepth, src, List.map_id, List.nil_append, List.append_assoc,
    List.cons_append, List.singleton_append, List.cons.injEq, true_and]
  exact vee n _

lemma align_unload (n k : ℕ) :
    0 :: (unload n k).map (Operation.targetDepth n) = (unload n k).map (src n) ++ [0] := by
  simp only [unload, List.map_append, List.map_map, List.map_cons, List.map_nil]
  have e1 : (Operation.targetDepth n ∘ fun d => Operation.route d true false) = (· + 1) := by
    funext d; simp [Operation.targetDepth]
  have e2 : (Operation.targetDepth n ∘ fun d => Operation.route d false true) = id := by
    funext d; simp [Operation.targetDepth]
  have e3 : (src n ∘ fun d => Operation.route d true false) = id := by
    funext d; simp [src]
  have e4 : (src n ∘ fun d => Operation.route d false true) = (· + 1) := by
    funext d; simp [src]
  rw [e1, e2, e3, e4]
  simp only [Operation.targetDepth, src, List.map_id, List.nil_append, List.append_assoc,
    List.cons_append, List.singleton_append, List.cons.injEq, true_and]
  exact vee k _

lemma compose_align (S1 T1 S2 T2 : List ℕ) (h1 : 0 :: T1 = S1 ++ [0]) (h2 : 0 :: T2 = S2 ++ [0]) :
    0 :: (T1 ++ T2) = S1 ++ S2 ++ [0] := by
  rw [← List.cons_append, h1, List.append_assoc, List.singleton_append, h2, List.append_assoc]

lemma align_schedule (n : ℕ) :
    0 :: (schedule n).map (Operation.targetDepth n) = (schedule n).map (src n) ++ [0] := by
  unfold schedule
  simp only [List.map_append]
  exact compose_align _ _ _ _ (compose_align _ _ _ _
    (flatMap_align n _ _ (fun k _ => align_load n k)) (align_query n))
    (flatMap_align n _ _ (fun k _ => align_unload n k))

lemma layerDepth_succ (n j : ℕ) (hj : j < (schedule n).length) :
    layerDepth n (j+1) = Operation.targetDepth n ((schedule n)[j]'hj) := by
  simp [layerDepth, List.getElem?_eq_getElem hj]

lemma layerDepth_eq_src (n j : ℕ) (hj' : j < (schedule n).length) :
    layerDepth n j = src n ((schedule n)[j]'hj') := by
  have h := congrArg (fun l => l[j]?) (align_schedule n)
  rw [List.getElem?_append_left (by simpa using hj'), List.getElem?_map,
    List.getElem?_eq_getElem hj'] at h
  cases j with
  | zero => simpa [layerDepth] using h
  | succ k =>
    rw [List.getElem?_cons_succ, List.getElem?_map] at h
    simp only [layerDepth]
    rw [h]; rfl

def portP (n k : ℕ) : Operation → ℕ
  | .exchange (.address k') _ _ => if k' % (n+1) = k then 1 else 0
  | .exchange .bus _ _ => if n % (n+1) = k then 1 else 0
  | _ => 0

def readP : Operation → ℕ
  | .read => 1
  | _ => 0

def routeP (d : ℕ) : Operation → ℕ
  | .route e _ _ => if e = d then 1 else 0
  | _ => 0

def swP (n d r : ℕ) : Operation → ℕ
  | .exchange (.switch d' r') _ _ => if d' = d ∧ r' % (visits n d + 1) = r then 1 else 0
  | _ => 0

lemma portP_sum (n k : ℕ) (hk : k ≤ n) : ((schedule n).map (portP n k)).sum ≤ 2 := by
  rw [sum_schedule]
  simp only [sum_load, sum_query, sum_unload, portP, Finset.sum_const_zero, add_zero, zero_add]
  have h1 : ∀ k' ∈ Finset.range n, (if k' % (n+1) = k then 1 else 0) = (if k' = k then 1 else 0) := by
    intro k' hk'; rw [Nat.mod_eq_of_lt (by simp at hk'; omega)]
  rw [Finset.sum_congr rfl h1, Finset.sum_ite_eq']
  rw [Nat.mod_eq_of_lt (by omega)]
  by_cases h : k < n
  · have : n ≠ k := by omega
    simp [h, this]
  · have : n = k := by omega
    simp [h, this]

lemma readP_sum (n : ℕ) : ((schedule n).map readP).sum = 1 := by
  rw [sum_schedule]
  simp [sum_load, sum_query, sum_unload, readP]

lemma count_lt (d n : ℕ) (h : d < n) :
    ∑ k ∈ Finset.range n, (if d < k then 1 else 0) = n - 1 - d := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [Finset.sum_range_succ]
    by_cases hm : d < m
    · rw [ih hm, if_pos hm]; omega
    · have : d = m := by omega
      subst this
      have : ∑ k ∈ Finset.range d, (if d < k then 1 else 0) = 0 :=
        Finset.sum_eq_zero (fun k hk => by simp at hk; simp; omega)
      rw [this]; simp

lemma routeP_sum (n d : ℕ) (hd : d < n) : ((schedule n).map (routeP d)).sum = visits n d := by
  rw [sum_schedule]
  simp only [sum_load, sum_query, sum_unload, routeP, Finset.sum_ite_eq', Finset.mem_range]
  have : ∑ k ∈ Finset.range n, ((0:ℕ) + (if d < k then 1 else 0) + 0 + (if d < k then 1 else 0))
      = 2 * (n - 1 - d) := by
    rw [← count_lt d n hd, Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; split_ifs <;> simp
  have h2 : ∑ k ∈ Finset.range n, ((if d < k then 1 else 0) + 0 + (if d < k then 1 else 0) + (0:ℕ))
      = 2 * (n - 1 - d) := by
    rw [← count_lt d n hd, Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; split_ifs <;> simp
  rw [this, h2]
  simp only [if_pos hd]
  unfold visits; omega

lemma visits_pos (n d : ℕ) (hd : d < n) : 2 ≤ visits n d := by unfold visits; omega

lemma swP_sum (n d r : ℕ) (hd : d < n) :
    ((schedule n).map (swP n d r)).sum ≤ (if r = 0 then 1 else 0) + (if r = visits n d then 1 else 0) := by
  rw [sum_schedule]
  simp only [sum_load, sum_query, sum_unload, swP, Finset.sum_const_zero, add_zero, zero_add]
  have h1 : ∀ k ∈ Finset.range n, (if k = d ∧ 0 % (visits n d + 1) = r then 1 else 0)
      = (if k = d then (if r = 0 then 1 else 0) else 0) := by
    intro k _; by_cases hk : k = d <;> simp [hk, eq_comm]
  have h2 : ∀ k ∈ Finset.range n, (if k = d ∧ visits n k % (visits n d + 1) = r then 1 else 0)
      = (if k = d then (if r = visits n d then 1 else 0) else 0) := by
    intro k _; by_cases hk : k = d
    · subst hk; rw [Nat.mod_eq_of_lt (by omega)]; simp [eq_comm]
    · simp [hk]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [hd]

lemma pow_sum (n : ℕ) :
    ((schedule n).map (fun op => 2 ^ Operation.targetDepth n op)).sum + 4*n + 9 = 12 * 2^n := by
  rw [sum_schedule]
  simp only [sum_load, sum_query, sum_unload, Operation.targetDepth, if_true, if_false,
    Bool.false_eq_true]
  have hl : ∀ k ∈ Finset.range n, 2^0 + (∑ d ∈ Finset.range k, 2^(d+1)) + 2^k +
      (∑ d ∈ Finset.range k, 2^d) = 4 * 2^k - 2 := by
    intro k _
    have g := geom2 k
    have : ∑ d ∈ Finset.range k, 2^(d+1) = 2 * ∑ d ∈ Finset.range k, 2^d := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; ring
    rw [this]; omega
  have hu : ∀ k ∈ Finset.range n, (∑ d ∈ Finset.range k, 2^(d+1)) + 2^k +
      (∑ d ∈ Finset.range k, 2^d) + 2^0 = 4 * 2^k - 2 := by
    intro k hk; rw [← hl k hk]; ring
  rw [Finset.sum_congr rfl hl, Finset.sum_congr rfl hu]
  have hs : ∀ m, (∑ k ∈ Finset.range m, (4 * 2^k - 2)) + 2*m + 4 = 4 * 2^m := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have : 1 ≤ 2^m := Nat.one_le_two_pow
      omega
  have hq : 2^0 + (∑ d ∈ Finset.range n, 2^(d+1)) + 2^n + (∑ d ∈ Finset.range n, 2^d) + 2^0
      + 1 = 4 * 2^n := by
    have g := geom2 n
    have : ∑ d ∈ Finset.range n, 2^(d+1) = 2 * ∑ d ∈ Finset.range n, 2^d := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; ring
    rw [this]; omega
  have := hs n
  omega

lemma countP_eq_sum {α : Type} (p : α → Bool) (l : List α) :
    l.countP p = (l.map fun x => if p x then 1 else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.countP_cons, ih]; cases h : p a <;> simp [h, add_comm]

lemma routeCount_eq (n j d : ℕ) :
    routeCount n j d = (((schedule n).take j).map (routeP d)).sum := by
  unfold routeCount
  rw [countP_eq_sum]
  congr 1
  apply List.map_congr_left
  intro op _
  cases op <;> simp [routeP]

lemma sum_range_getElem (l : List Operation) (f : Option Operation → ℕ) :
    ∑ j ∈ Finset.range l.length, f l[j]? = (l.map (fun op => f (some op))).sum := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
    rw [List.getElem?_append_right (le_refl _), Nat.sub_self]
    simp only [List.getElem?_cons_zero, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [← ih]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [List.getElem?_append_left (by simpa using hj)]

lemma mem_schedule (n : ℕ) (op : Operation) (h : op ∈ schedule n) :
    (∃ k, k < n ∧ ∃ into, op = .exchange (.address k) into 0) ∨
    (∃ into, op = .exchange .bus into 0) ∨
    (∃ k, k < n ∧ ((op = .exchange (.switch k 0) false k) ∨
        op = .exchange (.switch k (visits n k)) true k)) ∨
    (∃ d, d < n ∧ ∃ down bit, op = .route d down bit) ∨ op = .read := by
  simp only [schedule, load, query, unload, List.mem_append, List.mem_flatMap, List.mem_range,
    List.mem_reverse, List.mem_singleton, List.mem_map] at h
  rcases h with ((⟨k, hk, h⟩ | h) | ⟨k, hk, h⟩)
  · rcases h with ((h | ⟨d, hd, h⟩) | h) | ⟨d, hd, h⟩
    · left; exact ⟨k, hk, true, h⟩
    · right; right; right; left; exact ⟨d, by omega, true, true, h.symm⟩
    · right; right; left; exact ⟨k, hk, Or.inl h⟩
    · right; right; right; left; exact ⟨d, by omega, false, false, h.symm⟩
  · rcases h with (((h | ⟨d, hd, h⟩) | h) | ⟨d, hd, h⟩) | h
    · right; left; exact ⟨true, h⟩
    · right; right; right; left; exact ⟨d, hd, true, true, h.symm⟩
    · right; right; right; right; exact h
    · right; right; right; left; exact ⟨d, hd, false, true, h.symm⟩
    · right; left; exact ⟨false, h⟩
  · rcases h with ((⟨d, hd, h⟩ | h) | ⟨d, hd, h⟩) | h
    · right; right; right; left; exact ⟨d, by omega, true, false, h.symm⟩
    · right; right; left; exact ⟨k, hk, Or.inr h⟩
    · right; right; right; left; exact ⟨d, by omega, false, true, h.symm⟩
    · left; exact ⟨k, hk, false, h⟩

end CountAux
local instance countFDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance countFDecidableEq (a : Type) : DecidableEq a := Classical.decEq a
namespace CountAux

def xorB {n : ℕ} (u φ : Basis n) : Basis n := fun r => xor (u r) (φ r)

lemma xorB_xorB {n : ℕ} (u φ : Basis n) : xorB (xorB u φ) φ = u := by
  funext r; simp [xorB]

def xorEquiv {n : ℕ} (φ : Basis n) : Basis n ≃ Basis n where
  toFun u := xorB u φ
  invFun u := xorB u φ
  left_inv u := xorB_xorB u φ
  right_inv u := xorB_xorB u φ

def LocalOn {n : ℕ} (S : Finset (Qubit n)) (M : Op (Basis n)) : Prop :=
  (∀ u v : Basis n, (∃ r, r ∉ S ∧ u r ≠ v r) → M u v = 0) ∧
  (∀ φ : Basis n, (∀ s ∈ S, φ s = false) → ∀ u v, M (xorB u φ) (xorB v φ) = M u v)

lemma LocalOn.mono {n : ℕ} {S T : Finset (Qubit n)} (h : S ⊆ T) {M : Op (Basis n)}
    (hM : LocalOn S M) : LocalOn T M := by
  refine ⟨fun u v ⟨r, hr, huv⟩ => hM.1 u v ⟨r, fun hs => hr (h hs), huv⟩, ?_⟩
  intro φ hφ u v
  exact hM.2 φ (fun s hs => hφ s (h hs)) u v

lemma localOn_onQubit {n : ℕ} (S : Finset (Qubit n)) (q : Qubit n) (hq : q ∈ S) (A : Op Bool) :
    LocalOn S (onQubit q A) := by
  constructor
  · rintro u v ⟨r, hr, huv⟩
    simp only [onQubit]
    rw [if_neg]
    intro h
    exact huv (h r (fun e => hr (e ▸ hq)))
  · intro φ hφ u v
    have hq' := hφ q hq
    have hx : ∀ r, xorB u φ r = xorB v φ r ↔ u r = v r := by
      intro r; simp only [xorB]; cases u r <;> cases v r <;> cases φ r <;> simp
    simp only [onQubit]
    by_cases h : ∀ r, r ≠ q → u r = v r
    · rw [if_pos (fun r hr => (hx r).2 (h r hr)), if_pos h]; simp [xorB, hq']
    · rw [if_neg (fun h' => h (fun r hr => (hx r).1 (h' r hr))), if_neg h]

lemma localOn_one {n : ℕ} (S : Finset (Qubit n)) : LocalOn S (1 : Op (Basis n)) := by
  constructor
  · rintro u v ⟨r, _, huv⟩
    rw [Matrix.one_apply_ne]
    intro h; exact huv (h ▸ rfl)
  · intro φ _ u v
    by_cases h : u = v
    · subst h; simp
    · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne]
      intro h'; apply h
      have := congrArg (fun w => xorB w φ) h'
      simpa [xorB_xorB] using this

lemma LocalOn.add {n : ℕ} {S : Finset (Qubit n)} {M N : Op (Basis n)} (hM : LocalOn S M)
    (hN : LocalOn S N) : LocalOn S (M + N) := by
  constructor
  · intro u v h; simp [hM.1 u v h, hN.1 u v h]
  · intro φ hφ u v; simp [hM.2 φ hφ u v, hN.2 φ hφ u v]

lemma LocalOn.conjTranspose {n : ℕ} {S : Finset (Qubit n)} {M : Op (Basis n)}
    (hM : LocalOn S M) : LocalOn S M.conjTranspose := by
  constructor
  · rintro u v ⟨r, hr, huv⟩
    simp [hM.1 v u ⟨r, hr, fun e => huv e.symm⟩]
  · intro φ hφ u v
    simp [hM.2 φ hφ v u]

lemma LocalOn.mul {n : ℕ} {S : Finset (Qubit n)} {M N : Op (Basis n)} (hM : LocalOn S M)
    (hN : LocalOn S N) : LocalOn S (M * N) := by
  constructor
  · rintro u v ⟨r, hr, huv⟩
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro w _
    by_cases h : u r = w r
    · rw [hN.1 w v ⟨r, hr, fun e => huv (h.trans e)⟩, mul_zero]
    · rw [hM.1 u w ⟨r, hr, h⟩, zero_mul]
  · intro φ hφ u v
    rw [Matrix.mul_apply, Matrix.mul_apply]
    rw [← Equiv.sum_comp (xorEquiv φ)]
    apply Finset.sum_congr rfl
    intro w _
    show M (xorB u φ) (xorB w φ) * N (xorB w φ) (xorB v φ) = M u w * N w v
    rw [hM.2 φ hφ, hN.2 φ hφ]

lemma localOn_prod {n : ℕ} {S : Finset (Qubit n)} (l : List (Op (Basis n)))
    (h : ∀ M ∈ l, LocalOn S M) : LocalOn S l.prod := by
  induction l with
  | nil => simpa using localOn_one S
  | cons M l ih =>
    rw [List.prod_cons]
    exact (h M (by simp)).mul (ih (fun N hN => h N (by simp [hN])))

lemma localOn_raising {n : ℕ} (S : Finset (Qubit n)) (q : Qubit n) (hq : q ∈ S) :
    LocalOn S (raising q) := localOn_onQubit S q hq _

lemma localOn_lowering {n : ℕ} (S : Finset (Qubit n)) (q : Qubit n) (hq : q ∈ S) :
    LocalOn S (lowering q) := (localOn_raising S q hq).conjTranspose

lemma localOn_monomial {n : ℕ} (qs : List (Qubit n × Bool)) :
    LocalOn (monomial qs).support (monomial qs).operator := by
  have key : ∀ q up, (q, up) ∈ qs → q ∈ (monomial qs).support := by
    intro q up h; simp only [monomial, List.mem_toFinset, List.mem_map]; exact ⟨_, h, rfl⟩
  have hop : (monomial qs).operator =
      (qs.map fun x => if x.2 then raising x.1 else lowering x.1).prod := rfl
  rw [hop]
  apply localOn_prod
  intro M hM
  simp only [List.mem_map] at hM
  obtain ⟨⟨q, up⟩, hmem, rfl⟩ := hM
  cases up
  · exact localOn_lowering _ q (key _ _ hmem)
  · exact localOn_raising _ q (key _ _ hmem)

lemma supportedOn_of_localOn {n : ℕ} (T : Finset (Qubit n)) (M : Op (Basis n))
    (hM : LocalOn T M) :
    supportedOn n (T.image Sum.inr)
      (fun i j => if i.1 = j.1 then fullMatrix n M i.2 j.2 else 0) := by
  let G : ({q // q ∈ T.image Sum.inr} → Bool) → Basis n := fun w q =>
    if h : (Sum.inr q : ExtendedQubit n) ∈ T.image Sum.inr then w ⟨Sum.inr q, h⟩ else false
  refine ⟨fun w w' => M (G w) (G w'), ?_⟩
  intro i j
  beta_reduce
  have memS : ∀ q : Qubit n, ((Sum.inr q : ExtendedQubit n) ∈ T.image Sum.inr ↔ q ∈ T) := by
    intro q; simp
  by_cases hC : ∀ q, q ∉ T.image Sum.inr → recordedBits n i q = recordedBits n j q
  · rw [if_pos hC]
    have h1 : i.1 = j.1 := by
      funext k
      have := hC (Sum.inl k) (by simp)
      simpa [recordedBits] using this
    rw [if_pos h1]
    simp only [fullMatrix]
    set a := assemble n i.2.1 i.2.2.1 i.2.2.2
    set b := assemble n j.2.1 j.2.2.1 j.2.2.2
    have hab : ∀ q, q ∉ T → a q = b q := by
      intro q hq
      have := hC (Sum.inr q) (by rw [memS]; exact hq)
      simpa [recordedBits] using this
    let φ : Basis n := fun q => if q ∈ T then false else a q
    have hφ : ∀ s ∈ T, φ s = false := by intro s hs; simp [φ, hs]
    have ea : xorB (G (fun q => recordedBits n i q.1)) φ = a := by
      funext q
      simp only [xorB, G, φ]
      by_cases hq : q ∈ T
      · rw [dif_pos ((memS q).2 hq), if_pos hq]; simp [recordedBits, a]
      · rw [dif_neg (fun h => hq ((memS q).1 h)), if_neg hq]; simp
    have eb : xorB (G (fun q => recordedBits n j q.1)) φ = b := by
      funext q
      simp only [xorB, G, φ]
      by_cases hq : q ∈ T
      · rw [dif_pos ((memS q).2 hq), if_pos hq]; simp [recordedBits, b]
      · rw [dif_neg (fun h => hq ((memS q).1 h)), if_neg hq]; simp [hab q hq]
    rw [← ea, ← eb, hM.2 φ hφ]
  · rw [if_neg hC]
    push Not at hC
    obtain ⟨q, hq, hne⟩ := hC
    split_ifs with h1
    · rcases q with k | q
      · exact absurd (by simp [recordedBits, h1]) hne
      · simp only [fullMatrix]
        apply hM.1
        refine ⟨q, fun h => hq ((memS q).2 h), ?_⟩
        simpa [recordedBits] using hne
    · rfl

lemma lsum_ne_zero {ι : Type} {l : List ι} {g : ι → ℕ} (h : (l.map g).sum ≠ 0) :
    ∃ x ∈ l, g x ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h (List.sum_eq_zero (by simpa using hc))

lemma lsum_le_card {ι : Type} (l : List ι) (g : ι → ℕ) (K : ℕ) (hK : ∀ x ∈ l, g x ≤ K) :
    (l.map g).sum ≤ l.length * K := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := hK a (by simp)
    have := ih (fun x hx => hK x (by simp [hx]))
    nlinarith

lemma lsum_le_of_unique {ι : Type} (l : List ι) (hl : l.Nodup) (g : ι → ℕ) (K : ℕ)
    (huniq : ∀ x ∈ l, ∀ y ∈ l, g x ≠ 0 → g y ≠ 0 → x = y) (hK : ∀ x ∈ l, g x ≤ K) :
    (l.map g).sum ≤ K := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [List.nodup_cons] at hl
    by_cases ha : g a = 0
    · rw [ha, zero_add]
      exact ih hl.2 (fun x hx y hy => huniq x (by simp [hx]) y (by simp [hy]))
        (fun x hx => hK x (by simp [hx]))
    · have : (l.map g).sum = 0 := by
        by_contra hne
        obtain ⟨x, hx, hgx⟩ := lsum_ne_zero hne
        have := huniq a (by simp) x (by simp [hx]) ha hgx
        subst this
        exact hl.1 hx
      rw [this, add_zero]; exact hK a (by simp)

lemma le_mul_ite (x k : ℕ) (P : Prop) [Decidable P] (h1 : x ≤ k) (h2 : x ≠ 0 → P) :
    x ≤ k * (if P then 1 else 0) := by
  by_cases hP : P
  · simp [hP, h1]
  · have : x = 0 := by by_contra h; exact hP (h2 h)
    simp [this]

lemma triple_le_one {α β γ : Type} (A : List α) (B : List β) (C : List γ) (hA : A.Nodup)
    (hB : B.Nodup) (hC : C.Nodup) (P : α → β → γ → Prop) [∀ a b c, Decidable (P a b c)]
    (huniq : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ∀ a' ∈ A, ∀ b' ∈ B, ∀ c' ∈ C,
      P a b c → P a' b' c' → a = a' ∧ b = b' ∧ c = c') :
    (A.map fun a => (B.map fun b => (C.map fun c => if P a b c then 1 else 0).sum).sum).sum ≤ 1 := by
  apply lsum_le_of_unique A hA _ 1
  · intro a ha a' ha' h1 h2
    obtain ⟨b, hb, h1⟩ := lsum_ne_zero h1
    obtain ⟨c, hc, h1⟩ := lsum_ne_zero h1
    obtain ⟨b', hb', h2⟩ := lsum_ne_zero h2
    obtain ⟨c', hc', h2⟩ := lsum_ne_zero h2
    simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h1 h2
    exact (huniq a ha b hb c hc a' ha' b' hb' c' hc' h1 h2).1
  · intro a ha
    apply lsum_le_of_unique B hB _ 1
    · intro b hb b' hb' h1 h2
      obtain ⟨c, hc, h1⟩ := lsum_ne_zero h1
      obtain ⟨c', hc', h2⟩ := lsum_ne_zero h2
      simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h1 h2
      exact (huniq a ha b hb c hc a ha b' hb' c' hc' h1 h2).2.1
    · intro b hb
      apply lsum_le_of_unique C hC _ 1
      · intro c hc c' hc' h1 h2
        simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h1 h2
        exact (huniq a ha b hb c hc a ha b hb c' hc' h1 h2).2.2
      · intro c _; split_ifs <;> simp

lemma triple_le_B {α β γ : Type} (A : List α) (B : List β) (C : List γ) (hA : A.Nodup)
    (hC : C.Nodup) (P : α → β → γ → Prop) [∀ a b c, Decidable (P a b c)]
    (huniq : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ∀ a' ∈ A, ∀ b' ∈ B, ∀ c' ∈ C,
      P a b c → P a' b' c' → a = a' ∧ c = c') :
    (A.map fun a => (B.map fun b => (C.map fun c => if P a b c then 1 else 0).sum).sum).sum
      ≤ B.length := by
  apply lsum_le_of_unique A hA _ B.length
  · intro a ha a' ha' h1 h2
    obtain ⟨b, hb, h1⟩ := lsum_ne_zero h1
    obtain ⟨c, hc, h1⟩ := lsum_ne_zero h1
    obtain ⟨b', hb', h2⟩ := lsum_ne_zero h2
    obtain ⟨c', hc', h2⟩ := lsum_ne_zero h2
    simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h1 h2
    exact (huniq a ha b hb c hc a' ha' b' hb' c' hc' h1 h2).1
  · intro a ha
    have := lsum_le_card B (fun b => (C.map fun c => if P a b c then 1 else 0).sum) 1 ?_
    · simpa using this
    intro b hb
    apply lsum_le_of_unique C hC _ 1
    · intro c hc c' hc' h1 h2
      simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h1 h2
      exact (huniq a ha b hb c hc a ha b hb c' hc' h1 h2).2
    · intro c _; split_ifs <;> simp

lemma triple_le_C {α β γ : Type} (A : List α) (B : List β) (C : List γ) (hA : A.Nodup)
    (hB : B.Nodup) (P : α → β → γ → Prop) [∀ a b c, Decidable (P a b c)]
    (huniq : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ∀ a' ∈ A, ∀ b' ∈ B, ∀ c' ∈ C,
      P a b c → P a' b' c' → a = a' ∧ b = b') :
    (A.map fun a => (B.map fun b => (C.map fun c => if P a b c then 1 else 0).sum).sum).sum
      ≤ C.length := by
  apply lsum_le_of_unique A hA _ C.length
  · intro a ha a' ha' h1 h2
    obtain ⟨b, hb, h1⟩ := lsum_ne_zero h1
    obtain ⟨c, hc, h1⟩ := lsum_ne_zero h1
    obtain ⟨b', hb', h2⟩ := lsum_ne_zero h2
    obtain ⟨c', hc', h2⟩ := lsum_ne_zero h2
    simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h1 h2
    exact (huniq a ha b hb c hc a' ha' b' hb' c' hc' h1 h2).1
  · intro a ha
    apply lsum_le_of_unique B hB _ C.length
    · intro b hb b' hb' h1 h2
      obtain ⟨c, hc, h1⟩ := lsum_ne_zero h1
      obtain ⟨c', hc', h2⟩ := lsum_ne_zero h2
      simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h1 h2
      exact (huniq a ha b hb c hc a ha b' hb' c' hc' h1 h2).2
    · intro b _
      have := lsum_le_card C (fun c => if P a b c then 1 else 0) 1 (fun c _ => by split_ifs <;> simp)
      simpa using this

lemma triple_ne_zero {α β γ : Type} {A : List α} {B : List β} {C : List γ}
    {P : α → β → γ → Prop} [∀ a b c, Decidable (P a b c)]
    (h : (A.map fun a => (B.map fun b => (C.map fun c => if P a b c then 1 else 0).sum).sum).sum ≠ 0) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ c ∈ C, P a b c := by
  obtain ⟨a, ha, h⟩ := lsum_ne_zero h
  obtain ⟨b, hb, h⟩ := lsum_ne_zero h
  obtain ⟨c, hc, h⟩ := lsum_ne_zero h
  simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
  exact ⟨a, ha, b, hb, c, hc, h⟩

def cl {n : ℕ} : Qubit n → ℕ
  | .inr (.inl (.inl c)) => c.1.val
  | _ => length n + 1

def portKey {n : ℕ} : Qubit n → Option ℕ
  | .inl p => some p.1.val
  | _ => none

def swKey {n : ℕ} : Qubit n → Option (ℕ × ℕ)
  | .inr (.inl (.inr s)) => some (s.1.val, s.2.2.1.val)
  | _ => none

def isMem {n : ℕ} : Qubit n → Bool
  | .inr (.inr _) => true
  | _ => false

def sw (n d : ℕ) (hd : d < n) (r : ℕ) (p : ℕ → Bool) (b : Bool) : Qubit n :=
  .inr (.inl (.inr ⟨⟨d,hd⟩, (fun i => p i,
      ⟨r % (visits n d + 1), Nat.mod_lt _ (by omega)⟩, b)⟩))

lemma switchQ_of_lt (n d r : ℕ) (p : ℕ → Bool) (b : Bool) (hd : d < n) :
    switchQ n d r p b = some (sw n d hd r p b) := by
  simp [switchQ, hd, sw]

lemma cl_carrierQ (n J : ℕ) (p : ℕ → Bool) (s : Fin 3) (hJ : J ≤ length n) :
    cl (carrierQ n J p s) = J := by
  simp [carrierQ, cl, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hJ)]

lemma swKey_sw (n d : ℕ) (hd : d < n) (r : ℕ) (p : ℕ → Bool) (b : Bool) :
    swKey (sw n d hd r p b) = some (d, r % (visits n d + 1)) := rfl

lemma portKey_portQ (n k : ℕ) (b : Bool) : portKey (portQ n k b) = some (k % (n+1)) := rfl

lemma isMem_memoryQ (n : ℕ) (x : Address n) : isMem (memoryQ n x) = true := rfl

lemma carrierQ_inj (n J : ℕ) (p p' : ℕ → Bool) (s s' : Fin 3)
    (h : carrierQ n J p s = carrierQ n J p' s') :
    (∀ i, i < layerDepth n (J % (length n + 1)) → p i = p' i) ∧ s = s' := by
  simp only [carrierQ, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and,
    Prod.mk.injEq] at h
  refine ⟨fun i hi => ?_, h.2⟩
  have := congrFun h.1 ⟨i, hi⟩
  simpa using this

lemma sw_inj (n d : ℕ) (hd : d < n) (r : ℕ) (p p' : ℕ → Bool) (b b' : Bool)
    (h : sw n d hd r p b = sw n d hd r p' b') : (∀ i, i < d → p i = p' i) ∧ b = b' := by
  simp only [sw, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and,
    Prod.mk.injEq] at h
  refine ⟨fun i hi => ?_, h.2⟩
  have := congrFun h.1 ⟨i, hi⟩
  simpa using this

lemma portQ_inj (n k : ℕ) (b b' : Bool) (h : portQ n k b = portQ n k b') : b = b' := by
  simp only [portQ, Sum.inl.injEq, Prod.mk.injEq] at h
  exact h.2

lemma memoryQ_inj (n : ℕ) (x x' : Address n) (h : memoryQ n x = memoryQ n x') : x = x' := by
  simpa [memoryQ] using h

lemma bits_inj (d e : ℕ) (hde : d ≤ e) (v v' : Address d) (h : ∀ i, i < e → bits d v i = bits d v' i) :
    v = v' := by
  funext i
  have := h i.val (by omega)
  simpa [bits, i.isLt] using this

lemma child_inj (d e : ℕ) (hde : d + 1 ≤ e) (v v' : Address d) (c c' : Bool)
    (h : ∀ i, i < e → (if i = d then c else bits d v i) = (if i = d then c' else bits d v' i)) :
    v = v' ∧ c = c' := by
  refine ⟨bits_inj d e (by omega) v v' (fun i hi => ?_), ?_⟩
  · by_cases hid : i = d
    · subst hid; simp [bits]
    · have := h i hi; simpa [hid] using this
  · have := h d (by omega); simpa using this

lemma bitFlavor_inj (c c' : Bool) (h : bitFlavor c = bitFlavor c') : c = c' := by
  cases c <;> cases c' <;> simp_all [bitFlavor]

lemma nodes_nodup (d : ℕ) : (nodes d).Nodup := by
  unfold nodes; exact Finset.nodup_toList _

lemma nodes_length (d : ℕ) : (nodes d).length = 2^d := by
  unfold nodes; simp

lemma mem_monomial {n : ℕ} (qs : List (Qubit n × Bool)) (q : Qubit n) :
    q ∈ (monomial qs).support ↔ q ∈ qs.map Prod.fst := by
  simp only [monomial, List.mem_toFinset]

lemma flen {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length = (l.map fun x => if p x then 1 else 0).sum := by
  rw [← List.countP_eq_length_filter, countP_eq_sum]

lemma filterMap_some' {α β : Type} (l : List α) (f : α → β) :
    l.filterMap (fun x => some (f x)) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

lemma lsum_flatMap {α : Type} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

lemma ite_or4_le (P Q R S : Prop) [Decidable P] [Decidable Q] [Decidable R] [Decidable S]
    [Decidable (P ∨ Q ∨ R ∨ S)] :
    (if P ∨ Q ∨ R ∨ S then 1 else 0 : ℕ) ≤
      (if P then 1 else 0) + (if Q then 1 else 0) + (if R then 1 else 0) + (if S then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> by_cases hS : S <;> simp [hP, hQ, hR, hS]

lemma ite_or3_le (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R]
    [Decidable (P ∨ Q ∨ R)] :
    (if P ∨ Q ∨ R then 1 else 0 : ℕ) ≤
      (if P then 1 else 0) + (if Q then 1 else 0) + (if R then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> simp [hP, hQ, hR]

lemma deg_triple {n : ℕ} {α β γ : Type} (A : List α) (B : List β) (C : List γ)
    (T : α → β → γ → Transition n) (P : Transition n → Bool) :
    ((A.flatMap fun a => B.flatMap fun b => C.map fun c => T a b c).filter P).length =
      (A.map fun a => (B.map fun b => (C.map fun c => if P (T a b c) then 1 else 0).sum).sum).sum := by
  rw [flen]
  simp only [List.map_flatMap, lsum_flatMap, List.map_map, Function.comp_def]

lemma triple_mono {α β γ : Type} (A : List α) (B : List β) (C : List γ) (f g : α → β → γ → ℕ)
    (h : ∀ a b c, f a b c ≤ g a b c) :
    (A.map fun a => (B.map fun b => (C.map fun c => f a b c).sum).sum).sum ≤
      (A.map fun a => (B.map fun b => (C.map fun c => g a b c).sum).sum).sum := by
  apply List.sum_le_sum; intro a _
  apply List.sum_le_sum; intro b _
  apply List.sum_le_sum; intro c _
  exact h a b c

lemma triple_add {α β γ : Type} (A : List α) (B : List β) (C : List γ) (f g : α → β → γ → ℕ) :
    (A.map fun a => (B.map fun b => (C.map fun c => f a b c + g a b c).sum).sum).sum =
      (A.map fun a => (B.map fun b => (C.map fun c => f a b c).sum).sum).sum +
      (A.map fun a => (B.map fun b => (C.map fun c => g a b c).sum).sum).sum := by
  simp [List.sum_map_add]

lemma ite_or_le (P Q : Prop) [Decidable P] [Decidable Q] [Decidable (P ∨ Q)] :
    (if P ∨ Q then 1 else 0 : ℕ) ≤ (if P then 1 else 0) + (if Q then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

lemma flavors_nodup (bit : Bool) : (flavors bit).Nodup := by
  cases bit <;> simp [flavors]

lemma flavors_length (bit : Bool) : (flavors bit).length ≤ 2 := by
  cases bit <;> simp [flavors]

lemma bool_list_nodup : [false, true].Nodup := by simp

lemma getElem_of_some (n j : ℕ) (op : Operation) (h : (schedule n)[j]? = some op) :
    ∃ hj : j < (schedule n).length, (schedule n)[j] = op := by
  rw [List.getElem?_eq_some_iff] at h; exact h

lemma carrier_role_le {n : ℕ} {α β γ : Type} (A : List α) (B : List β) (C : List γ) (hA : A.Nodup)
    (hC : C.Nodup) (J : ℕ) (hJ : J ≤ length n) (f : α → β → γ → (ℕ → Bool)) (s : α → β → γ → Fin 3)
    (q : Qubit n)
    (hinj : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ∀ a' ∈ A, ∀ b' ∈ B, ∀ c' ∈ C,
      (∀ i, i < layerDepth n J → f a b c i = f a' b' c' i) → s a b c = s a' b' c' → a = a' ∧ c = c') :
    (A.map fun a => (B.map fun b => (C.map fun c =>
      if q = carrierQ n J (f a b c) (s a b c) then 1 else 0).sum).sum).sum
      ≤ B.length * (if cl q = J then 1 else 0) := by
  have hmod : J % (length n + 1) = J := Nat.mod_eq_of_lt (by omega)
  apply le_mul_ite
  · apply triple_le_B A B C hA hC
    intro a ha b hb c hc a' ha' b' hb' c' hc' h1 h2
    have := carrierQ_inj n J _ _ _ _ (h1.symm.trans h2)
    rw [hmod] at this
    exact hinj a ha b hb c hc a' ha' b' hb' c' hc' this.1 this.2
  · intro h
    obtain ⟨a, _, b, _, c, _, h⟩ := triple_ne_zero h
    rw [h, cl_carrierQ n J _ _ hJ]

lemma sw_role_le {n : ℕ} {α β γ : Type} (A : List α) (B : List β) (C : List γ) (hA : A.Nodup)
    (hB : B.Nodup) (d r : ℕ) (hd : d < n) (f : α → β → γ → (ℕ → Bool)) (s : α → β → γ → Bool)
    (q : Qubit n)
    (hinj : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ∀ a' ∈ A, ∀ b' ∈ B, ∀ c' ∈ C,
      (∀ i, i < d → f a b c i = f a' b' c' i) → s a b c = s a' b' c' → a = a' ∧ b = b') :
    (A.map fun a => (B.map fun b => (C.map fun c =>
      if q = sw n d hd r (f a b c) (s a b c) then 1 else 0).sum).sum).sum
      ≤ C.length * (if swKey q = some (d, r % (visits n d + 1)) then 1 else 0) := by
  apply le_mul_ite
  · apply triple_le_C A B C hA hB
    intro a ha b hb c hc a' ha' b' hb' c' hc' h1 h2
    have := sw_inj n d hd r _ _ _ _ (h1.symm.trans h2)
    exact hinj a ha b hb c hc a' ha' b' hb' c' hc' this.1 this.2
  · intro h
    obtain ⟨a, _, b, _, c, _, h⟩ := triple_ne_zero h
    rw [h, swKey_sw]

lemma deg_route (n j d : ℕ) (down bit : Bool) (h : (schedule n)[j]? = some (.route d down bit))
    (hd : d < n) (q : Qubit n) :
    ((transitions n j).filter fun t => decide (q ∈ t.support)).length ≤
      2 * (if cl q = j then 1 else 0) + 2 * (if cl q = j + 1 then 1 else 0) +
      2 * (if swKey q = some (d, routeCount n j d % (visits n d + 1)) then 1 else 0) +
      2 * (if swKey q = some (d, (routeCount n j d + 1) % (visits n d + 1)) then 1 else 0) := by
  obtain ⟨hj, hop⟩ := getElem_of_some n j _ h
  have hsrc := layerDepth_eq_src n j hj
  have htgt := layerDepth_succ n j hj
  rw [hop] at hsrc htgt
  simp only [src, Operation.targetDepth] at hsrc htgt
  have hjL : j < length n := hj
  simp only [transitions, h, switchQ_of_lt n d _ _ _ hd, filterMap_some']
  rw [deg_triple]
  set r := routeCount n j d
  refine le_trans (triple_mono _ _ _ _
    (fun v c s =>
      (if q = carrierQ n (j+1) (if down then (fun i => if i = d then c else bits d v i) else bits d v) s
        then 1 else 0) +
      (if q = carrierQ n j (if down then bits d v else (fun i => if i = d then c else bits d v i)) s
        then 1 else 0) +
      (if q = sw n d hd r (bits d v) c then 1 else 0) +
      (if q = sw n d hd (r+1) (bits d v) c then 1 else 0)) ?_) ?_
  · intro v c s
    simp only [mem_monomial, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, decide_eq_true_eq]
    exact ite_or4_le _ _ _ _
  · rw [triple_add, triple_add, triple_add]
    have hB : [false, true].length = 2 := rfl
    have injT : ∀ (v v' : Address d) (c c' : Bool), (∀ i, i < layerDepth n (j+1) →
        (if down then (fun i => if i = d then c else bits d v i) else bits d v) i =
        (if down then (fun i => if i = d then c' else bits d v' i) else bits d v') i) → v = v' := by
      intro v v' c c' hf
      cases down
      · simp only [Bool.false_eq_true, ↓reduceIte] at hf htgt
        exact bits_inj d _ (by omega) v v' hf
      · simp only [↓reduceIte] at hf htgt
        exact (child_inj d _ (by omega) v v' c c' hf).1
    have injS : ∀ (v v' : Address d) (c c' : Bool), (∀ i, i < layerDepth n j →
        (if down then bits d v else (fun i => if i = d then c else bits d v i)) i =
        (if down then bits d v' else (fun i => if i = d then c' else bits d v' i)) i) → v = v' := by
      intro v v' c c' hf
      cases down
      · simp only [Bool.false_eq_true, ↓reduceIte] at hf hsrc
        exact (child_inj d _ (by omega) v v' c c' hf).1
      · simp only [↓reduceIte] at hf hsrc
        exact bits_inj d _ (by omega) v v' hf
    have h1 := carrier_role_le (nodes d) [false, true] (flavors bit) (nodes_nodup d) (flavors_nodup bit)
      (j+1) (by omega) (fun v c s => if down then (fun i => if i = d then c else bits d v i) else bits d v)
      (fun v c s => s) q (by
        intro a _ b _ c _ a' _ b' _ c' _ hf hs
        exact ⟨injT a a' b b' hf, hs⟩)
    have h2 := carrier_role_le (nodes d) [false, true] (flavors bit) (nodes_nodup d) (flavors_nodup bit)
      j (by omega) (fun v c s => if down then bits d v else (fun i => if i = d then c else bits d v i))
      (fun v c s => s) q (by
        intro a _ b _ c _ a' _ b' _ c' _ hf hs
        exact ⟨injS a a' b b' hf, hs⟩)
    have h3 := sw_role_le (nodes d) [false, true] (flavors bit) (nodes_nodup d) bool_list_nodup d r hd
      (fun v c s => bits d v) (fun v c s => c) q (by
        intro a _ b _ c _ a' _ b' _ c' _ hf hs
        exact ⟨bits_inj d d le_rfl a a' hf, hs⟩)
    have h4 := sw_role_le (nodes d) [false, true] (flavors bit) (nodes_nodup d) bool_list_nodup d (r+1) hd
      (fun v c s => bits d v) (fun v c s => c) q (by
        intro a _ b _ c _ a' _ b' _ c' _ hf hs
        exact ⟨bits_inj d d le_rfl a a' hf, hs⟩)
    rw [hB] at h1 h2
    have hfl := flavors_length bit
    have e3 : (flavors bit).length * (if swKey q = some (d, r % (visits n d + 1)) then 1 else 0)
        ≤ 2 * (if swKey q = some (d, r % (visits n d + 1)) then 1 else 0) :=
      Nat.mul_le_mul_right _ hfl
    have e4 : (flavors bit).length * (if swKey q = some (d, (r+1) % (visits n d + 1)) then 1 else 0)
        ≤ 2 * (if swKey q = some (d, (r+1) % (visits n d + 1)) then 1 else 0) :=
      Nat.mul_le_mul_right _ hfl
    omega

lemma double_mono {α β : Type} (A : List α) (B : List β) (f g : α → β → ℕ)
    (h : ∀ a b, f a b ≤ g a b) :
    (A.map fun a => (B.map fun b => f a b).sum).sum ≤ (A.map fun a => (B.map fun b => g a b).sum).sum := by
  apply List.sum_le_sum; intro a _
  apply List.sum_le_sum; intro b _
  exact h a b

lemma double_add {α β : Type} (A : List α) (B : List β) (f g : α → β → ℕ) :
    (A.map fun a => (B.map fun b => f a b + g a b).sum).sum =
      (A.map fun a => (B.map fun b => f a b).sum).sum + (A.map fun a => (B.map fun b => g a b).sum).sum := by
  simp [List.sum_map_add]

lemma double_eq_triple {α β : Type} (A : List α) (B : List β) (f : α → β → ℕ) :
    (A.map fun a => (B.map fun b => f a b).sum).sum =
      (A.map fun a => (B.map fun b => ([()].map fun _ => f a b).sum).sum).sum := by
  simp

lemma deg_double {n : ℕ} {α β : Type} (A : List α) (B : List β)
    (T : α → β → Transition n) (P : Transition n → Bool) :
    ((A.flatMap fun a => B.map fun b => T a b).filter P).length =
      (A.map fun a => (B.map fun b => if P (T a b) then 1 else 0).sum).sum := by
  rw [flen]
  simp only [List.map_flatMap, lsum_flatMap, List.map_map, Function.comp_def]

lemma unit_nodup : [()].Nodup := by simp

lemma deg_exchange (n j : ℕ) (r : ExchangePort) (into : Bool) (d : ℕ)
    (h : (schedule n)[j]? = some (.exchange r into d))
    (e : Address d → Bool → Qubit n) (he : ∀ v c, exchangeQ n (bits d v) r c = some (e v c))
    (q : Qubit n) :
    ((transitions n j).filter fun t => decide (q ∈ t.support)).length ≤
      2 * (if cl q = j then 1 else 0) + 2 * (if cl q = j + 1 then 1 else 0) +
      ((nodes d).map fun v => ([false, true].map fun c => if q = e v c then 1 else 0).sum).sum := by
  obtain ⟨hj, hop⟩ := getElem_of_some n j _ h
  have hsrc := layerDepth_eq_src n j hj
  have htgt := layerDepth_succ n j hj
  rw [hop] at hsrc htgt
  simp only [src, Operation.targetDepth] at hsrc htgt
  have hjL : j < length n := hj
  simp only [transitions, h, he, Option.map_some, filterMap_some']
  rw [deg_double]
  have hinj : ∀ (J : ℕ), layerDepth n J = d → ∀ a ∈ nodes d, ∀ b ∈ [false, true], ∀ c ∈ [()],
      ∀ a' ∈ nodes d, ∀ b' ∈ [false, true], ∀ c' ∈ [()],
      (∀ i, i < layerDepth n J → bits d a i = bits d a' i) → True → a = a' ∧ c = c' := by
    intro J hJ a _ b _ c _ a' _ b' _ c' _ hf _
    exact ⟨bits_inj d _ (by omega) a a' hf, rfl⟩
  have hP := double_eq_triple (nodes d) [false, true] (fun v c => if q = e v c then 1 else 0)
  cases into
  · refine le_trans (double_mono _ _ _
      (fun v c => (if q = carrierQ n (j+1) (bits d v) 0 then 1 else 0) +
        (if q = carrierQ n j (bits d v) (bitFlavor c) then 1 else 0) + (if q = e v c then 1 else 0)) ?_) ?_
    · intro v c
      simp only [Bool.false_eq_true, ↓reduceIte, mem_monomial, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
      exact ite_or3_le _ _ _
    · rw [double_add, double_add]
      have h1 := carrier_role_le (nodes d) [false, true] [()] (nodes_nodup d) unit_nodup
        (j+1) (by omega) (fun v c _ => bits d v) (fun v c _ => 0) q
        (fun a ha b hb c hc a' ha' b' hb' c' hc' hf _ => hinj (j+1) htgt a ha b hb c hc a' ha' b' hb' c' hc' hf trivial)
      have h2 := carrier_role_le (nodes d) [false, true] [()] (nodes_nodup d) unit_nodup
        j (by omega) (fun v c _ => bits d v) (fun v c _ => bitFlavor c) q
        (fun a ha b hb c hc a' ha' b' hb' c' hc' hf _ => hinj j hsrc a ha b hb c hc a' ha' b' hb' c' hc' hf trivial)
      rw [← double_eq_triple] at h1 h2
      simp only [List.length_cons, List.length_nil] at h1 h2
      omega
  · refine le_trans (double_mono _ _ _
      (fun v c => (if q = carrierQ n (j+1) (bits d v) (bitFlavor c) then 1 else 0) +
        (if q = carrierQ n j (bits d v) 0 then 1 else 0) + (if q = e v c then 1 else 0)) ?_) ?_
    · intro v c
      simp only [↓reduceIte, mem_monomial, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
      exact ite_or3_le _ _ _
    · rw [double_add, double_add]
      have h1 := carrier_role_le (nodes d) [false, true] [()] (nodes_nodup d) unit_nodup
        (j+1) (by omega) (fun v c _ => bits d v) (fun v c _ => bitFlavor c) q
        (fun a ha b hb c hc a' ha' b' hb' c' hc' hf _ => hinj (j+1) htgt a ha b hb c hc a' ha' b' hb' c' hc' hf trivial)
      have h2 := carrier_role_le (nodes d) [false, true] [()] (nodes_nodup d) unit_nodup
        j (by omega) (fun v c _ => bits d v) (fun v c _ => 0) q
        (fun a ha b hb c hc a' ha' b' hb' c' hc' hf _ => hinj j hsrc a ha b hb c hc a' ha' b' hb' c' hc' hf trivial)
      rw [← double_eq_triple] at h1 h2
      simp only [List.length_cons, List.length_nil] at h1 h2
      omega

lemma port_sum_le (n k : ℕ) (q : Qubit n) :
    ((nodes 0).map fun v => ([false, true].map fun c => if q = portQ n k c then 1 else 0).sum).sum
      ≤ 1 * (if portKey q = some (k % (n+1)) then 1 else 0) := by
  rw [double_eq_triple]
  apply le_mul_ite
  · apply triple_le_one _ _ _ (nodes_nodup 0) bool_list_nodup unit_nodup
    intro a _ b _ c _ a' _ b' _ c' _ h1 h2
    exact ⟨Subsingleton.elim _ _, portQ_inj n k b b' (h1.symm.trans h2), rfl⟩
  · intro h
    obtain ⟨a, _, b, _, c, _, h⟩ := triple_ne_zero h
    rw [h, portKey_portQ]

lemma sw_sum_le (n k sl : ℕ) (hk : k < n) (q : Qubit n) :
    ((nodes k).map fun v => ([false, true].map fun c =>
      if q = sw n k hk sl (bits k v) c then 1 else 0).sum).sum
      ≤ 1 * (if swKey q = some (k, sl % (visits n k + 1)) then 1 else 0) := by
  rw [double_eq_triple]
  have := sw_role_le (nodes k) [false, true] [()] (nodes_nodup k) bool_list_nodup k sl hk
    (fun v c _ => bits k v) (fun v c _ => c) q (by
      intro a _ b _ c _ a' _ b' _ c' _ hf hs
      exact ⟨bits_inj k k le_rfl a a' hf, hs⟩)
  simpa using this

lemma deg_read (n j : ℕ) (h : (schedule n)[j]? = some .read) (q : Qubit n) :
    ((transitions n j).filter fun t => decide (q ∈ t.support)).length ≤
      2 * (if cl q = j then 1 else 0) + 2 * (if cl q = j + 1 then 1 else 0) +
      2 * (if isMem q = true then 1 else 0) := by
  obtain ⟨hj, hop⟩ := getElem_of_some n j _ h
  have hsrc := layerDepth_eq_src n j hj
  have htgt := layerDepth_succ n j hj
  rw [hop] at hsrc htgt
  simp only [src, Operation.targetDepth] at hsrc htgt
  have hjL : j < length n := hj
  simp only [transitions, h]
  rw [deg_double]
  refine le_trans (double_mono _ _ _
      (fun x c => (if q = carrierQ n j (bits n x) (bitFlavor c) then 1 else 0) +
        ([(1 : Fin 3), 2].map fun s => if q = carrierQ n (j+1) (bits n x) s then 1 else 0).sum +
        (if q = memoryQ n x then 1 else 0)) ?_) ?_
  · intro x c
    simp only [Finset.mem_insert, Finset.mem_singleton, decide_eq_true_eq, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    refine le_trans (ite_or4_le _ _ _ _) ?_
    omega
  · rw [double_add, double_add]
    have h1 := carrier_role_le (nodes n) [false, true] [()] (nodes_nodup n) unit_nodup
      j (by omega) (fun x c _ => bits n x) (fun x c _ => bitFlavor c) q (by
        intro a _ b _ c _ a' _ b' _ c' _ hf _
        exact ⟨bits_inj n _ (by omega) a a' hf, rfl⟩)
    have h2 := carrier_role_le (nodes n) [false, true] [(1 : Fin 3), 2] (nodes_nodup n) (by decide)
      (j+1) (by omega) (fun x c _ => bits n x) (fun x c s => s) q (by
        intro a _ b _ c _ a' _ b' _ c' _ hf hs
        exact ⟨bits_inj n _ (by omega) a a' hf, hs⟩)
    have h3 : ((nodes n).map fun x => ([false, true].map fun c =>
        ([()].map fun _ => if q = memoryQ n x then 1 else 0).sum).sum).sum
        ≤ 2 * (if isMem q = true then 1 else 0) := by
      apply le_mul_ite
      · apply triple_le_B _ _ _ (nodes_nodup n) unit_nodup
        intro a _ b _ c _ a' _ b' _ c' _ h1 h2
        exact ⟨memoryQ_inj n a a' (h1.symm.trans h2), rfl⟩
      · intro h
        obtain ⟨a, _, b, _, c, _, h⟩ := triple_ne_zero h
        rw [h, isMem_memoryQ]
    rw [← double_eq_triple] at h1 h3
    simp only [List.length_cons, List.length_nil] at h1 h2 h3
    omega

def extra (n j : ℕ) (q : Qubit n) : Option Operation → ℕ
  | some (.exchange (.address k) _ _) => if portKey q = some (k % (n+1)) then 1 else 0
  | some (.exchange .bus _ _) => if portKey q = some (n % (n+1)) then 1 else 0
  | some (.exchange (.switch k sl) _ _) => if swKey q = some (k, sl % (visits n k + 1)) then 1 else 0
  | some (.route d _ _) =>
      2 * (if swKey q = some (d, routeCount n j d % (visits n d + 1)) then 1 else 0) +
      2 * (if swKey q = some (d, (routeCount n j d + 1) % (visits n d + 1)) then 1 else 0)
  | some .read => 2 * (if isMem q = true then 1 else 0)
  | none => 0

lemma deg_step (n j : ℕ) (hj : j < length n) (q : Qubit n) :
    ((transitions n j).filter fun t => decide (q ∈ t.support)).length ≤
      2 * (if cl q = j then 1 else 0) + 2 * (if cl q = j + 1 then 1 else 0) +
      extra n j q (schedule n)[j]? := by
  have hj' : j < (schedule n).length := hj
  have hmem : (schedule n)[j] ∈ schedule n := List.getElem_mem hj'
  have h : (schedule n)[j]? = some (schedule n)[j] := List.getElem?_eq_getElem hj'
  generalize (schedule n)[j] = op at hmem h
  rw [h]
  rcases mem_schedule n op hmem with ⟨k, hk, into, rfl⟩ | ⟨into, rfl⟩ | ⟨k, hk, hsw⟩ |
    ⟨d, hd, down, bit, rfl⟩ | rfl
  · refine le_trans (deg_exchange n j _ into 0 h (fun _ c => portQ n k c) (fun _ _ => rfl) q) ?_
    have := port_sum_le n k q
    simp only [extra]; omega
  · refine le_trans (deg_exchange n j _ into 0 h (fun _ c => portQ n n c) (fun _ _ => rfl) q) ?_
    have := port_sum_le n n q
    simp only [extra]; omega
  · have key : ∀ sl into, (schedule n)[j]? = some (.exchange (.switch k sl) into k) →
        ((transitions n j).filter fun t => decide (q ∈ t.support)).length ≤
        2 * (if cl q = j then 1 else 0) + 2 * (if cl q = j + 1 then 1 else 0) +
        extra n j q (some (.exchange (.switch k sl) into k)) := by
      intro sl into h
      refine le_trans (deg_exchange n j _ into k h (fun v c => sw n k hk sl (bits k v) c)
        (fun v c => switchQ_of_lt n k sl _ c hk) q) ?_
      have := sw_sum_le n k sl hk q
      simp only [extra]; omega
    rcases hsw with rfl | rfl
    · exact key _ _ h
    · exact key _ _ h
  · refine le_trans (deg_route n j d down bit h hd q) ?_
    simp only [extra]; omega
  · refine le_trans (deg_read n j h q) ?_
    simp only [extra]; omega

lemma prefix_sum_le (l : List Operation) (g : Operation → ℕ) (a b : ℕ) (hab : a ≤ b) :
    ((l.take a).map g).sum ≤ ((l.take b).map g).sum := by
  have h := List.take_append_drop a (l.take b)
  rw [List.take_take, min_eq_left hab] at h
  conv_rhs => rw [← h]
  simp

lemma routeCount_succ (n j d : ℕ) (hj : j < (schedule n).length) :
    routeCount n (j+1) d = routeCount n j d + routeP d (schedule n)[j] := by
  rw [routeCount_eq, routeCount_eq, List.take_succ, List.getElem?_eq_getElem hj, List.map_append,
    List.sum_append]
  simp only [Option.toList_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

lemma routeCount_le_total (n j d : ℕ) :
    routeCount n j d ≤ ((schedule n).map (routeP d)).sum := by
  rw [routeCount_eq]
  conv_rhs => rw [← List.take_append_drop j (schedule n)]
  rw [List.map_append, List.sum_append]
  exact Nat.le_add_right _ _

lemma route_slice_lt (n j d : ℕ) (hd : d < n) (hj : j < (schedule n).length)
    (hr : routeP d (schedule n)[j] = 1) : routeCount n j d + 1 ≤ visits n d := by
  have h1 := routeCount_succ n j d hj
  have h2 := routeCount_le_total n (j+1) d
  rw [routeP_sum n d hd] at h2
  omega

lemma route_slice_mono (n j1 j2 d : ℕ) (hj1 : j1 < (schedule n).length) (h12 : j1 < j2)
    (hr : routeP d (schedule n)[j1] = 1) : routeCount n j1 d + 1 ≤ routeCount n j2 d := by
  have h1 := routeCount_succ n j1 d hj1
  have h2 := prefix_sum_le (schedule n) (routeP d) (j1+1) j2 h12
  rw [← routeCount_eq, ← routeCount_eq] at h2
  omega

def rp (d : ℕ) : Option Operation → ℕ
  | some op => routeP d op
  | none => 0

def oP (f : Operation → ℕ) : Option Operation → ℕ
  | some op => f op
  | none => 0

lemma extra_port (n j : ℕ) (k : Fin (n+1)) (b : Bool) (o : Option Operation) :
    extra n j (Sum.inl (k, b)) o = oP (portP n k.val) o := by
  rcases o with _ | ((_ | _ | _) | _ | _) <;> simp [extra, oP, portP, portKey, swKey, isMem, eq_comm]

lemma extra_mem (n j : ℕ) (x : Address n) (o : Option Operation) :
    extra n j (Sum.inr (Sum.inr x)) o = 2 * oP readP o := by
  rcases o with _ | ((_ | _ | _) | _ | _) <;> simp [extra, oP, readP, portKey, swKey, isMem]

lemma extra_carrier (n j : ℕ) (c : Carrier n) (o : Option Operation) :
    extra n j (Sum.inr (Sum.inl (Sum.inl c))) o = 0 := by
  rcases o with _ | ((_ | _ | _) | _ | _) <;> simp [extra, portKey, swKey, isMem]

lemma extra_switch (n j : ℕ) (d : Fin n) (v : Fin d → Bool) (sl : Fin (visits n d + 1)) (b : Bool)
    (o : Option Operation) :
    extra n j (Sum.inr (Sum.inl (Sum.inr ⟨d, (v, sl, b)⟩))) o ≤ oP (swP n d sl) o +
      2 * (if rp d o = 1 ∧ routeCount n j d % (visits n d + 1) = sl.val then 1 else 0) +
      2 * (if rp d o = 1 ∧ (routeCount n j d + 1) % (visits n d + 1) = sl.val then 1 else 0) := by
  rcases o with _ | ((k | _ | ⟨k, r⟩) | ⟨e, down, bit⟩ | _)
  · simp [extra]
  · simp [extra, portKey, swKey, isMem]
  · simp [extra, portKey, swKey, isMem]
  · simp only [extra, swKey, oP, swP, rp]
    by_cases h : k = d.val
    · subst h; simp [eq_comm, routeP]
    · have : ¬ (d.val = k) := fun e => h e.symm
      simp [h, this]
  · simp only [extra, swKey, oP, swP, rp, routeP]
    by_cases h : e = d.val
    · subst h; simp [eq_comm]
    · have : ¬ (d.val = e) := fun e' => h e'.symm
      simp [h, this]
  · simp [extra, portKey, swKey, isMem]

lemma sum_cl (n : ℕ) (q : Qubit n) (off : ℕ) :
    ∑ j ∈ Finset.range (length n), (if cl q = j + off then 1 else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  apply Finset.card_le_one.2
  intro a ha b hb
  simp only [Finset.mem_filter] at ha hb
  omega

lemma sum_cl_zero (n : ℕ) (q : Qubit n) (off : ℕ) (hq : cl q = length n + 1) (hoff : off ≤ 1) :
    ∑ j ∈ Finset.range (length n), (if cl q = j + off then 1 else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  simp only [Finset.mem_range] at hj
  rw [if_neg]; omega

lemma sum_oP (n : ℕ) (f : Operation → ℕ) :
    ∑ j ∈ Finset.range (length n), oP f (schedule n)[j]? = ((schedule n).map f).sum := by
  have := sum_range_getElem (schedule n) (oP f)
  exact this

lemma sum_routeOld (n : ℕ) (d : ℕ) (hd : d < n) (sl : ℕ) :
    ∑ j ∈ Finset.range (length n),
      (if rp d (schedule n)[j]? = 1 ∧ routeCount n j d % (visits n d + 1) = sl then 1 else 0)
      ≤ if sl = visits n d then 0 else 1 := by
  rw [Finset.sum_boole]
  have key : ∀ j ∈ (Finset.range (length n)).filter
      (fun j => rp d (schedule n)[j]? = 1 ∧ routeCount n j d % (visits n d + 1) = sl),
      ∃ hj : j < (schedule n).length, routeP d (schedule n)[j] = 1 ∧ routeCount n j d = sl ∧
        routeCount n j d + 1 ≤ visits n d := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    have hj' : j < (schedule n).length := hj.1
    rw [List.getElem?_eq_getElem hj'] at hj
    simp only [rp] at hj
    have h1 := route_slice_lt n j d hd hj' hj.2.1
    refine ⟨hj', hj.2.1, ?_, h1⟩
    rw [← hj.2.2, Nat.mod_eq_of_lt (by omega)]
  split_ifs with hsl
  · have : (Finset.range (length n)).filter
        (fun j => rp d (schedule n)[j]? = 1 ∧ routeCount n j d % (visits n d + 1) = sl) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨_, _, h2, h3⟩ := key j hj
      omega
    simp [this]
  · apply Finset.card_le_one.2
    intro a ha b hb
    obtain ⟨hja, ra, ea, la⟩ := key a ha
    obtain ⟨hjb, rb, eb, lb⟩ := key b hb
    rcases lt_trichotomy a b with h | h | h
    · have := route_slice_mono n a b d hja h ra; omega
    · exact h
    · have := route_slice_mono n b a d hjb h rb; omega

lemma sum_routeNew (n : ℕ) (d : ℕ) (hd : d < n) (sl : ℕ) :
    ∑ j ∈ Finset.range (length n),
      (if rp d (schedule n)[j]? = 1 ∧ (routeCount n j d + 1) % (visits n d + 1) = sl then 1 else 0)
      ≤ if sl = 0 then 0 else 1 := by
  rw [Finset.sum_boole]
  have key : ∀ j ∈ (Finset.range (length n)).filter
      (fun j => rp d (schedule n)[j]? = 1 ∧ (routeCount n j d + 1) % (visits n d + 1) = sl),
      ∃ hj : j < (schedule n).length, routeP d (schedule n)[j] = 1 ∧ routeCount n j d + 1 = sl ∧
        routeCount n j d + 1 ≤ visits n d := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    have hj' : j < (schedule n).length := hj.1
    rw [List.getElem?_eq_getElem hj'] at hj
    simp only [rp] at hj
    have h1 := route_slice_lt n j d hd hj' hj.2.1
    refine ⟨hj', hj.2.1, ?_, h1⟩
    rw [← hj.2.2, Nat.mod_eq_of_lt (by omega)]
  split_ifs with hsl
  · have : (Finset.range (length n)).filter
        (fun j => rp d (schedule n)[j]? = 1 ∧ (routeCount n j d + 1) % (visits n d + 1) = sl) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨_, _, h2, h3⟩ := key j hj
      omega
    simp [this]
  · apply Finset.card_le_one.2
    intro a ha b hb
    obtain ⟨hja, ra, ea, la⟩ := key a ha
    obtain ⟨hjb, rb, eb, lb⟩ := key b hb
    rcases lt_trichotomy a b with h | h | h
    · have := route_slice_mono n a b d hja h ra; omega
    · exact h
    · have := route_slice_mono n b a d hjb h rb; omega

theorem degree_le (n : ℕ) (q : Qubit n) :
    ((List.range (length n)).map fun j =>
      ((transitions n j).filter fun t => decide (q ∈ t.support)).length).sum ≤ 4 := by
  rw [lsum_range]
  refine le_trans (Finset.sum_le_sum (fun j hj => deg_step n j (Finset.mem_range.1 hj) q)) ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have c0 := sum_cl n q 0
  have c1 := sum_cl n q 1
  simp only [add_zero] at c0
  rcases q with ⟨k, b⟩ | (c | ⟨d, v, sl, b⟩) | x
  · have z0 := sum_cl_zero n (Sum.inl (k, b)) 0 rfl (by omega)
    have z1 := sum_cl_zero n (Sum.inl (k, b)) 1 rfl le_rfl
    simp only [add_zero] at z0
    rw [z0, z1]
    simp only [extra_port, sum_oP]
    have := portP_sum n k.val (by omega)
    omega
  · simp only [extra_carrier, Finset.sum_const_zero]
    omega
  · have z0 := sum_cl_zero n (Sum.inr (Sum.inl (Sum.inr ⟨d, (v, sl, b)⟩))) 0 rfl (by omega)
    have z1 := sum_cl_zero n (Sum.inr (Sum.inl (Sum.inr ⟨d, (v, sl, b)⟩))) 1 rfl le_rfl
    simp only [add_zero] at z0
    rw [z0, z1, mul_zero, zero_add, zero_add]
    refine le_trans (Finset.sum_le_sum (fun j _ => extra_switch n j d v sl b _)) ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_oP]
    have h1 := swP_sum n d sl d.isLt
    have h2 := sum_routeOld n d d.isLt sl
    have h3 := sum_routeNew n d d.isLt sl
    have hv := visits_pos n d d.isLt
    split_ifs at h1 h2 h3 <;> omega
  · have z0 := sum_cl_zero n (Sum.inr (Sum.inr x)) 0 rfl (by omega)
    have z1 := sum_cl_zero n (Sum.inr (Sum.inr x)) 1 rfl le_rfl
    simp only [add_zero] at z0
    rw [z0, z1]
    simp only [extra_mem, ← Finset.mul_sum, sum_oP, readP_sum]
    omega

lemma toFinset_card_le' {α : Type} (inst : DecidableEq α) (l : List α) :
    (@List.toFinset α inst l).card ≤ l.length := List.toFinset_card_le l

lemma monomial_card {n : ℕ} (qs : List (Qubit n × Bool)) : (monomial qs).support.card ≤ qs.length := by
  unfold monomial
  dsimp only
  refine le_trans (toFinset_card_le' _ _) ?_
  simp

lemma card4 {α : Type} {inst : DecidableEq α} (a b c d : α) : ({a, b, c, d} : Finset α).card ≤ 4 := by
  have h1 := Finset.card_insert_le a ({b, c, d} : Finset α)
  have h2 := Finset.card_insert_le b ({c, d} : Finset α)
  have h3 := Finset.card_insert_le c ({d} : Finset α)
  simp only [Finset.card_singleton] at h3
  omega

lemma mem4 {α : Type} {inst : DecidableEq α} (a b c d : α) :
    a ∈ ({a, b, c, d} : Finset α) ∧ b ∈ ({a, b, c, d} : Finset α) ∧ c ∈ ({a, b, c, d} : Finset α) ∧
    d ∈ ({a, b, c, d} : Finset α) := by
  simp

lemma trans_local (n j : ℕ) (t : Transition n) (ht : t ∈ transitions n j) :
    t.support.card ≤ 4 ∧ LocalOn t.support t.operator := by
  unfold transitions at ht
  rcases h : (schedule n)[j]? with _ | (⟨r, into, d⟩ | ⟨d, down, bit⟩ | _) <;> simp only [h] at ht
  · simp at ht
  · simp only [List.mem_flatMap, List.mem_filterMap, Option.map_eq_some_iff] at ht
    obtain ⟨v, _, c, _, q', _, rfl⟩ := ht
    cases into
    · exact ⟨(monomial_card _).trans (by simp), localOn_monomial _⟩
    · exact ⟨(monomial_card _).trans (by simp), localOn_monomial _⟩
  · simp only [List.mem_flatMap, List.mem_filterMap] at ht
    obtain ⟨v, _, c, _, s, _, hs⟩ := ht
    split at hs
    · simp only [Option.some.injEq] at hs
      subst hs
      exact ⟨(monomial_card _).trans (by simp), localOn_monomial _⟩
    · simp at hs
  · simp only [List.mem_flatMap, List.mem_map] at ht
    obtain ⟨x, _, c, _, rfl⟩ := ht
    refine ⟨card4 _ _ _ _, ?_⟩
    dsimp only
    obtain ⟨m1, m2, m3, m4⟩ := mem4 (carrierQ n j (bits n x) (bitFlavor c)) (carrierQ n (j + 1) (bits n x) 1)
      (carrierQ n (j + 1) (bits n x) 2) (memoryQ n x)
    cases c
    · exact (((localOn_raising _ _ m2).mul (localOn_lowering _ _ m1)).mul
        (localOn_onQubit _ _ m4 _)).add
        (((localOn_raising _ _ m3).mul (localOn_lowering _ _ m1)).mul (localOn_onQubit _ _ m4 _))
    · exact (((localOn_raising _ _ m3).mul (localOn_lowering _ _ m1)).mul
        (localOn_onQubit _ _ m4 _)).add
        (((localOn_raising _ _ m2).mul (localOn_lowering _ _ m1)).mul (localOn_onQubit _ _ m4 _))

lemma trans_length (n j : ℕ) (hj : j < (schedule n).length) :
    (transitions n j).length ≤ 4 * 2 ^ (Operation.targetDepth n (schedule n)[j]) := by
  have h : (schedule n)[j]? = some (schedule n)[j] := List.getElem?_eq_getElem hj
  generalize (schedule n)[j] = op at h
  unfold transitions
  rcases op with ⟨r, into, d⟩ | ⟨d, down, bit⟩ | _ <;> simp only [h]
  · rw [List.length_flatMap]
    refine le_trans (lsum_le_card _ _ 2 (fun v _ => (List.length_filterMap_le _ _).trans (by simp))) ?_
    rw [nodes_length]; simp only [Operation.targetDepth]; omega
  · rw [List.length_flatMap]
    refine le_trans (lsum_le_card _ _ 4 (fun v _ => ?_)) ?_
    · rw [List.length_flatMap]
      refine le_trans (lsum_le_card _ _ 2 (fun c _ => (List.length_filterMap_le _ _).trans
        (flavors_length bit))) ?_
      simp
    · rw [nodes_length]; simp only [Operation.targetDepth]
      have : 2^d ≤ 2^(if down = true then d + 1 else d) := by
        split_ifs
        · exact Nat.pow_le_pow_right (by norm_num) (by omega)
        · exact le_rfl
      omega
  · rw [List.length_flatMap]
    refine le_trans (lsum_le_card _ _ 2 (fun v _ => by simp)) ?_
    rw [nodes_length]; simp only [Operation.targetDepth]; omega

theorem term_count (n : ℕ) :
    ((List.range (length n)).map fun j => (transitions n j).length).sum ≤ 204 * 2^n := by
  rw [lsum_range]
  have h1 : ∀ j ∈ Finset.range (length n), (transitions n j).length ≤
      4 * oP (fun op => 2 ^ Operation.targetDepth n op) (schedule n)[j]? := by
    intro j hj
    have hj' : j < (schedule n).length := Finset.mem_range.1 hj
    rw [List.getElem?_eq_getElem hj']
    exact trans_length n j hj'
  refine le_trans (Finset.sum_le_sum h1) ?_
  rw [← Finset.mul_sum, sum_oP]
  have := pow_sum n
  omega

lemma card_switch_sum (n : ℕ) :
    (∑ d ∈ Finset.range n, 2^d * (visits n d + 1)) + 4*n + 7 = 7 * 2^n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have e : ∀ d ∈ Finset.range m, 2^d * (visits (m+1) d + 1) = 2^d * (visits m d + 1) + 4 * 2^d := by
      intro d hd
      simp only [Finset.mem_range] at hd
      have : visits (m+1) d = visits m d + 4 := by unfold visits; omega
      rw [this]; ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum]
    have g := geom2 m
    have hv : visits (m+1) m = 2 := by unfold visits; omega
    rw [hv, pow_succ]
    omega

lemma sum_layer (n : ℕ) :
    (∑ j ∈ Finset.range (length n + 1), 2 ^ layerDepth n j) + 4*n + 8 = 12 * 2^n := by
  rw [Finset.sum_range_succ']
  have e : ∀ j ∈ Finset.range (length n), 2 ^ layerDepth n (j+1) =
      oP (fun op => 2 ^ Operation.targetDepth n op) (schedule n)[j]? := by
    intro j hj
    have hj' : j < (schedule n).length := Finset.mem_range.1 hj
    rw [List.getElem?_eq_getElem hj', layerDepth_succ n j hj']
    rfl
  rw [Finset.sum_congr rfl e, sum_oP]
  have := pow_sum n
  simp only [layerDepth, pow_zero]
  omega

theorem card_qubit (n : ℕ) : Fintype.card (Qubit n) + 18*n + 36 = 51*2^n := by
  simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool]
  rw [Fin.sum_univ_eq_sum_range (fun j => 2 ^ layerDepth n j * 3) (length n + 1),
    Fin.sum_univ_eq_sum_range (fun d => 2 ^ d * ((visits n d + 1) * 2)) n,
    ← Finset.sum_mul]
  have h1 := sum_layer n
  have h2 := card_switch_sum n
  have h3 : ∑ d ∈ Finset.range n, 2 ^ d * ((visits n d + 1) * 2) =
      2 * ∑ d ∈ Finset.range n, 2 ^ d * (visits n d + 1) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; ring
  rw [h3]
  omega

lemma foldl_max_le (l : List ℝ) (B : ℝ) (hB : 0 ≤ B) (h : ∀ v ∈ l, v ≤ B) :
    l.foldl max 0 ≤ B := by
  suffices ∀ (l : List ℝ) (a : ℝ), a ≤ B → (∀ v ∈ l, v ≤ B) → l.foldl max a ≤ B from
    this l 0 hB h
  intro l
  induction l with
  | nil => intro a ha _; simpa using ha
  | cons v t ih =>
    intro a ha hv
    simp only [List.foldl_cons]
    exact ih _ (max_le ha (hv v (by simp))) (fun u hu => hv u (by simp [hu]))

lemma le_foldl_max_gen (l : List ℝ) (a : ℝ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp
  | cons v t ih => simp only [List.foldl_cons]; exact (le_max_left a v).trans (ih _)

lemma le_foldl_max (l : List ℝ) : 0 ≤ l.foldl max 0 := le_foldl_max_gen l 0

lemma mem_le_foldl_max (l : List ℝ) (v : ℝ) (hv : v ∈ l) : v ≤ l.foldl max 0 := by
  suffices ∀ (l : List ℝ) (a : ℝ), v ∈ l → v ≤ l.foldl max a from this l 0 hv
  intro l
  induction l with
  | nil => intro a h; simp at h
  | cons w t ih =>
    intro a h
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact (le_max_right a v).trans (le_foldl_max_gen t _)
    · exact ih _ h

lemma visits_sum (n : ℕ) : ∑ d ∈ Finset.range n, (visits n d + 1) = 2*n^2 + n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have e : ∀ d ∈ Finset.range m, visits (m+1) d + 1 = (visits m d + 1) + 4 := by
      intro d hd; simp only [Finset.mem_range] at hd; unfold visits; omega
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ih]
    have : visits (m+1) m = 2 := by unfold visits; omega
    rw [this]; simp; ring

def auxP (n : ℕ) (x : Address n) : Auxiliary n → Prop
  | .inl ⟨_, v, _⟩ => v = fun i => bits n x i.val
  | .inr ⟨_, v, _, _⟩ => v = fun i => bits n x i.val

lemma aux_count (n : ℕ) (x : Address n) (f : Auxiliary n → ℕ) (h1 : ∀ a, auxP n x a → f a = 1)
    (h0 : ∀ a, ¬ auxP n x a → f a = 0) : ∑ a, f a = footprintSize n := by
  have e : ∀ a, f a = if auxP n x a then 1 else 0 := by
    intro a; by_cases h : auxP n x a
    · rw [if_pos h, h1 a h]
    · rw [if_neg h, h0 a h]
  rw [Finset.sum_congr rfl (fun a _ => e a), Fintype.sum_sum_type]
  simp only [Fintype.sum_sigma, Fintype.sum_prod_type, auxP]
  have hC : ∀ j : Fin (length n + 1), (∑ v : Fin (layerDepth n j) → Bool, ∑ _s : Fin 3,
      (if v = (fun i => bits n x i.val) then 1 else 0 : ℕ)) = 3 := by
    intro j
    rw [Finset.sum_comm]
    simp
  have hS : ∀ d : Fin n, (∑ v : Fin d → Bool, ∑ _s : Fin (visits n d + 1), ∑ _b : Bool,
      (if v = (fun i => bits n x i.val) then 1 else 0 : ℕ)) = (visits n d + 1) * 2 := by
    intro d
    rw [Finset.sum_comm]
    simp
  calc _ = (∑ _j : Fin (length n + 1), 3) + ∑ d : Fin n, (visits n d + 1) * 2 := by
        congr 1
        · apply Finset.sum_congr rfl; intro j _; convert hC j
          all_goals (split_ifs <;> simp_all)
        · apply Finset.sum_congr rfl; intro d _; convert hS d
          all_goals (split_ifs <;> simp_all)
    _ = _ := ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun d => (visits n d + 1) * 2) n, ← Finset.sum_mul, visits_sum,
    length_eq]
  unfold footprintSize
  simp only [smul_eq_mul]
  ring

lemma card_eq_sum {α : Type} [Fintype α] (s : Finset α) :
    s.card = ∑ a, (if a ∈ s then 1 else 0 : ℕ) := by
  rw [Finset.sum_boole]; congr 1; ext a; simp

lemma mem_footprint_aux (n : ℕ) (x : Address n) (a : Auxiliary n) :
    (Sum.inr (Sum.inl a) : Qubit n) ∈ footprint n x ↔ auxP n x a := by
  rcases a with ⟨j, v, s⟩ | ⟨d, v, sl, b⟩ <;> simp [footprint, auxP]

lemma aux_count' (n : ℕ) (x : Address n) :
    ∑ a : Auxiliary n, (if auxP n x a then 1 else 0 : ℕ) = footprintSize n :=
  aux_count n x _ (fun a h => if_pos h) (fun a h => if_neg h)

theorem footprint_card (n : ℕ) (x : Address n) : (footprint n x).card = footprintSize n := by
  rw [card_eq_sum, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∀ p : Ports n, (Sum.inl p : Qubit n) ∉ footprint n x := by
    intro p; simp [footprint]
  have h2 : ∀ a : Address n, (Sum.inr (Sum.inr a) : Qubit n) ∉ footprint n x := by
    intro a; simp [footprint]
  calc _ = (∑ _p : Ports n, (0:ℕ)) + ((∑ a : Auxiliary n, if auxP n x a then 1 else 0) +
        ∑ _a : Address n, (0:ℕ)) := by
        refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
        · exact Finset.sum_congr rfl (fun p _ => if_neg (h1 p))
        · refine Finset.sum_congr rfl (fun a _ => ?_)
          by_cases h : auxP n x a
          · rw [if_pos ((mem_footprint_aux n x a).2 h), if_pos h]
          · rw [if_neg (fun h' => h ((mem_footprint_aux n x a).1 h')), if_neg h]
        · exact Finset.sum_congr rfl (fun a _ => if_neg (h2 a))
    _ = _ := by rw [aux_count']; simp

theorem ext_card (n : ℕ) (x : Address n) :
    (extendedFootprint n x).card = footprintSize n + 3*n + 3 := by
  rw [card_eq_sum, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h0 : ∀ k : Fin n, (Sum.inl k : ExtendedQubit n) ∈ extendedFootprint n x := by
    intro k; simp [extendedFootprint]
  have h1 : ∀ p : Ports n, (Sum.inr (Sum.inl p) : ExtendedQubit n) ∈ extendedFootprint n x := by
    intro p; simp [extendedFootprint]
  have h2 : ∀ a : Address n, ((Sum.inr (Sum.inr (Sum.inr a)) : ExtendedQubit n) ∈ extendedFootprint n x
      ↔ a = x) := by
    intro a; simp [extendedFootprint]
  have h3 : ∀ a : Auxiliary n, ((Sum.inr (Sum.inr (Sum.inl a)) : ExtendedQubit n) ∈ extendedFootprint n x
      ↔ auxP n x a) := by
    intro a; rw [← mem_footprint_aux]; simp only [extendedFootprint, Finset.mem_filter, Finset.mem_univ, true_and]
  calc _ = (∑ _k : Fin n, (1:ℕ)) + ((∑ _p : Ports n, (1:ℕ)) +
        ((∑ a : Auxiliary n, if auxP n x a then 1 else 0) + ∑ a : Address n, if a = x then 1 else 0)) := by
        refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_))
        · exact Finset.sum_congr rfl (fun k _ => if_pos (h0 k))
        · exact Finset.sum_congr rfl (fun p _ => if_pos (h1 p))
        · refine Finset.sum_congr rfl (fun a _ => ?_)
          by_cases h : auxP n x a
          · rw [if_pos ((h3 a).2 h), if_pos h]
          · rw [if_neg (fun h' => h ((h3 a).1 h')), if_neg h]
        · refine Finset.sum_congr rfl (fun a _ => ?_)
          by_cases h : a = x
          · rw [if_pos ((h2 a).2 h), if_pos h]
          · rw [if_neg (fun h' => h ((h2 a).1 h')), if_neg h]
    _ = _ := by
        rw [aux_count']
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_prod,
          Fintype.card_bool, smul_eq_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        ring

theorem jStar_le (n : ℕ) : jStar n ((length n : ℝ)⁻¹) ≤ 1/2 := by
  unfold jStar
  apply foldl_max_le _ _ (by norm_num)
  intro v hv
  simp only [List.mem_map, List.mem_range] at hv
  obtain ⟨j, hj, rfl⟩ := hv
  unfold coupling
  have hL : (0:ℝ) < length n := by rw [length_eq]; positivity
  have hprod : (j + 1) * (length n - j) ≤ length n * length n :=
    Nat.mul_le_mul (by omega) (by omega)
  have hsq : Real.sqrt (((j+1 : ℕ) : ℝ) * ((length n - j : ℕ) : ℝ)) ≤ length n := by
    rw [Real.sqrt_le_left (by positivity)]
    have : ((j + 1) * (length n - j) : ℕ) ≤ length n ^ 2 := by rw [sq]; exact hprod
    exact_mod_cast this
  calc (length n : ℝ)⁻¹ / 2 * Real.sqrt (((j+1 : ℕ) : ℝ) * ((length n - j : ℕ) : ℝ))
      ≤ (length n : ℝ)⁻¹ / 2 * length n := by
        apply mul_le_mul_of_nonneg_left hsq; positivity
    _ = 1/2 := by field_simp

lemma coupling_le (n : ℕ) (Ω : ℝ) (j : ℕ) (hj : j ∈ List.range (length n)) :
    coupling n Ω j ≤ jStar n Ω :=
  mem_le_foldl_max _ _ (List.mem_map_of_mem hj)

lemma jStar_nonneg (n : ℕ) (Ω : ℝ) : 0 ≤ jStar n Ω := le_foldl_max _

lemma incident_bound (n : ℕ) (Ω : ℝ) (P : ℕ → Transition n → Bool)
    (hP : ((List.range (length n)).map fun j => ((transitions n j).filter (P j)).length).sum ≤ 4) :
    ((List.range (length n)).map fun j =>
      ((((transitions n j).filter (P j)).length : ℕ) : ℝ) * coupling n Ω j).sum ≤ 4 * jStar n Ω := by
  calc _ ≤ ((List.range (length n)).map fun j =>
        ((((transitions n j).filter (P j)).length : ℕ) : ℝ) * jStar n Ω).sum := by
        apply List.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_left (coupling_le n Ω j hj) (Nat.cast_nonneg _)
    _ = ((((List.range (length n)).map fun j => ((transitions n j).filter (P j)).length).sum : ℕ) : ℝ)
          * jStar n Ω := by
        rw [List.sum_map_mul_right, Nat.cast_list_sum, List.map_map]
        rfl
    _ ≤ 4 * jStar n Ω := by
        apply mul_le_mul_of_nonneg_right _ (jStar_nonneg n Ω)
        exact_mod_cast hP

theorem kappa_le (n : ℕ) (Ω : ℝ) : kappa n Ω ≤ 4 * jStar n Ω := by
  unfold kappa
  apply foldl_max_le _ _ (by have := jStar_nonneg n Ω; linarith)
  intro v hv
  simp only [List.mem_map] at hv
  obtain ⟨a, _, rfl⟩ := hv
  unfold incident
  apply incident_bound
  convert degree_le n (Sum.inr (Sum.inl a))

theorem branch_le (n : ℕ) (E : StaticErrors n) :
    branchWeight E ≤ (footprintSize n + 3*n + 3) * errorIncidence E := by
  have hEI0 : 0 ≤ errorIncidence E := le_foldl_max _
  have hb : ∀ α, 0 ≤ E.bound α := fun α => le_trans (norm_nonneg _) (E.norm_le α)
  have hEI : ∀ q, (∑ α, if q ∈ E.support α then E.bound α else 0) ≤ errorIncidence E := by
    intro q
    unfold errorIncidence
    apply mem_le_foldl_max
    refine List.mem_map.2 ⟨q, Finset.mem_toList.2 (Finset.mem_univ _), ?_⟩
    apply Finset.sum_congr rfl; intro α _
    by_cases h : q ∈ E.support α
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  unfold branchWeight
  apply foldl_max_le _ _ (mul_nonneg (by positivity) hEI0)
  intro v hv
  simp only [List.mem_map] at hv
  obtain ⟨x, _, rfl⟩ := hv
  calc _ ≤ ∑ α, ∑ q ∈ extendedFootprint n x, (if q ∈ E.support α then E.bound α else 0) := by
        apply Finset.sum_le_sum
        intro α _
        by_cases hd : Disjoint (E.support α) (extendedFootprint n x)
        · rw [if_neg (not_not.2 hd)]
          exact Finset.sum_nonneg (fun q _ => by split_ifs; exact hb α; exact le_rfl)
        · rw [if_pos hd]
          obtain ⟨q, hq1, hq2⟩ := Finset.not_disjoint_iff.1 hd
          calc E.bound α = (if q ∈ E.support α then E.bound α else 0) := (if_pos hq1).symm
            _ ≤ _ := Finset.single_le_sum (f := fun q => if q ∈ E.support α then E.bound α else 0)
                (fun q' _ => by split_ifs; exact hb α; exact le_rfl) hq2
    _ = ∑ q ∈ extendedFootprint n x, ∑ α, (if q ∈ E.support α then E.bound α else 0) :=
        Finset.sum_comm
    _ ≤ ∑ q ∈ extendedFootprint n x, errorIncidence E := Finset.sum_le_sum (fun q _ => hEI q)
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ext_card]
        push_cast; ring

end CountAux
end ScalablePassiveQRAM.Device

open ScalablePassiveQRAM.Device

local instance countPBSolDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p
local instance countPBSolDecidableEq (a : Type) : DecidableEq a :=
  Classical.decEq a

theorem solution (n : ℕ) (hn : 1 ≤ n) :
    (∀ x : Address n, (footprint n x).card = footprintSize n) ∧
    (∀ Ω : ℝ, 0 ≤ Ω → kappa n Ω ≤ 4 * jStar n Ω) ∧
    jStar n ((length n : ℝ)⁻¹) ≤ 1/2 ∧
    (∀ E : StaticErrors n, branchWeight E ≤ (footprintSize n + 3*n + 3) * errorIncidence E) :=
  ⟨fun x => CountAux.footprint_card n x, fun Ω _ => CountAux.kappa_le n Ω, CountAux.jStar_le n,
    fun E => CountAux.branch_le n E⟩
