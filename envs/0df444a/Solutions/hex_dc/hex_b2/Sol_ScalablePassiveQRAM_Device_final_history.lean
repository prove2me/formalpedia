-- Prove2me | solution 1 for ScalablePassiveQRAM.Device.final_history
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:55:18.967123+00:00
-- url     : https://prove2.me/submissions/005cd7c6-65b7-43d2-bbc5-c80763e4eca4

import Definitions.hex_20.hex_d7.Def_ScalablePassiveQRAM_Device_Energy
import Mathlib

open scoped BigOperators Matrix
set_option synthInstance.maxSize 10000
noncomputable section

namespace ScalablePassiveQRAM.Device
namespace HIST

def exP (p : ExchangePort) (i : Bool) : Operation → Bool := fun op => match op with
  | .exchange r b _ => r == p && b == i
  | _ => false

def rtP (d : ℕ) : Operation → Bool := fun op => match op with
  | .route e _ _ => e == d
  | _ => false

theorem exchanged_eq (n j : ℕ) (p : ExchangePort) (i : Bool) :
    exchanged n j p i = ((schedule n).take j).any (exP p i) := rfl
theorem routeCount_eq (n j d : ℕ) :
    routeCount n j d = ((schedule n).take j).countP (rtP d) := rfl

@[simp] theorem exP_route (p i d dn bt) : exP p i (.route d dn bt) = false := rfl
@[simp] theorem exP_read (p i) : exP p i .read = false := rfl
@[simp] theorem rtP_route (d e dn bt) : rtP d (.route e dn bt) = (e == d) := rfl
@[simp] theorem rtP_read (d) : rtP d .read = false := rfl
@[simp] theorem rtP_ex (d r b e) : rtP d (.exchange r b e) = false := rfl

theorem exP_true {p : ExchangePort} {i : Bool} {op : Operation} :
    exP p i op = true ↔ ∃ d, op = .exchange p i d := by
  cases op with
  | exchange r b d => simp [exP]
  | route => simp
  | read => simp

theorem any_exP {p : ExchangePort} {i : Bool} {l : List Operation} :
    l.any (exP p i) = true ↔ ∃ d, Operation.exchange p i d ∈ l := by
  simp only [List.any_eq_true, exP_true]
  constructor
  · rintro ⟨op, h, d, rfl⟩; exact ⟨d, h⟩
  · rintro ⟨d, h⟩; exact ⟨_, h, d, rfl⟩

def LA (k : ℕ) : List Operation := (List.range k).flatMap load
def LU (n i : ℕ) : List Operation := (List.range i).flatMap (fun t => unload n (n-1-t))

theorem range_reverse_eq (n : ℕ) : (List.range n).reverse = (List.range n).map (fun t => n-1-t) := by
  rw [List.range_eq_range', List.reverse_range']
  simp [List.range_eq_range']

theorem schedule_eq (n : ℕ) : schedule n = LA n ++ query n ++ LU n n := by
  unfold schedule LA LU
  rw [range_reverse_eq, List.flatMap_map]

theorem LA_succ (k : ℕ) : LA (k+1) = LA k ++ load k := by
  simp [LA, List.range_succ, List.flatMap_append]

theorem LU_succ (n i : ℕ) : LU n (i+1) = LU n i ++ unload n (n-1-i) := by
  simp [LU, List.range_succ, List.flatMap_append]

theorem load_len (k : ℕ) : (load k).length = 2*k+2 := by simp [load]; omega
theorem query_len (n : ℕ) : (query n).length = 2*n+3 := by simp [query]; omega
theorem unload_len (n k : ℕ) : (unload n k).length = 2*k+2 := by simp [unload]; omega

theorem mem_load {k : ℕ} {op : Operation} : op ∈ load k ↔
    op = .exchange (.address k) true 0 ∨ (∃ d < k, op = .route d true true) ∨
    op = .exchange (.switch k 0) false k ∨ (∃ d < k, op = .route d false false) := by
  simp [load]; aesop

theorem mem_query {n : ℕ} {op : Operation} : op ∈ query n ↔
    op = .exchange .bus true 0 ∨ (∃ d < n, op = .route d true true) ∨ op = .read ∨
    (∃ d < n, op = .route d false true) ∨ op = .exchange .bus false 0 := by
  simp [query]; aesop

theorem mem_unload {n k : ℕ} {op : Operation} : op ∈ unload n k ↔
    (∃ d < k, op = .route d true false) ∨ op = .exchange (.switch k (visits n k)) true k ∨
    (∃ d < k, op = .route d false true) ∨ op = .exchange (.address k) false 0 := by
  simp [unload]; aesop

theorem mem_LA {k : ℕ} {op : Operation} : op ∈ LA k ↔ ∃ k' < k, op ∈ load k' := by
  simp [LA]

theorem mem_LU {n i : ℕ} {op : Operation} : op ∈ LU n i ↔ ∃ t < i, op ∈ unload n (n-1-t) := by
  simp [LU]

@[simp] theorem mem_LA_addr {k k' d : ℕ} {i : Bool} :
    Operation.exchange (.address k') i d ∈ LA k ↔ i = true ∧ k' < k ∧ d = 0 := by
  simp only [mem_LA, mem_load]; constructor
  · rintro ⟨k'', hk, h⟩; aesop
  · rintro ⟨rfl, h, rfl⟩; exact ⟨k', h, by simp⟩

@[simp] theorem mem_LA_bus {k d : ℕ} {i : Bool} : Operation.exchange .bus i d ∈ LA k ↔ False := by
  simp only [mem_LA, mem_load, iff_false]; aesop

@[simp] theorem mem_LA_sw {k d' r dd : ℕ} {i : Bool} :
    Operation.exchange (.switch d' r) i dd ∈ LA k ↔ i = false ∧ d' < k ∧ r = 0 ∧ dd = d' := by
  simp only [mem_LA, mem_load]; constructor
  · rintro ⟨k'', hk, h⟩; aesop
  · rintro ⟨rfl, h, rfl, rfl⟩; exact ⟨_, h, by simp⟩

@[simp] theorem mem_query_ex {n d : ℕ} {p : ExchangePort} {i : Bool} :
    Operation.exchange p i d ∈ query n ↔ p = .bus ∧ d = 0 := by
  simp only [mem_query]; constructor
  · intro h; aesop
  · rintro ⟨rfl, rfl⟩; cases i <;> simp

@[simp] theorem mem_LU_addr {n t k' d : ℕ} {i : Bool} (ht : t ≤ n) :
    Operation.exchange (.address k') i d ∈ LU n t ↔ i = false ∧ d = 0 ∧ n - t ≤ k' ∧ k' < n := by
  simp only [mem_LU, mem_unload]; constructor
  · rintro ⟨t', ht', h⟩
    rcases h with ⟨_, _, h⟩ | h | ⟨_, _, h⟩ | h <;> simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h; refine ⟨rfl, rfl, ?_, ?_⟩ <;> omega
  · rintro ⟨rfl, rfl, h1, h2⟩
    refine ⟨n-1-k', by omega, ?_⟩
    right; right; right; simp; omega

@[simp] theorem mem_LU_bus {n t d : ℕ} {i : Bool} : Operation.exchange .bus i d ∈ LU n t ↔ False := by
  simp only [mem_LU, mem_unload, iff_false]; aesop

@[simp] theorem mem_LU_sw {n t d' r dd : ℕ} {i : Bool} (ht : t ≤ n) :
    Operation.exchange (.switch d' r) i dd ∈ LU n t ↔
      i = true ∧ r = visits n d' ∧ dd = d' ∧ n - t ≤ d' ∧ d' < n := by
  simp only [mem_LU, mem_unload]; constructor
  · rintro ⟨t', ht', h⟩
    rcases h with ⟨_, _, h⟩ | h | ⟨_, _, h⟩ | h <;> simp at h
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h; refine ⟨rfl, rfl, rfl, ?_, ?_⟩ <;> omega
  · rintro ⟨rfl, rfl, rfl, h1, h2⟩
    refine ⟨n-1-dd, by omega, ?_⟩
    right; left
    have e : n - 1 - (n - 1 - dd) = dd := by omega
    simp [e]

theorem countP_rt_range_map (d m : ℕ) (dn bt : Bool) :
    ((List.range m).map (fun e => Operation.route e dn bt)).countP (rtP d) =
      if d < m then 1 else 0 := by
  rw [List.countP_map]
  have : (rtP d ∘ fun e => Operation.route e dn bt) = (· == d) := by
    funext e; simp
  rw [this, ← List.count, List.count_range]

theorem countP_rt_range_rev_map (d m : ℕ) (dn bt : Bool) :
    ((List.range m).reverse.map (fun e => Operation.route e dn bt)).countP (rtP d) =
      if d < m then 1 else 0 := by
  rw [List.countP_map, List.countP_reverse, ← List.countP_map, countP_rt_range_map]

theorem countP_rt_load (d k : ℕ) : (load k).countP (rtP d) = if d < k then 2 else 0 := by
  simp only [load, List.countP_append, List.countP_singleton, rtP_ex, countP_rt_range_rev_map, countP_rt_range_map]
  split_ifs <;> simp_all

theorem countP_rt_query (d n : ℕ) : (query n).countP (rtP d) = if d < n then 2 else 0 := by
  simp only [query, List.countP_append, List.countP_singleton, rtP_ex, rtP_read, countP_rt_range_rev_map, countP_rt_range_map]
  split_ifs <;> simp_all

theorem countP_rt_unload (d n k : ℕ) : (unload n k).countP (rtP d) = if d < k then 2 else 0 := by
  simp only [unload, List.countP_append, List.countP_singleton, rtP_ex, countP_rt_range_rev_map, countP_rt_range_map]
  split_ifs <;> simp_all

theorem countP_rt_LA (d k : ℕ) : (LA k).countP (rtP d) = 2 * (k - (d+1)) := by
  induction k with
  | zero => simp [LA]
  | succ k ih =>
    rw [LA_succ, List.countP_append, ih, countP_rt_load]
    split_ifs <;> omega

theorem countP_rt_LU (d n t : ℕ) (ht : t ≤ n) : (LU n t).countP (rtP d) = 2 * min t (n - (d+1)) := by
  induction t with
  | zero => simp [LU]
  | succ t ih =>
    rw [LU_succ, List.countP_append, ih (by omega), countP_rt_unload]
    split_ifs <;> omega

theorem load_eq (k : ℕ) : load k = Operation.exchange (.address k) true 0 ::
    ((List.range k).map (fun e => Operation.route e true true) ++
    Operation.exchange (.switch k 0) false k ::
    (List.range k).map (fun t => Operation.route (k-1-t) false false)) := by
  simp [load, range_reverse_eq]

theorem load_pos (k i : ℕ) (hi : i < 2*k+2) :
  (i = 0 ∧ (load k).take i = [] ∧ (load k)[i]? = some (.exchange (.address k) true 0)) ∨
  (∃ d < k, i = 1+d ∧ (load k).take i = .exchange (.address k) true 0 ::
      (List.range d).map (fun e => .route e true true) ∧ (load k)[i]? = some (.route d true true)) ∨
  (i = k+1 ∧ (load k).take i = .exchange (.address k) true 0 ::
      (List.range k).map (fun e => .route e true true) ∧
      (load k)[i]? = some (.exchange (.switch k 0) false k)) ∨
  (∃ t < k, i = k+2+t ∧ (load k).take i = .exchange (.address k) true 0 ::
      ((List.range k).map (fun e => .route e true true) ++ .exchange (.switch k 0) false k ::
      (List.range t).map (fun t' => .route (k-1-t') false false)) ∧
      (load k)[i]? = some (.route (k-1-t) false false)) := by
  rw [load_eq]
  rcases Nat.lt_or_ge i 1 with h | h
  · left; refine ⟨by omega, ?_⟩; obtain rfl : i = 0 := by omega
    simp
  rcases Nat.lt_or_ge i (k+1) with h' | h'
  · right; left
    obtain ⟨d, rfl⟩ : ∃ d, i = 1 + d := ⟨i - 1, by omega⟩
    refine ⟨d, by omega, rfl, ?_, ?_⟩
    · rw [Nat.add_comm, List.take_succ_cons, List.take_append_of_le_length (by simp; omega)]
      simp only [List.cons.injEq, true_and]
      rw [← List.map_take, List.take_range, Nat.min_eq_left (by omega)]
    · rw [Nat.add_comm, List.getElem?_cons_succ, List.getElem?_append_left (by simp; omega)]
      simp [List.getElem?_range (by omega : d < k)]
  rcases Nat.lt_or_ge i (k+2) with h'' | h''
  · right; right; left
    obtain rfl : i = k + 1 := by omega
    refine ⟨rfl, ?_, ?_⟩
    · rw [List.take_succ_cons, List.take_append_of_le_length (by simp)]
      simp
    · rw [List.getElem?_cons_succ, List.getElem?_append_right (by simp)]
      simp
  · right; right; right
    obtain ⟨t, rfl⟩ : ∃ t, i = k + 2 + t := ⟨i - (k+2), by omega⟩
    refine ⟨t, by omega, rfl, ?_, ?_⟩
    · rw [show k + 2 + t = (k + 1 + t) + 1 by omega, List.take_succ_cons,
        List.take_append]
      simp only [List.cons.injEq, true_and, List.length_map, List.length_range]
      rw [show k+1+t-k = t+1 by omega, List.take_succ_cons, List.take_of_length_le (by simp; omega),
        ← List.map_take, List.take_range, Nat.min_eq_left (by omega)]
    · rw [show k + 2 + t = (k + 1 + t) + 1 by omega, List.getElem?_cons_succ,
        List.getElem?_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range]
      rw [show k+1+t-k = t+1 by omega, List.getElem?_cons_succ]
      simp [List.getElem?_range (by omega : t < k)]

theorem query_eq (n : ℕ) : query n = Operation.exchange .bus true 0 ::
    ((List.range n).map (fun e => Operation.route e true true) ++ Operation.read ::
    ((List.range n).map (fun t => Operation.route (n-1-t) false true) ++
      [Operation.exchange .bus false 0])) := by
  simp [query, range_reverse_eq]

theorem query_pos (n i : ℕ) (hi : i < 2*n+3) :
  (i = 0 ∧ (query n).take i = [] ∧ (query n)[i]? = some (.exchange .bus true 0)) ∨
  (∃ d < n, i = 1+d ∧ (query n).take i = .exchange .bus true 0 ::
      (List.range d).map (fun e => .route e true true) ∧ (query n)[i]? = some (.route d true true)) ∨
  (i = n+1 ∧ (query n).take i = .exchange .bus true 0 ::
      (List.range n).map (fun e => .route e true true) ∧ (query n)[i]? = some .read) ∨
  (∃ t < n, i = n+2+t ∧ (query n).take i = .exchange .bus true 0 ::
      ((List.range n).map (fun e => .route e true true) ++ .read ::
      (List.range t).map (fun t' => .route (n-1-t') false true)) ∧
      (query n)[i]? = some (.route (n-1-t) false true)) ∨
  (i = 2*n+2 ∧ (query n).take i = .exchange .bus true 0 ::
      ((List.range n).map (fun e => .route e true true) ++ .read ::
      (List.range n).map (fun t' => .route (n-1-t') false true)) ∧
      (query n)[i]? = some (.exchange .bus false 0)) := by
  rw [query_eq]
  rcases Nat.lt_or_ge i 1 with h | h
  · left; refine ⟨by omega, ?_⟩; obtain rfl : i = 0 := by omega
    simp
  rcases Nat.lt_or_ge i (n+1) with h' | h'
  · right; left
    obtain ⟨d, rfl⟩ : ∃ d, i = 1 + d := ⟨i - 1, by omega⟩
    refine ⟨d, by omega, rfl, ?_, ?_⟩
    · rw [Nat.add_comm, List.take_succ_cons, List.take_append_of_le_length (by simp; omega)]
      simp only [List.cons.injEq, true_and]
      rw [← List.map_take, List.take_range, Nat.min_eq_left (by omega)]
    · rw [Nat.add_comm, List.getElem?_cons_succ, List.getElem?_append_left (by simp; omega)]
      simp [List.getElem?_range (by omega : d < n)]
  rcases Nat.lt_or_ge i (n+2) with h'' | h''
  · right; right; left
    obtain rfl : i = n + 1 := by omega
    refine ⟨rfl, ?_, ?_⟩
    · rw [List.take_succ_cons, List.take_append_of_le_length (by simp)]
      simp
    · rw [List.getElem?_cons_succ, List.getElem?_append_right (by simp)]
      simp
  rcases Nat.lt_or_ge i (2*n+2) with h3 | h3
  · right; right; right; left
    obtain ⟨t, rfl⟩ : ∃ t, i = n + 2 + t := ⟨i - (n+2), by omega⟩
    refine ⟨t, by omega, rfl, ?_, ?_⟩
    · rw [show n + 2 + t = (n + 1 + t) + 1 by omega, List.take_succ_cons, List.take_append]
      simp only [List.cons.injEq, true_and, List.length_map, List.length_range]
      rw [show n+1+t-n = t+1 by omega, List.take_succ_cons, List.take_of_length_le (by simp; omega),
        List.take_append_of_le_length (by simp; omega),
        ← List.map_take, List.take_range, Nat.min_eq_left (by omega)]
    · rw [show n + 2 + t = (n + 1 + t) + 1 by omega, List.getElem?_cons_succ,
        List.getElem?_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range]
      rw [show n+1+t-n = t+1 by omega, List.getElem?_cons_succ,
        List.getElem?_append_left (by simp; omega)]
      simp [List.getElem?_range (by omega : t < n)]
  · right; right; right; right
    obtain rfl : i = 2 * n + 2 := by omega
    refine ⟨rfl, ?_, ?_⟩
    · rw [show 2 * n + 2 = (n + 1 + n) + 1 by omega, List.take_succ_cons, List.take_append]
      simp only [List.cons.injEq, true_and, List.length_map, List.length_range]
      rw [show n+1+n-n = n+1 by omega, List.take_succ_cons, List.take_of_length_le (by simp),
        List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    · rw [show 2 * n + 2 = (n + 1 + n) + 1 by omega, List.getElem?_cons_succ,
        List.getElem?_append_right (by simp)]
      simp only [List.length_map, List.length_range]
      rw [show n+1+n-n = n+1 by omega, List.getElem?_cons_succ,
        List.getElem?_append_right (by simp)]
      simp

theorem unload_eq (n k : ℕ) : unload n k =
    (List.range k).map (fun e => Operation.route e true false) ++
    Operation.exchange (.switch k (visits n k)) true k ::
    ((List.range k).map (fun t => Operation.route (k-1-t) false true) ++
      [Operation.exchange (.address k) false 0]) := by
  simp [unload, range_reverse_eq]

theorem unload_pos (n k i : ℕ) (hi : i < 2*k+2) :
  (∃ d < k, i = d ∧ (unload n k).take i = (List.range d).map (fun e => .route e true false) ∧
      (unload n k)[i]? = some (.route d true false)) ∨
  (i = k ∧ (unload n k).take i = (List.range k).map (fun e => .route e true false) ∧
      (unload n k)[i]? = some (.exchange (.switch k (visits n k)) true k)) ∨
  (∃ t < k, i = k+1+t ∧ (unload n k).take i = (List.range k).map (fun e => .route e true false) ++
      .exchange (.switch k (visits n k)) true k ::
      (List.range t).map (fun t' => .route (k-1-t') false true) ∧
      (unload n k)[i]? = some (.route (k-1-t) false true)) ∨
  (i = 2*k+1 ∧ (unload n k).take i = (List.range k).map (fun e => .route e true false) ++
      .exchange (.switch k (visits n k)) true k ::
      (List.range k).map (fun t' => .route (k-1-t') false true) ∧
      (unload n k)[i]? = some (.exchange (.address k) false 0)) := by
  rw [unload_eq]
  rcases Nat.lt_or_ge i k with h | h
  · left
    refine ⟨i, h, rfl, ?_, ?_⟩
    · rw [List.take_append_of_le_length (by simp; omega), ← List.map_take, List.take_range,
        Nat.min_eq_left (by omega)]
    · rw [List.getElem?_append_left (by simp; omega)]
      simp [List.getElem?_range h]
  rcases Nat.lt_or_ge i (k+1) with h' | h'
  · right; left
    obtain rfl : i = k := by omega
    refine ⟨rfl, ?_, ?_⟩
    · rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    · rw [List.getElem?_append_right (by simp)]
      simp
  rcases Nat.lt_or_ge i (2*k+1) with h3 | h3
  · right; right; left
    obtain ⟨t, rfl⟩ : ∃ t, i = k + 1 + t := ⟨i - (k+1), by omega⟩
    refine ⟨t, by omega, rfl, ?_, ?_⟩
    · rw [List.take_append]
      simp only [List.length_map, List.length_range]
      rw [List.take_of_length_le (by simp; omega), show k+1+t-k = t+1 by omega, List.take_succ_cons,
        List.take_append_of_le_length (by simp; omega),
        ← List.map_take, List.take_range, Nat.min_eq_left (by omega)]
    · rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range]
      rw [show k+1+t-k = t+1 by omega, List.getElem?_cons_succ,
        List.getElem?_append_left (by simp; omega)]
      simp [List.getElem?_range (by omega : t < k)]
  · right; right; right
    obtain rfl : i = 2 * k + 1 := by omega
    refine ⟨rfl, ?_, ?_⟩
    · rw [List.take_append]
      simp only [List.length_map, List.length_range]
      rw [List.take_of_length_le (by simp; omega), show 2*k+1-k = k+1 by omega, List.take_succ_cons,
        List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    · rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range]
      rw [show 2*k+1-k = k+1 by omega, List.getElem?_cons_succ,
        List.getElem?_append_right (by simp)]
      simp

theorem flatMap_index {α : Type} (f : ℕ → List α) (m j : ℕ)
    (hj : j < ((List.range m).flatMap f).length) :
    ∃ k < m, ∃ i < (f k).length,
      ((List.range m).flatMap f).take j = (List.range k).flatMap f ++ (f k).take i ∧
      ((List.range m).flatMap f)[j]? = (f k)[i]? := by
  induction m with
  | zero => simp at hj
  | succ m ih =>
    have e : (List.range (m+1)).flatMap f = (List.range m).flatMap f ++ f m := by
      simp [List.range_succ, List.flatMap_append]
    rw [e] at hj ⊢
    rcases Nat.lt_or_ge j ((List.range m).flatMap f).length with h | h
    · obtain ⟨k, hk, i, hi, h1, h2⟩ := ih h
      refine ⟨k, by omega, i, hi, ?_, ?_⟩
      · rw [List.take_append_of_le_length h.le, h1]
      · rw [List.getElem?_append_left h, h2]
    · refine ⟨m, by omega, j - ((List.range m).flatMap f).length, ?_, ?_, ?_⟩
      · rw [List.length_append] at hj; omega
      · rw [List.take_append, List.take_of_length_le h]
      · rw [List.getElem?_append_right h]

end HIST
end ScalablePassiveQRAM.Device

namespace ScalablePassiveQRAM.Device
namespace HIST

def bitOf (n : ℕ) (x : Address n) (b : Bool) : ExchangePort → Bool
  | .address k => bits n x k
  | .bus => b
  | .switch d _ => bits n x d

def fStep (n : ℕ) (x : Address n) (b : Bool) (D : Database n) (s : Fin 3) (op : Operation) : Fin 3 :=
  match op with
  | .exchange r into _ => if into then bitFlavor (bitOf n x b r) else 0
  | .route _ _ _ => s
  | .read => bitFlavor (xor (s == 2) (D x))

def flavL (n : ℕ) (x : Address n) (b : Bool) (D : Database n) (l : List Operation) : Fin 3 :=
  l.foldl (fStep n x b D) 0

def depL (n : ℕ) (l : List Operation) : ℕ := (l.getLast?.map (Operation.targetDepth n)).getD 0

theorem foldl_fStep_route_map (n : ℕ) (x : Address n) (b : Bool) (D : Database n)
    (l : List ℕ) (g : ℕ → ℕ) (dn bt : Bool) (s : Fin 3) :
    (l.map fun e => Operation.route (g e) dn bt).foldl (fStep n x b D) s = s := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.foldl_cons]; rw [ih]; rfl

theorem foldl_fStep_route_map' (n : ℕ) (x : Address n) (b : Bool) (D : Database n)
    (l : List ℕ) (dn bt : Bool) (s : Fin 3) :
    (l.map fun e => Operation.route e dn bt).foldl (fStep n x b D) s = s :=
  foldl_fStep_route_map n x b D l id dn bt s

theorem flavL_append (n : ℕ) (x : Address n) (b : Bool) (D : Database n) (l1 l2 : List Operation) :
    flavL n x b D (l1 ++ l2) = l2.foldl (fStep n x b D) (flavL n x b D l1) := by
  simp [flavL, List.foldl_append]

theorem foldl_fStep_load (n : ℕ) (x : Address n) (b : Bool) (D : Database n) (k : ℕ) (s : Fin 3) :
    (load k).foldl (fStep n x b D) s = 0 := by
  rw [load_eq]
  simp only [List.foldl_cons, List.foldl_append, foldl_fStep_route_map', foldl_fStep_route_map]
  rfl

theorem foldl_fStep_unload (n : ℕ) (x : Address n) (b : Bool) (D : Database n) (k : ℕ) (s : Fin 3) :
    (unload n k).foldl (fStep n x b D) s = 0 := by
  rw [unload_eq]
  simp only [List.foldl_cons, List.foldl_append, foldl_fStep_route_map', foldl_fStep_route_map,
    List.foldl_nil]
  rfl

theorem foldl_fStep_query (n : ℕ) (x : Address n) (b : Bool) (D : Database n) (s : Fin 3) :
    (query n).foldl (fStep n x b D) s = 0 := by
  rw [query_eq]
  simp only [List.foldl_cons, List.foldl_append, foldl_fStep_route_map', foldl_fStep_route_map,
    List.foldl_nil]
  rfl

theorem flavL_LA (n : ℕ) (x : Address n) (b : Bool) (D : Database n) (k : ℕ) :
    flavL n x b D (LA k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [LA_succ, flavL_append, foldl_fStep_load]

theorem flavL_LU (n : ℕ) (x : Address n) (b : Bool) (D : Database n) (t : ℕ) :
    flavL n x b D (LA n ++ query n ++ LU n t) = 0 := by
  induction t with
  | zero => simp [LU, flavL_append, foldl_fStep_query]
  | succ t ih => rw [LU_succ, ← List.append_assoc, flavL_append, foldl_fStep_unload]

theorem depL_append_ne_nil (n : ℕ) (l1 l2 : List Operation) (h : l2 ≠ []) :
    depL n (l1 ++ l2) = depL n l2 := by
  obtain ⟨a, ha⟩ : ∃ a, l2.getLast? = some a := by
    cases h' : l2.getLast? with
    | none => simp at h'; exact absurd h' h
    | some a => exact ⟨a, rfl⟩
  simp [depL, List.getLast?_append, ha]

theorem depL_append_singleton (n : ℕ) (l : List Operation) (a : Operation) :
    depL n (l ++ [a]) = a.targetDepth n := by
  simp [depL]

theorem depL_cons (n : ℕ) (a : Operation) (l : List Operation) :
    depL n (a :: l) = if l = [] then a.targetDepth n else depL n l := by
  split_ifs with h
  · subst h; simp [depL]
  · rw [show a :: l = [a] ++ l from rfl, depL_append_ne_nil n _ _ h]

theorem depL_append_map_range (n : ℕ) (l : List Operation) (f : ℕ → Operation) (m : ℕ) :
    depL n (l ++ (List.range m).map f) = if m = 0 then depL n l else (f (m-1)).targetDepth n := by
  split_ifs with h
  · subst h; simp
  · rw [depL_append_ne_nil n _ _ (by simp; omega)]
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp [depL, List.range_succ]

theorem depL_cons_map_range (n : ℕ) (a : Operation) (f : ℕ → Operation) (m : ℕ) :
    depL n (a :: (List.range m).map f) = if m = 0 then a.targetDepth n else (f (m-1)).targetDepth n := by
  rw [show a :: (List.range m).map f = [a] ++ (List.range m).map f from rfl, depL_append_map_range]
  simp [depL]

theorem depL_LA (n k : ℕ) : depL n (LA k) = 0 := by
  cases k with
  | zero => simp [LA, depL]
  | succ k =>
    rw [LA_succ, depL_append_ne_nil n _ _ (by simp [load])]
    rw [load_eq, depL_cons, if_neg (by simp)]
    rw [depL_append_ne_nil n _ _ (by simp), depL_cons_map_range]
    split_ifs with h <;> simp [Operation.targetDepth, h]

theorem depL_LU (n t : ℕ) : depL n (LA n ++ query n ++ LU n t) = 0 := by
  cases t with
  | zero =>
    simp only [LU, List.range_zero, List.flatMap_nil, List.append_nil]
    rw [depL_append_ne_nil n _ _ (by simp [query])]
    simp only [query]; rw [depL_append_singleton]; rfl
  | succ t =>
    rw [LU_succ, ← List.append_assoc, depL_append_ne_nil n _ _ (by simp [unload])]
    simp only [unload]; rw [depL_append_singleton]; rfl

theorem depL_LU' (n t : ℕ) : depL n (LA n ++ (query n ++ LU n t)) = 0 := by
  rw [← List.append_assoc]; exact depL_LU n t

theorem countP_rt_up (d k t : ℕ) (dn bt : Bool) (ht : t ≤ k) :
    ((List.range t).map (fun t' => Operation.route (k-1-t') dn bt)).countP (rtP d) =
      if k - t ≤ d ∧ d < k then 1 else 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ, List.map_append, List.countP_append, ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.countP_cons, List.countP_nil, rtP_route]
    by_cases h : k - 1 - t = d
    · simp [h]; split_ifs <;> omega
    · simp [h]; split_ifs <;> omega

theorem advance_fst (n j : ℕ) (x : Address n) (b : Bool) (D : Database n) (st : Fin 3 × Basis n)
    (op : Operation) (hop : (schedule n)[j]? = some op) :
    (advance n j x b D st).1 = fStep n x b D st.1 op := by
  unfold advance
  simp only [hop]
  cases op with
  | exchange r into d => cases r <;> cases into <;> rfl
  | route d dn bt => rfl
  | read => rfl

def OK (n : ℕ) (x : Address n) (b : Bool) (D : Database n) (pre : List Operation) :
    Operation → Prop
  | .exchange (.address k) true d => k < n ∧ (∀ e, Operation.exchange (.address k) true e ∉ pre) ∧
      (∀ e, Operation.exchange (.address k) false e ∉ pre) ∧ flavL n x b D pre = 0 ∧ depL n pre = d
  | .exchange (.address k) false d => k < n ∧ (∃ e, Operation.exchange (.address k) true e ∈ pre) ∧
      (∀ e, Operation.exchange (.address k) false e ∉ pre) ∧
      flavL n x b D pre = bitFlavor (bits n x k) ∧ depL n pre = d
  | .exchange .bus true d => (∀ e, Operation.exchange .bus true e ∉ pre) ∧
      (∀ e, Operation.exchange .bus false e ∉ pre) ∧ flavL n x b D pre = 0 ∧ depL n pre = d
  | .exchange .bus false d => (∃ e, Operation.exchange .bus true e ∈ pre) ∧
      (∀ e, Operation.exchange .bus false e ∉ pre) ∧
      flavL n x b D pre = bitFlavor (xor b (D x)) ∧ depL n pre = d
  | .exchange (.switch k r) false d => k < n ∧ r = 0 ∧ d = k ∧
      (∀ e, Operation.exchange (.switch k 0) false e ∉ pre) ∧
      (∀ e, Operation.exchange (.switch k (visits n k)) true e ∉ pre) ∧
      pre.countP (rtP k) = 0 ∧ flavL n x b D pre = bitFlavor (bits n x k) ∧ depL n pre = d
  | .exchange (.switch k r) true d => k < n ∧ r = visits n k ∧ d = k ∧
      (∃ e, Operation.exchange (.switch k 0) false e ∈ pre) ∧
      (∀ e, Operation.exchange (.switch k (visits n k)) true e ∉ pre) ∧
      pre.countP (rtP k) = visits n k ∧ flavL n x b D pre = 0 ∧ depL n pre = d
  | .route d down bit => d < n ∧ (∃ e, Operation.exchange (.switch d 0) false e ∈ pre) ∧
      (∀ e, Operation.exchange (.switch d (visits n d)) true e ∉ pre) ∧
      pre.countP (rtP d) < visits n d ∧ flavL n x b D pre ∈ flavors bit ∧
      depL n pre = (if down then d else d+1)
  | .read => flavL n x b D pre = bitFlavor b ∧ depL n pre = n

theorem bitFlavor_mem (c : Bool) : bitFlavor c ∈ flavors true := by
  cases c <;> simp [bitFlavor, flavors]

theorem bitFlavor_beq_two (c : Bool) : (bitFlavor c == 2) = c := by
  cases c <;> rfl

theorem ok_all (n : ℕ) (hn : 1 ≤ n) (x : Address n) (b : Bool) (D : Database n) (j : ℕ)
    (hj : j < length n) :
    ∃ op, (schedule n)[j]? = some op ∧ OK n x b D ((schedule n).take j) op := by
  unfold length at hj
  rw [schedule_eq] at hj ⊢
  rcases Nat.lt_or_ge j (LA n).length with h | h
  · rw [List.append_assoc, List.getElem?_append_left h, List.take_append_of_le_length h.le]
    obtain ⟨k, hk, i, hi, ht, hg⟩ := flatMap_index load n j h
    change (LA n).take j = LA k ++ (load k).take i at ht
    change (LA n)[j]? = (load k)[i]? at hg
    rw [ht, hg]
    rw [load_len] at hi
    rcases load_pos k i hi with ⟨rfl, h1, h2⟩ | ⟨d, hd, rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ |
      ⟨t, ht', rfl, h1, h2⟩ <;> rw [h1, h2] <;> refine ⟨_, rfl, ?_⟩ <;> simp only [OK]
    · simp [flavL_LA, depL_LA, hk]
    · refine ⟨by omega, ⟨d, by simp; omega⟩, by simp, ?_, ?_, ?_⟩
      · simp only [List.countP_append, List.countP_cons, rtP_ex, countP_rt_LA, countP_rt_range_map]
        simp [visits]; omega
      · simp only [flavL_append, flavL_LA, List.foldl_cons, foldl_fStep_route_map']
        exact bitFlavor_mem _
      · rw [depL_append_ne_nil _ _ _ (by simp), depL_cons_map_range]
        split_ifs <;> simp [Operation.targetDepth] <;> omega
    · refine ⟨hk, by simp, by simp, by simp, by simp, ?_, ?_, ?_⟩
      · simp only [List.countP_append, List.countP_cons, rtP_ex, countP_rt_LA, countP_rt_range_map]
        simp
      · simp only [flavL_append, flavL_LA, List.foldl_cons, foldl_fStep_route_map']; rfl
      · rw [depL_append_ne_nil _ _ _ (by simp), depL_cons_map_range]
        split_ifs <;> simp [Operation.targetDepth] <;> omega
    · refine ⟨by omega, ⟨k-1-t, by simp; omega⟩, by simp, ?_, ?_, ?_⟩
      · simp only [List.countP_append, List.countP_cons, rtP_ex, countP_rt_LA, countP_rt_range_map,
          countP_rt_up _ _ _ _ _ ht'.le]
        simp only [visits]; split_ifs <;> omega
      · simp only [flavL_append, flavL_LA, List.foldl_cons, List.foldl_append,
          foldl_fStep_route_map', foldl_fStep_route_map]
        simp [fStep, flavors]
      · rw [depL_append_ne_nil _ _ _ (by simp), depL_cons, if_neg (by simp),
          depL_append_ne_nil _ _ _ (by simp), depL_cons_map_range]
        simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> simp [Operation.targetDepth] <;> omega
  rcases Nat.lt_or_ge j ((LA n).length + (query n).length) with h' | h'
  · rw [List.append_assoc, List.getElem?_append_right h, List.getElem?_append_left (by omega),
      List.take_append, List.take_of_length_le h, List.take_append_of_le_length (by omega)]
    have hi : j - (LA n).length < 2*n+3 := by rw [← query_len]; omega
    rcases query_pos n _ hi with ⟨h0, h1, h2⟩ | ⟨d, hd, h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
      ⟨t, ht', h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> rw [h1, h2] <;> refine ⟨_, rfl, ?_⟩ <;> simp only [OK]
    · simp [flavL_LA, depL_LA]
    · refine ⟨hd, ⟨d, by simp; omega⟩, by simp, ?_, ?_, ?_⟩
      · simp only [List.countP_append, List.countP_cons, rtP_ex, countP_rt_LA, countP_rt_range_map]
        simp [visits]; omega
      · simp only [flavL_append, flavL_LA, List.foldl_cons, foldl_fStep_route_map']
        exact bitFlavor_mem _
      · rw [depL_append_ne_nil _ _ _ (by simp), depL_cons_map_range]
        split_ifs <;> simp [Operation.targetDepth] <;> omega
    · refine ⟨?_, ?_⟩
      · simp only [flavL_append, flavL_LA, List.foldl_cons, foldl_fStep_route_map']; rfl
      · rw [depL_append_ne_nil _ _ _ (by simp), depL_cons_map_range]
        split_ifs <;> simp [Operation.targetDepth] <;> omega
    · refine ⟨by omega, ⟨n-1-t, by simp; omega⟩, by simp, ?_, ?_, ?_⟩
      · simp only [List.countP_append, List.countP_cons, rtP_ex, rtP_read, countP_rt_LA,
          countP_rt_range_map, countP_rt_up _ _ _ _ _ ht'.le]
        simp only [visits, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; split_ifs <;> omega
      · simp only [flavL_append, flavL_LA, List.foldl_cons, List.foldl_append,
          foldl_fStep_route_map', foldl_fStep_route_map]
        exact bitFlavor_mem _
      · rw [depL_append_ne_nil _ _ _ (by simp), depL_cons, if_neg (by simp),
          depL_append_ne_nil _ _ _ (by simp), depL_cons_map_range]
        simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> simp [Operation.targetDepth] <;> omega
    · refine ⟨⟨0, by simp⟩, by simp, ?_, ?_⟩
      · simp only [flavL_append, flavL_LA, List.foldl_cons, List.foldl_append,
          foldl_fStep_route_map', foldl_fStep_route_map]
        simp [fStep, bitOf, bitFlavor_beq_two]
      · rw [depL_append_ne_nil _ _ _ (by simp), depL_cons, if_neg (by simp),
          depL_append_ne_nil _ _ _ (by simp), depL_cons_map_range]
        split_ifs <;> simp [Operation.targetDepth] <;> omega
  · have h'' : (LA n ++ query n).length ≤ j := by simp; omega
    rw [List.getElem?_append_right h'', List.take_append, List.take_of_length_le h'']
    obtain ⟨t, ht, i, hi, ht2, hg⟩ := flatMap_index (fun t => unload n (n-1-t)) n
      (j - (LA n ++ query n).length) (by
        have : j - (LA n ++ query n).length < (LU n n).length := by
          simp only [List.length_append] at hj ⊢; omega
        exact this)
    change (LU n n).take _ = LU n t ++ (unload n (n-1-t)).take i at ht2
    change (LU n n)[_]? = (unload n (n-1-t))[i]? at hg
    rw [ht2, hg, ← List.append_assoc]
    rw [unload_len] at hi
    have htn : t ≤ n := ht.le
    rcases unload_pos n (n-1-t) i hi with ⟨d, hd, h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
      ⟨t', ht', h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> rw [h1, h2] <;> refine ⟨_, rfl, ?_⟩ <;> simp only [OK]
    · refine ⟨by omega, ⟨d, by simp; omega⟩, ?_, ?_, ?_, ?_⟩
      · intro e; simp [mem_LU_sw htn]; omega
      · simp only [List.countP_append, countP_rt_LA, countP_rt_query, countP_rt_LU _ _ _ htn,
          countP_rt_range_map]
        rw [Nat.min_eq_left (by omega)]
        simp only [visits]; split_ifs <;> omega
      · rw [flavL_append, foldl_fStep_route_map', flavL_LU]; simp [flavors]
      · rw [depL_append_map_range]
        split_ifs <;> simp [Operation.targetDepth, depL_LU'] <;> omega
    · refine ⟨by omega, by simp, by simp, ⟨n-1-t, by simp; omega⟩, ?_, ?_, ?_, ?_⟩
      · intro e; simp [mem_LU_sw htn]; omega
      · simp only [List.countP_append, countP_rt_LA, countP_rt_query, countP_rt_LU _ _ _ htn,
          countP_rt_range_map]
        rw [Nat.min_eq_left (by omega)]
        simp only [visits]; split_ifs <;> omega
      · rw [flavL_append, foldl_fStep_route_map', flavL_LU]
      · rw [depL_append_map_range]
        split_ifs <;> simp [Operation.targetDepth, depL_LU'] <;> omega
    · refine ⟨by omega, ⟨n-1-t-1-t', by simp; omega⟩, ?_, ?_, ?_, ?_⟩
      · intro e; simp [mem_LU_sw htn]; omega
      · simp only [List.countP_append, List.countP_cons, rtP_ex, countP_rt_LA, countP_rt_query,
          countP_rt_LU _ _ _ htn, countP_rt_range_map, countP_rt_up _ _ _ _ _ ht'.le]
        rw [Nat.min_eq_left (by omega)]
        simp only [visits, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; split_ifs <;> omega
      · simp only [flavL_append, flavL_LU, List.foldl_cons, List.foldl_append,
          foldl_fStep_route_map', foldl_fStep_route_map]
        exact bitFlavor_mem _
      · rw [depL_append_ne_nil _ _ _ (by simp), depL_append_ne_nil _ _ _ (by simp),
          depL_cons_map_range]
        simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> simp [Operation.targetDepth] <;> omega
    · refine ⟨by omega, ⟨0, by simp; omega⟩, ?_, ?_, ?_⟩
      · intro e; simp [mem_LU_addr htn]; omega
      · simp only [flavL_append, flavL_LU, List.foldl_cons, List.foldl_append,
          foldl_fStep_route_map', foldl_fStep_route_map]
        rfl
      · rw [depL_append_ne_nil _ _ _ (by simp), depL_append_ne_nil _ _ _ (by simp),
          depL_cons_map_range]
        split_ifs <;> simp [Operation.targetDepth] <;> omega

end HIST
end ScalablePassiveQRAM.Device

namespace ScalablePassiveQRAM.Device
namespace HIST

local instance histCfgDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance histCfgDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

def V (n j : ℕ) (x : Address n) (b : Bool) (D : Database n) (s : Fin 3) : Basis n := fun q =>
  match q with
  | .inl pc => portContents n j x b D pc
  | .inr (.inl (.inl ⟨k, v, c⟩)) => decide (k.val = j ∧ v = (fun i => bits n x i.val) ∧ c = s)
  | .inr (.inl (.inr sw)) => switchContents n j x sw
  | .inr (.inr a) => D a

theorem carrierQ_eq {n j : ℕ} (hj : j ≤ length n) (p : ℕ → Bool) (s : Fin 3) :
    carrierQ n j p s = Sum.inr (Sum.inl (Sum.inl ⟨⟨j, by omega⟩, (fun i => p i.val, s)⟩)) := by
  have key : ∀ (a c : ℕ) (ha : a < length n + 1) (hc : c < length n + 1), a = c →
      (Sum.inr (Sum.inl (Sum.inl ⟨⟨a,ha⟩, (fun i => p i.val, s)⟩)) : Qubit n) =
      Sum.inr (Sum.inl (Sum.inl ⟨⟨c,hc⟩, (fun i => p i.val, s)⟩)) := by
    rintro a c ha hc rfl; rfl
  exact key _ _ _ _ (Nat.mod_eq_of_lt (by omega))

theorem carrier_eq_iff {n j : ℕ} (hj : j ≤ length n) (p : ℕ → Bool) (s : Fin 3)
    (k : Fin (length n + 1)) (v : Fin (layerDepth n k) → Bool) (c : Fin 3) :
    (Sum.inr (Sum.inl (Sum.inl ⟨k, (v, c)⟩)) : Qubit n) = carrierQ n j p s ↔
      k.val = j ∧ v = (fun i => p i.val) ∧ c = s := by
  rw [carrierQ_eq hj]
  rcases k with ⟨k, hk⟩
  simp only [Sum.inr.injEq, Sum.inl.injEq]
  constructor
  · intro h
    rw [Sigma.mk.inj_iff] at h
    obtain ⟨h1, h2⟩ := h
    simp only [Fin.mk.injEq] at h1
    subst h1
    have h3 := Prod.ext_iff.mp (eq_of_heq h2)
    exact ⟨rfl, h3.1, h3.2⟩
  · rintro ⟨h1, h2, h3⟩
    subst h1 h2 h3
    rfl

theorem portQ_eq_iff {n k : ℕ} (hk : k ≤ n) (c : Bool) (k' : Fin (n+1)) (c' : Bool) :
    (Sum.inl (k', c') : Qubit n) = portQ n k c ↔ k'.val = k ∧ c' = c := by
  unfold portQ
  simp [Fin.ext_iff, Nat.mod_eq_of_lt (show k < n + 1 by omega)]

theorem switchQ_some {n d : ℕ} (hd : d < n) (r : ℕ) (hr : r ≤ visits n d) (p : ℕ → Bool) (c : Bool) :
    switchQ n d r p c = some (Sum.inr (Sum.inl (Sum.inr ⟨⟨d, hd⟩, (fun i => p i.val, ⟨r, Nat.lt_succ_of_le hr⟩, c)⟩))) := by
  unfold switchQ
  rw [dif_pos hd]
  simp [Nat.mod_eq_of_lt (show r < visits n d + 1 by omega)]

theorem switch_eq_iff {n d : ℕ} (hd : d < n) (r : ℕ) (hr : r ≤ visits n d) (p : ℕ → Bool) (c : Bool)
    (d' : Fin n) (v : Fin d' → Bool) (r' : Fin (visits n d' + 1)) (c' : Bool) :
    (Sum.inr (Sum.inl (Sum.inr ⟨d', (v, r', c')⟩)) : Qubit n) =
      Sum.inr (Sum.inl (Sum.inr ⟨⟨d, hd⟩, (fun i => p i.val, ⟨r, Nat.lt_succ_of_le hr⟩, c)⟩)) ↔
      d'.val = d ∧ v = (fun i => p i.val) ∧ r'.val = r ∧ c' = c := by
  rcases d' with ⟨d', hd'⟩
  simp only [Sum.inr.injEq, Sum.inl.injEq]
  constructor
  · intro h
    rw [Sigma.mk.inj_iff] at h
    obtain ⟨h1, h2⟩ := h
    simp only [Fin.mk.injEq] at h1
    subst h1
    have h3 := Prod.ext_iff.mp (eq_of_heq h2)
    have h4 := Prod.ext_iff.mp h3.2
    exact ⟨rfl, h3.1, by simpa using congrArg Fin.val h4.1, h4.2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    subst h1 h2 h4
    have : r' = ⟨r, Nat.lt_succ_of_le hr⟩ := Fin.ext h3
    subst this
    rfl

@[simp] theorem inl_ne_carrierQ {n j : ℕ} (pc : Ports n) (p : ℕ → Bool) (s : Fin 3) :
    (Sum.inl pc : Qubit n) ≠ carrierQ n j p s := by simp [carrierQ]
@[simp] theorem mem_ne_carrierQ {n j : ℕ} (a : Address n) (p : ℕ → Bool) (s : Fin 3) :
    (Sum.inr (Sum.inr a) : Qubit n) ≠ carrierQ n j p s := by simp [carrierQ]
@[simp] theorem sw_ne_carrierQ {n j : ℕ} (w : Switch n) (p : ℕ → Bool) (s : Fin 3) :
    (Sum.inr (Sum.inl (Sum.inr w)) : Qubit n) ≠ carrierQ n j p s := by simp [carrierQ]
@[simp] theorem inr_ne_portQ {n k : ℕ} (q : Auxiliary n ⊕ Address n) (c : Bool) :
    (Sum.inr q : Qubit n) ≠ portQ n k c := by simp [portQ]

@[simp] theorem beq_port_switch (a r a' r' : ℕ) :
    (ExchangePort.switch a r == ExchangePort.switch a' r') = (decide (a = a') && decide (r = r')) := by
  rw [Bool.eq_iff_iff]; simp [beq_iff_eq]
@[simp] theorem beq_port_address (a a' : ℕ) :
    (ExchangePort.address a == ExchangePort.address a') = decide (a = a') := by
  rw [Bool.eq_iff_iff]; simp [beq_iff_eq]

theorem take_succ_op {n j : ℕ} {op : Operation} (hop : (schedule n)[j]? = some op) :
    (schedule n).take (j+1) = (schedule n).take j ++ [op] := by
  rw [List.take_add_one, hop]; rfl

theorem exchanged_succ {n j : ℕ} {op : Operation} (hop : (schedule n)[j]? = some op)
    (p : ExchangePort) (i : Bool) :
    exchanged n (j+1) p i = (exchanged n j p i || exP p i op) := by
  rw [exchanged_eq, exchanged_eq, take_succ_op hop, List.any_append]; simp

theorem routeCount_succ {n j : ℕ} {op : Operation} (hop : (schedule n)[j]? = some op) (d : ℕ) :
    routeCount n (j+1) d = routeCount n j d + if rtP d op then 1 else 0 := by
  rw [routeCount_eq, routeCount_eq, take_succ_op hop, List.countP_append]; simp

theorem exchanged_iff (n j : ℕ) (p : ExchangePort) (i : Bool) :
    exchanged n j p i = true ↔ ∃ d, Operation.exchange p i d ∈ (schedule n).take j := by
  rw [exchanged_eq, any_exP]

theorem portContents_succ_of {n j : ℕ} {op : Operation} (hop : (schedule n)[j]? = some op)
    (h1 : ∀ k i, exP (.address k) i op = false) (h2 : ∀ i, exP .bus i op = false)
    (x : Address n) (b : Bool) (D : Database n) :
    portContents n (j+1) x b D = portContents n j x b D := by
  funext pc
  unfold portContents
  simp only [exchanged_succ hop]
  split_ifs <;> simp_all

theorem switchContents_succ_of {n j : ℕ} {op : Operation} (hop : (schedule n)[j]? = some op)
    (h1 : ∀ d r i, exP (.switch d r) i op = false) (h2 : ∀ d, rtP d op = false) (x : Address n) :
    switchContents n (j+1) x = switchContents n j x := by
  funext w
  rcases w with ⟨d, v, r, c⟩
  unfold switchContents
  simp only [exchanged_succ hop, routeCount_succ hop, h1, h2]
  simp

theorem carrier_step {n j : ℕ} (hj : j < length n) (x : Address n) (b : Bool) (D : Database n)
    (s s' : Fin 3) (k : Fin (length n + 1)) (v : Fin (layerDepth n k) → Bool) (c : Fin 3)
    (i1 : Decidable ((Sum.inr (Sum.inl (Sum.inl ⟨k, (v, c)⟩)) : Qubit n) = carrierQ n (j+1) (bits n x) s'))
    (i2 : Decidable ((Sum.inr (Sum.inl (Sum.inl ⟨k, (v, c)⟩)) : Qubit n) = carrierQ n j (bits n x) s)) :
    (@ite _ ((Sum.inr (Sum.inl (Sum.inl ⟨k, (v, c)⟩)) : Qubit n) = carrierQ n (j+1) (bits n x) s') i1 true
     (@ite _ ((Sum.inr (Sum.inl (Sum.inl ⟨k, (v, c)⟩)) : Qubit n) = carrierQ n j (bits n x) s) i2 false
     (V n j x b D s (Sum.inr (Sum.inl (Sum.inl ⟨k, (v, c)⟩)))))) =
    V n (j+1) x b D s' (Sum.inr (Sum.inl (Sum.inl ⟨k, (v, c)⟩))) := by
  simp only [carrier_eq_iff (show j+1 ≤ length n by omega), carrier_eq_iff (show j ≤ length n by omega)]
  simp only [V]
  by_cases h1 : k.val = j + 1
  · by_cases h2 : v = (fun i => bits n x i.val) ∧ c = s'
    · simp [h1, h2]
    · simp only [h1, true_and, if_neg h2]
      rw [if_neg (by omega)]
      simp [h2]
  · simp only [h1, false_and, ↓reduceIte, decide_false]
    by_cases h3 : k.val = j
    · by_cases h4 : v = (fun i => bits n x i.val) ∧ c = s
      · simp [h3, h4]
      · simp [h3, h4]
    · simp [h3]

theorem not_exchanged {n j : ℕ} {p : ExchangePort} {i : Bool}
    (h : ∀ e, Operation.exchange p i e ∉ (schedule n).take j) : exchanged n j p i = false := by
  rw [Bool.eq_false_iff]; intro h'; rw [exchanged_iff] at h'; obtain ⟨e, he⟩ := h'; exact h e he

theorem yes_exchanged {n j : ℕ} {p : ExchangePort} {i : Bool}
    (h : ∃ e, Operation.exchange p i e ∈ (schedule n).take j) : exchanged n j p i = true := by
  rw [exchanged_iff]; exact h

theorem step_addr_in (n : ℕ) (x : Address n) (b : Bool) (D : Database n) (j : ℕ)
    (hj : j < length n) (s : Fin 3) (k d : ℕ)
    (hop : (schedule n)[j]? = some (.exchange (.address k) true d))
    (hk : k < n) (h1 : ∀ e, Operation.exchange (.address k) true e ∉ (schedule n).take j)
    (h2 : ∀ e, Operation.exchange (.address k) false e ∉ (schedule n).take j) :
    (advance n j x b D (s, V n j x b D s)).2 = V n (j+1) x b D (bitFlavor (bits n x k)) := by
  unfold advance
  simp only [hop, if_true, exchangeQ, Bool.not_true]
  funext q
  simp only [Function.update_apply]
  rcases q with ⟨k', c'⟩ | ((⟨kk, v, c⟩) | w) | a
  · simp only [inl_ne_carrierQ, if_false, portQ_eq_iff hk.le]
    have e1 := not_exchanged h1
    have e2 := not_exchanged h2
    simp only [V]
    unfold portContents
    simp only [exchanged_succ hop]
    by_cases hk' : k'.val = k
    · subst hk'
      simp [e1, e2, hk, exP]
      rcases Bool.eq_false_or_eq_true (x ⟨k'.val, hk⟩) with h | h <;> cases c' <;> simp [bits, hk, h]
    · have hx : ∀ i, exP (if k'.val < n then ExchangePort.address k'.val else .bus) i
          (.exchange (.address k) true d) = false := by
        intro i; split_ifs <;> simp [exP]; omega
      simp only [hx, Bool.or_false]
      simp [hk', exP]
  · simp only [inr_ne_portQ, if_false]
    exact carrier_step hj x b D s _ kk v c _ _
  · simp only [sw_ne_carrierQ, inr_ne_portQ, if_false, V]
    rw [switchContents_succ_of hop (by simp [exP]) (by simp [rtP])]
  · simp only [mem_ne_carrierQ, inr_ne_portQ, if_false, V]

theorem step_addr_out (n : ℕ) (x : Address n) (b : Bool) (D : Database n) (j : ℕ)
    (hj : j < length n) (s : Fin 3) (k d : ℕ)
    (hop : (schedule n)[j]? = some (.exchange (.address k) false d))
    (hk : k < n) (h1 : ∃ e, Operation.exchange (.address k) true e ∈ (schedule n).take j)
    (h2 : ∀ e, Operation.exchange (.address k) false e ∉ (schedule n).take j)
    (hs : s = bitFlavor (bits n x k)) :
    (advance n j x b D (s, V n j x b D s)).2 = V n (j+1) x b D 0 := by
  unfold advance
  simp only [hop, if_false, exchangeQ, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  funext q
  simp only [Function.update_apply]
  rcases q with ⟨k', c'⟩ | ((⟨kk, v, c⟩) | w) | a
  · simp only [inl_ne_carrierQ, if_false, portQ_eq_iff hk.le]
    have e1 := yes_exchanged h1
    have e2 := not_exchanged h2
    simp only [V]
    unfold portContents
    simp only [exchanged_succ hop]
    by_cases hk' : k'.val = k
    · subst hk'
      simp [e1, e2, hk, exP, hs, bitFlavor_beq_two]
      rcases Bool.eq_false_or_eq_true (x ⟨k'.val, hk⟩) with h | h <;> cases c' <;> simp [bits, hk, h]
    · have hx : ∀ i, exP (if k'.val < n then ExchangePort.address k'.val else .bus) i
          (.exchange (.address k) false d) = false := by
        intro i; split_ifs <;> simp [exP]; omega
      simp only [hx, Bool.or_false]
      simp [hk', exP]
  · simp only [inr_ne_portQ, if_false]
    exact carrier_step hj x b D s _ kk v c _ _
  · simp only [sw_ne_carrierQ, inr_ne_portQ, if_false, V]
    rw [switchContents_succ_of hop (by simp [exP]) (by simp [rtP])]
  · simp only [mem_ne_carrierQ, inr_ne_portQ, if_false, V]

theorem step_bus_in (n : ℕ) (x : Address n) (b : Bool) (D : Database n) (j : ℕ)
    (hj : j < length n) (s : Fin 3) (d : ℕ)
    (hop : (schedule n)[j]? = some (.exchange .bus true d))
    (h1 : ∀ e, Operation.exchange .bus true e ∉ (schedule n).take j)
    (h2 : ∀ e, Operation.exchange .bus false e ∉ (schedule n).take j) :
    (advance n j x b D (s, V n j x b D s)).2 = V n (j+1) x b D (bitFlavor b) := by
  unfold advance
  simp only [hop, if_true, exchangeQ, Bool.not_true]
  funext q
  simp only [Function.update_apply]
  rcases q with ⟨k', c'⟩ | ((⟨kk, v, c⟩) | w) | a
  · simp only [inl_ne_carrierQ, if_false, portQ_eq_iff (le_refl n)]
    have e1 := not_exchanged h1
    have e2 := not_exchanged h2
    simp only [V]
    unfold portContents
    simp only [exchanged_succ hop]
    by_cases hk' : k'.val = n
    · have hk'' : ¬ k'.val < n := by omega
      simp [e1, e2, hk', exP]
    · have hk'' : k'.val < n := by omega
      simp [hk', hk'', exP]
  · simp only [inr_ne_portQ, if_false]
    exact carrier_step hj x b D s _ kk v c _ _
  · simp only [sw_ne_carrierQ, inr_ne_portQ, if_false, V]
    rw [switchContents_succ_of hop (by simp [exP]) (by simp [rtP])]
  · simp only [mem_ne_carrierQ, inr_ne_portQ, if_false, V]

theorem step_bus_out (n : ℕ) (x : Address n) (b : Bool) (D : Database n) (j : ℕ)
    (hj : j < length n) (s : Fin 3) (d : ℕ)
    (hop : (schedule n)[j]? = some (.exchange .bus false d))
    (h1 : ∃ e, Operation.exchange .bus true e ∈ (schedule n).take j)
    (h2 : ∀ e, Operation.exchange .bus false e ∉ (schedule n).take j)
    (hs : s = bitFlavor (xor b (D x))) :
    (advance n j x b D (s, V n j x b D s)).2 = V n (j+1) x b D 0 := by
  unfold advance
  simp only [hop, if_false, exchangeQ, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  funext q
  simp only [Function.update_apply]
  rcases q with ⟨k', c'⟩ | ((⟨kk, v, c⟩) | w) | a
  · simp only [inl_ne_carrierQ, if_false, portQ_eq_iff (le_refl n)]
    have e1 := yes_exchanged h1
    have e2 := not_exchanged h2
    simp only [V]
    unfold portContents
    simp only [exchanged_succ hop]
    by_cases hk' : k'.val = n
    · have hk'' : ¬ k'.val < n := by omega
      simp [e1, e2, hk', exP, hs, bitFlavor_beq_two]
      cases c' <;> cases (xor b (D x)) <;> simp
    · have hk'' : k'.val < n := by omega
      simp [hk', hk'', exP]
  · simp only [inr_ne_portQ, if_false]
    exact carrier_step hj x b D s _ kk v c _ _
  · simp only [sw_ne_carrierQ, inr_ne_portQ, if_false, V]
    rw [switchContents_succ_of hop (by simp [exP]) (by simp [rtP])]
  · simp only [mem_ne_carrierQ, inr_ne_portQ, if_false, V]

theorem step_sw_out (n : ℕ) (x : Address n) (b : Bool) (D : Database n) (j : ℕ)
    (hj : j < length n) (s : Fin 3) (k : ℕ)
    (hop : (schedule n)[j]? = some (.exchange (.switch k 0) false k))
    (hk : k < n) (h1 : ∀ e, Operation.exchange (.switch k 0) false e ∉ (schedule n).take j)
    (h2 : ∀ e, Operation.exchange (.switch k (visits n k)) true e ∉ (schedule n).take j)
    (hrc : routeCount n j k = 0)
    (hs : s = bitFlavor (bits n x k)) :
    (advance n j x b D (s, V n j x b D s)).2 = V n (j+1) x b D 0 := by
  unfold advance
  simp only [hop, exchangeQ, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    switchQ_some hk 0 (Nat.zero_le _)]
  funext q
  simp only [Function.update_apply]
  rcases q with ⟨k', c'⟩ | ((⟨kk, v, c⟩) | w) | a
  · simp only [inl_ne_carrierQ, if_false, V]
    simp only [Sum.inl.injEq, reduceCtorEq, if_false]
    rw [portContents_succ_of hop (by simp [exP]) (by simp [exP])]
  · simp only [Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, if_false]
    exact carrier_step hj x b D s _ kk v c _ _
  · simp only [sw_ne_carrierQ, if_false, V]
    rcases w with ⟨d', v, r', c'⟩
    simp only [switch_eq_iff hk 0 (Nat.zero_le _)]
    have e1 := not_exchanged h1
    unfold switchContents
    simp only [exchanged_succ hop, routeCount_succ hop]
    by_cases hd : d'.val = k
    · have e3 : d' = ⟨k, hk⟩ := Fin.ext hd
      subst e3
      simp [e1, not_exchanged h2, exP, hrc, hs, bitFlavor_beq_two]
      rcases Bool.eq_false_or_eq_true (bits n x k) with h | h <;> cases c' <;> simp [h]
    · have hd' : ¬ k = d'.val := fun h => hd h.symm
      simp [hd, hd', exP]
  · simp only [mem_ne_carrierQ, Sum.inr.injEq, reduceCtorEq, if_false, V]

theorem step_sw_in (n : ℕ) (x : Address n) (b : Bool) (D : Database n) (j : ℕ)
    (hj : j < length n) (s : Fin 3) (k : ℕ)
    (hop : (schedule n)[j]? = some (.exchange (.switch k (visits n k)) true k))
    (hk : k < n) (h1 : ∃ e, Operation.exchange (.switch k 0) false e ∈ (schedule n).take j)
    (h2 : ∀ e, Operation.exchange (.switch k (visits n k)) true e ∉ (schedule n).take j)
    (hrc : routeCount n j k = visits n k) :
    (advance n j x b D (s, V n j x b D s)).2 = V n (j+1) x b D (bitFlavor (bits n x k)) := by
  unfold advance
  simp only [hop, exchangeQ, Bool.not_true, ↓reduceIte, switchQ_some hk (visits n k) le_rfl]
  funext q
  simp only [Function.update_apply]
  rcases q with ⟨k', c'⟩ | ((⟨kk, v, c⟩) | w) | a
  · simp only [inl_ne_carrierQ, if_false, V]
    simp only [reduceCtorEq, if_false]
    rw [portContents_succ_of hop (by simp [exP]) (by simp [exP])]
  · simp only [Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, if_false]
    exact carrier_step hj x b D s _ kk v c _ _
  · simp only [sw_ne_carrierQ, if_false, V]
    rcases w with ⟨d', v, r', c'⟩
    simp only [switch_eq_iff hk (visits n k) le_rfl]
    have e1 := yes_exchanged h1
    have e2 := not_exchanged h2
    unfold switchContents
    simp only [exchanged_succ hop, routeCount_succ hop]
    by_cases hd : d'.val = k
    · have e3 : d' = ⟨k, hk⟩ := Fin.ext hd
      subst e3
      simp [e1, e2, exP, hrc]
      by_cases hv : v = fun i => bits n x i.val
      · rcases Bool.eq_false_or_eq_true (bits n x k) with hb | hb <;> cases c' <;>
          by_cases hr : r'.val = visits n k <;> simp_all
      · simp [hv]
    · have hd' : ¬ k = d'.val := fun h => hd h.symm
      simp [hd, hd', exP]
  · simp only [mem_ne_carrierQ, Sum.inr.injEq, reduceCtorEq, if_false, V]

theorem step_route (n : ℕ) (x : Address n) (b : Bool) (D : Database n) (j : ℕ)
    (hj : j < length n) (s : Fin 3) (dd : ℕ) (dn bt : Bool)
    (hop : (schedule n)[j]? = some (.route dd dn bt))
    (hd : dd < n) (h1 : ∃ e, Operation.exchange (.switch dd 0) false e ∈ (schedule n).take j)
    (h2 : ∀ e, Operation.exchange (.switch dd (visits n dd)) true e ∉ (schedule n).take j)
    (hrc : routeCount n j dd < visits n dd) :
    (advance n j x b D (s, V n j x b D s)).2 = V n (j+1) x b D s := by
  unfold advance
  simp only [hop, switchQ_some hd (routeCount n j dd) hrc.le, switchQ_some hd (routeCount n j dd + 1) hrc]
  funext q
  simp only [Function.update_apply]
  rcases q with ⟨k', c'⟩ | ((⟨kk, v, c⟩) | w) | a
  · simp only [inl_ne_carrierQ, if_false, V]
    simp only [reduceCtorEq, if_false]
    rw [portContents_succ_of hop (by simp [exP]) (by simp [exP])]
  · simp only [Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, if_false]
    exact carrier_step hj x b D s _ kk v c _ _
  · simp only [sw_ne_carrierQ, if_false, V]
    rcases w with ⟨d', v, r', c'⟩
    simp only [switch_eq_iff hd (routeCount n j dd) hrc.le, switch_eq_iff hd (routeCount n j dd + 1) hrc]
    have e1 := yes_exchanged h1
    have e2 := not_exchanged h2
    unfold switchContents
    simp only [exchanged_succ hop, routeCount_succ hop]
    by_cases hd2 : d'.val = dd
    · have e3 : d' = ⟨dd, hd⟩ := Fin.ext hd2
      subst e3
      simp [e1, e2, exP]
      by_cases hv : v = fun i => bits n x i.val
      · rcases Bool.eq_false_or_eq_true (bits n x dd) with hb | hb <;> cases c' <;>
          by_cases hr : r'.val = routeCount n j dd + 1 <;>
          by_cases hr' : r'.val = routeCount n j dd <;> simp_all <;> omega
      · simp [hv]
    · have hd' : ¬ dd = d'.val := fun h => hd2 h.symm
      simp [hd2, hd', exP]
  · simp only [mem_ne_carrierQ, Sum.inr.injEq, reduceCtorEq, if_false, V]

theorem step_read (n : ℕ) (x : Address n) (b : Bool) (D : Database n) (j : ℕ)
    (hj : j < length n) (s : Fin 3)
    (hop : (schedule n)[j]? = some .read) :
    (advance n j x b D (s, V n j x b D s)).2 =
      V n (j+1) x b D (bitFlavor (xor (s == 2) (D x))) := by
  unfold advance
  simp only [hop]
  funext q
  simp only [Function.update_apply]
  rcases q with ⟨k', c'⟩ | ((⟨kk, v, c⟩) | w) | a
  · simp only [inl_ne_carrierQ, if_false, V]
    rw [portContents_succ_of hop (by simp [exP]) (by simp [exP])]
  · exact carrier_step hj x b D s _ kk v c _ _
  · simp only [sw_ne_carrierQ, if_false, V]
    rw [switchContents_succ_of hop (by simp [exP]) (by simp [rtP])]
  · simp only [mem_ne_carrierQ, if_false, V]

end HIST
end ScalablePassiveQRAM.Device

namespace ScalablePassiveQRAM.Device
namespace HIST

local instance histMainDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance histMainDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

theorem step (n : ℕ) (x : Address n) (b : Bool) (D : Database n) (j : ℕ) (hj : j < length n)
    (op : Operation) (hop : (schedule n)[j]? = some op)
    (hok : OK n x b D ((schedule n).take j) op) :
    advance n j x b D (flavL n x b D ((schedule n).take j), V n j x b D (flavL n x b D ((schedule n).take j))) =
      (fStep n x b D (flavL n x b D ((schedule n).take j)) op,
       V n (j+1) x b D (fStep n x b D (flavL n x b D ((schedule n).take j)) op)) := by
  refine Prod.ext (advance_fst n j x b D _ op hop) ?_
  simp only
  rcases op with ⟨(k | _ | ⟨k, r⟩), (_ | _), d⟩ | ⟨dd, dn, bt⟩ | _
  · obtain ⟨hk, h1, h2, hfl, -⟩ := hok
    exact step_addr_out n x b D j hj _ k d hop hk h1 h2 hfl
  · obtain ⟨hk, h1, h2, -, -⟩ := hok
    exact step_addr_in n x b D j hj _ k d hop hk h1 h2
  · obtain ⟨h1, h2, hfl, -⟩ := hok
    exact step_bus_out n x b D j hj _ d hop h1 h2 hfl
  · obtain ⟨h1, h2, -, -⟩ := hok
    exact step_bus_in n x b D j hj _ d hop h1 h2
  · obtain ⟨hk, rfl, rfl, h1, h2, hrc, hfl, -⟩ := hok
    exact step_sw_out n x b D j hj _ _ hop hk h1 h2 hrc hfl
  · obtain ⟨hk, rfl, rfl, h1, h2, hrc, -, -⟩ := hok
    exact step_sw_in n x b D j hj _ _ hop hk h1 h2 hrc
  · obtain ⟨hd, h1, h2, hrc, -, -⟩ := hok
    exact step_route n x b D j hj _ dd dn bt hop hd h1 h2 hrc
  · exact step_read n x b D j hj _ hop

def histState (n j : ℕ) (x : Address n) (b : Bool) (D : Database n) : Fin 3 × Basis n :=
  (List.range j).foldl (fun st k => advance n k x b D st) (0, endpoint n 0 x b D)

theorem historyConfig_eq (n j : ℕ) (x : Address n) (b : Bool) (D : Database n) :
    historyConfig n j x b D = (histState n j x b D).2 := rfl

theorem exchanged_zero (n : ℕ) (p : ExchangePort) (i : Bool) : exchanged n 0 p i = false := by
  simp [exchanged_eq]

theorem routeCount_zero (n d : ℕ) : routeCount n 0 d = 0 := by
  simp [routeCount_eq]

theorem layerDepth_zero (n : ℕ) : layerDepth n 0 = 0 := rfl

theorem endpoint_car (n j : ℕ) (x : Address n) (b : Bool) (D : Database n) (c : Carrier n) :
    endpoint n j x b D (Sum.inr (Sum.inl (Sum.inl c))) = true ↔
      (Sum.inr (Sum.inl (Sum.inl c)) : Qubit n) = carrierQ n j (fun _ => false) 0 := by
  unfold endpoint carrierQ
  show (c == _) = true ↔ _
  rw [beq_iff_eq]; simp

theorem endpoint_sw (n j : ℕ) (x : Address n) (b : Bool) (D : Database n) (w : Switch n) :
    endpoint n j x b D (Sum.inr (Sum.inl (Sum.inr w))) = false := by
  unfold endpoint carrierQ; rfl

theorem V_zero (n : ℕ) (x : Address n) (b : Bool) (D : Database n) :
    V n 0 x b D 0 = endpoint n 0 x b D := by
  funext q
  rcases q with ⟨k', c'⟩ | ((⟨kk, v, c⟩) | w) | a
  · simp only [V]
    unfold portContents endpoint
    simp [exchanged_zero]
  · simp only [V]
    rw [Bool.eq_iff_iff, endpoint_car]
    simp only [decide_eq_true_eq, carrier_eq_iff (Nat.zero_le _)]
    rcases kk with ⟨kk, hkk⟩
    constructor
    · rintro ⟨h1, -, h3⟩
      refine ⟨h1, ?_, h3⟩
      simp only at h1; subst h1
      funext i; exact absurd i.isLt (by simp [layerDepth_zero])
    · rintro ⟨h1, -, h3⟩
      refine ⟨h1, ?_, h3⟩
      simp only at h1; subst h1
      funext i; exact absurd i.isLt (by simp [layerDepth_zero])
  · simp only [V]
    rw [endpoint_sw]
    rcases w with ⟨d, v, r, c⟩
    unfold switchContents
    simp [exchanged_zero]
  · rfl

theorem hist_state (n : ℕ) (hn : 1 ≤ n) (x : Address n) (b : Bool) (D : Database n) :
    ∀ j, j ≤ length n → histState n j x b D =
      (flavL n x b D ((schedule n).take j), V n j x b D (flavL n x b D ((schedule n).take j))) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [histState, List.range_zero, List.foldl_nil, List.take_zero]
    rw [show flavL n x b D [] = 0 from rfl, V_zero]
  | succ j ih =>
    intro hj
    have e : histState n (j+1) x b D = advance n j x b D (histState n j x b D) := by
      simp [histState, List.range_succ, List.foldl_append]
    rw [e, ih (by omega)]
    obtain ⟨op, hop, hok⟩ := ok_all n hn x b D j (by omega)
    rw [step n x b D j (by omega) op hop hok, take_succ_op hop, flavL_append]
    rfl

theorem take_length_sched (n : ℕ) : (schedule n).take (length n) = schedule n := by
  simp [length]

theorem layerDepth_eq_depL (n : ℕ) (j : ℕ) (hj : j ≤ length n) :
    layerDepth n j = depL n ((schedule n).take j) := by
  cases j with
  | zero => rfl
  | succ k =>
    obtain ⟨op, hop⟩ : ∃ op, (schedule n)[k]? = some op := by
      rw [List.getElem?_eq_getElem (by unfold length at hj; omega)]; exact ⟨_, rfl⟩
    rw [take_succ_op hop, depL_append_singleton]
    simp [layerDepth, hop]

theorem layerDepth_length (n : ℕ) : layerDepth n (length n) = 0 := by
  rw [layerDepth_eq_depL n _ le_rfl, take_length_sched, schedule_eq, depL_LU]

theorem flavL_sched (n : ℕ) (x : Address n) (b : Bool) (D : Database n) :
    flavL n x b D (schedule n) = 0 := by
  rw [schedule_eq, flavL_LU]

theorem V_final (n : ℕ) (hn : 1 ≤ n) (x : Address n) (b : Bool) (D : Database n) :
    V n (length n) x b D 0 = endpoint n (length n) x (xor b (D x)) D := by
  have hL : ∀ p i, exchanged n (length n) p i = (schedule n).any (exP p i) := by
    intro p i; rw [exchanged_eq, take_length_sched]
  funext q
  rcases q with ⟨k', c'⟩ | ((⟨kk, v, c⟩) | w) | a
  · simp only [V]
    unfold portContents endpoint
    have h1 : ∀ k, k < n → exchanged n (length n) (.address k) true = true := by
      intro k hk; rw [hL, any_exP, schedule_eq]; exact ⟨0, by simp [hk]⟩
    have h2 : ∀ k, k < n → exchanged n (length n) (.address k) false = true := by
      intro k hk; rw [hL, any_exP, schedule_eq]
      exact ⟨0, by simp [mem_LU_addr (le_refl n)]; omega⟩
    have h3 : exchanged n (length n) .bus false = true := by
      rw [hL, any_exP, schedule_eq]; exact ⟨0, by simp⟩
    by_cases hk : k'.val < n
    · simp [hk, h1 _ hk, h2 _ hk]
    · have hb1 : exchanged n (length n) .bus true = true := by
        rw [hL, any_exP, schedule_eq]; exact ⟨0, by simp⟩
      simp [hk, hb1, h3]
  · simp only [V]
    rw [Bool.eq_iff_iff, endpoint_car]
    simp only [decide_eq_true_eq, carrier_eq_iff (le_refl _)]
    rcases kk with ⟨kk, hkk⟩
    constructor
    · rintro ⟨h1, -, h3⟩
      refine ⟨h1, ?_, h3⟩
      simp only at h1; subst h1
      funext i; exact absurd i.isLt (by simp [layerDepth_length])
    · rintro ⟨h1, -, h3⟩
      refine ⟨h1, ?_, h3⟩
      simp only at h1; subst h1
      funext i; exact absurd i.isLt (by simp [layerDepth_length])
  · simp only [V]
    rw [endpoint_sw]
    rcases w with ⟨d, v, r, c⟩
    unfold switchContents
    have h4 : exchanged n (length n) (.switch d (visits n d)) true = true := by
      rw [hL, any_exP, schedule_eq]
      exact ⟨d, by simp [mem_LU_sw (le_refl n)]⟩
    simp [h4]
  · rfl

end HIST
end ScalablePassiveQRAM.Device

open ScalablePassiveQRAM.Device

local instance histSolFHDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance histSolFHDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

theorem solution (n : ℕ) (hn : 1 ≤ n) (x : Address n) (b : Bool) (D : Database n) :
    historyConfig n (length n) x b D = endpoint n (length n) x (xor b (D x)) D := by
  rw [HIST.historyConfig_eq, HIST.hist_state n hn x b D _ le_rfl]
  show HIST.V n (length n) x b D (HIST.flavL n x b D ((schedule n).take (length n))) = _
  rw [HIST.take_length_sched, HIST.flavL_sched]
  exact HIST.V_final n hn x b D
