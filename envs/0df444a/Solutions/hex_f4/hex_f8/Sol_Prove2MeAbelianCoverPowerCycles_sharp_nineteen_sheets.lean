-- Prove2me | solution 1 for Prove2MeAbelianCoverPowerCycles.sharp_nineteen_sheets
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:57:21.05849+00:00
-- url     : https://prove2.me/submissions/28d89ec9-fb6d-45e5-a189-950cc9225b71

import Definitions.hex_47.hex_a0.Def_Prove2MeAbelianCoverPowerCycles

open Prove2MeAbelianCoverPowerCycles

open scoped BigOperators

namespace P2M_f4f89355

abbrev V := Fin 5 × ZMod 19

/-- the voltage assignment: `w(1,2) = 1`, `w(1,3) = 8`, zero on the other edges -/
def W : Fin 5 → Fin 5 → ZMod 19 := fun i j =>
  if i = 1 ∧ j = 2 then 1 else if i = 2 ∧ j = 1 then -1 else
  if i = 1 ∧ j = 3 then 8 else if i = 3 ∧ j = 1 then -8 else 0

theorem hW : AntisymmetricVoltage W := by
  unfold AntisymmetricVoltage
  decide

abbrev G : SimpleGraph V := cover W hW

def baseNbrs : Fin 5 → List (Fin 5)
  | 0 => [4, 2, 3]
  | 1 => [4, 2, 3]
  | 2 => [0, 1, 3]
  | 3 => [0, 1, 2]
  | 4 => [0, 1]

theorem baseNbrs_spec : ∀ i j : Fin 5, BaseAdjacent i j → j ∈ baseNbrs i := by
  unfold BaseAdjacent baseEdges
  decide

def nb (x : V) : List V := (baseNbrs x.1).map (fun b => (b, x.2 + W x.1 b))

theorem mem_nb {x y : V} (h : G.Adj x y) : y ∈ nb x := by
  obtain ⟨hb, hy⟩ := h
  unfold nb
  rw [List.mem_map]
  exact ⟨y.1, baseNbrs_spec _ _ hb, Prod.ext rfl hy.symm⟩

/-- non-backtracking walks of length `k` from `v` (first step `≠ p`), each stored reversed
and prepended to `acc` -/
def gen : ℕ → V → V → List V → List (List V)
  | 0, _, v, acc => [v :: acc]
  | k+1, p, v, acc => (nb v).flatMap (fun u => if u = p then [] else gen k v u (v :: acc))

def disj (l1 l2 : List V) : Bool := l1.all (fun x => !(l2.contains x))

def pairOK (P Q : List V) : Bool :=
  !(P.head? == Q.head?) || !(disj P.tail.dropLast Q.tail.dropLast)

def check (m : ℕ) (s : V) : Bool :=
  let L := (gen m s s []).filter (fun l => l.Nodup)
  L.all (fun P => L.all (fun Q => pairOK P Q))

/-- `[f k, f (k-1), …, f 0]` -/
def revSeg (f : ℕ → V) : ℕ → List V
  | 0 => [f 0]
  | k+1 => f (k+1) :: revSeg f k

theorem revSeg_shift (f : ℕ → V) (k : ℕ) :
    revSeg (fun i => f (i+1)) k ++ [f 0] = revSeg f (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show f (k+1+1) :: (revSeg (fun i => f (i+1)) k ++ [f 0]) = f (k+1+1) :: revSeg f (k+1)
    rw [ih]

theorem mem_revSeg {f : ℕ → V} {k : ℕ} {x : V} (h : x ∈ revSeg f k) : ∃ i ≤ k, x = f i := by
  induction k with
  | zero =>
    simp only [revSeg, List.mem_singleton] at h
    exact ⟨0, le_rfl, h⟩
  | succ k ih =>
    simp only [revSeg, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨k+1, le_rfl, h⟩
    · obtain ⟨i, hi, hx⟩ := ih h
      exact ⟨i, by omega, hx⟩

theorem revSeg_nodup (f : ℕ → V) (k : ℕ)
    (h : ∀ i j, i ≤ k → j ≤ k → f i = f j → i = j) : (revSeg f k).Nodup := by
  induction k with
  | zero => simp [revSeg]
  | succ k ih =>
    simp only [revSeg, List.nodup_cons]
    refine ⟨?_, ih (fun i j hi hj hij => h i j (by omega) (by omega) hij)⟩
    intro hmem
    obtain ⟨i, hi, hx⟩ := mem_revSeg hmem
    have := h (k+1) i le_rfl (by omega) hx
    omega

theorem revSeg_head (f : ℕ → V) (k : ℕ) : (revSeg f k).head? = some (f k) := by
  cases k <;> rfl

theorem revSeg_internal {f : ℕ → V} {j : ℕ} {x : V}
    (h : x ∈ (revSeg f (j+2)).tail.dropLast) : ∃ i, 1 ≤ i ∧ i ≤ j + 1 ∧ x = f i := by
  have e : (revSeg f (j+2)).tail = revSeg f (j+1) := rfl
  rw [e, ← revSeg_shift, List.dropLast_concat] at h
  obtain ⟨i, hi, hx⟩ := mem_revSeg h
  exact ⟨i+1, by omega, by omega, hx⟩

theorem gen_complete (k : ℕ) : ∀ (f : ℕ → V) (p : V) (acc : List V),
    (∀ i < k, G.Adj (f i) (f (i+1))) → (1 ≤ k → f 1 ≠ p) →
    (∀ i, i + 2 ≤ k → f (i+2) ≠ f i) → revSeg f k ++ acc ∈ gen k p (f 0) acc := by
  induction k with
  | zero =>
    intro f p acc _ _ _
    simp [revSeg, gen]
  | succ k ih =>
    intro f p acc hadj hp hnb
    simp only [gen, List.mem_flatMap]
    refine ⟨f 1, mem_nb (hadj 0 (by omega)), ?_⟩
    rw [if_neg (hp (by omega))]
    have := ih (fun i => f (i+1)) (f 0) (f 0 :: acc)
      (fun i hi => hadj (i+1) (by omega))
      (fun hk => hnb 0 (by omega))
      (fun i hi => hnb (i+1) (by omega))
    rw [← revSeg_shift, List.append_assoc]
    exact this

theorem half_mem {s : V} (c : G.Walk s s) (hc : c.IsCycle) (m : ℕ) (hm : 2 ≤ m)
    (hlen : c.length = 2 * m) :
    revSeg c.getVert m ∈ (gen m s s []).filter (fun l => l.Nodup) := by
  have hinj := hc.getVert_injOn'
  rw [List.mem_filter]
  constructor
  · have := gen_complete m c.getVert s []
      (fun i hi => c.adj_getVert_succ (by omega))
      (fun _ => by
        have h1 := c.adj_getVert_succ (i := 0) (by omega)
        rw [SimpleGraph.Walk.getVert_zero] at h1
        exact (G.ne_of_adj h1).symm)
      (fun i hi heq => by
        have := hinj (show i + 2 ∈ {i | i ≤ c.length - 1} by simp; omega)
          (show i ∈ {i | i ≤ c.length - 1} by simp; omega) heq
        omega)
    rw [SimpleGraph.Walk.getVert_zero, List.append_nil] at this
    exact this
  · rw [decide_eq_true_eq]
    apply revSeg_nodup
    intro i j hi hj hij
    exact hinj (show i ∈ {i | i ≤ c.length - 1} by simp; omega)
      (show j ∈ {i | i ≤ c.length - 1} by simp; omega) hij

theorem no_cycle (m : ℕ) (hm : 2 ≤ m) (s : V) (hck : check m s = true) (c : G.Walk s s)
    (hc : c.IsCycle) (hlen : c.length = 2 * m) : False := by
  have hP := half_mem c hc m hm hlen
  have hQ := half_mem c.reverse hc.reverse m hm (by rw [SimpleGraph.Walk.length_reverse, hlen])
  unfold check at hck
  simp only [List.all_eq_true] at hck
  have hpair := hck _ hP _ hQ
  unfold pairOK at hpair
  have hhead : (revSeg c.getVert m).head? = (revSeg c.reverse.getVert m).head? := by
    rw [revSeg_head, revSeg_head, SimpleGraph.Walk.getVert_reverse, hlen]
    congr 2
    omega
  rw [hhead] at hpair
  simp only [beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at hpair
  unfold disj at hpair
  rw [List.all_eq_false] at hpair
  obtain ⟨x, hx1, hx2⟩ := hpair
  have hx2' : x ∈ (revSeg c.reverse.getVert m).tail.dropLast := by simpa using hx2
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  obtain ⟨i, hi1, hi2, rfl⟩ := revSeg_internal hx1
  obtain ⟨i', hi1', hi2', heq⟩ := revSeg_internal hx2'
  rw [SimpleGraph.Walk.getVert_reverse] at heq
  have := hc.getVert_injOn (show i ∈ {i | 1 ≤ i ∧ i ≤ c.length} by simp; omega)
    (show c.length - i' ∈ {i | 1 ≤ i ∧ i ≤ c.length} by simp; omega) heq
  omega

/-- translation of the fibre coordinate is an automorphism of the cover -/
def tr (a : ZMod 19) : G →g G where
  toFun v := (v.1, v.2 + a)
  map_rel' := by
    intro u v h
    refine ⟨h.1, ?_⟩
    show v.2 + a = (u.2 + a) + W u.1 v.1
    rw [h.2]
    ring

theorem tr_injective (a : ZMod 19) : Function.Injective (tr a) := by
  intro u v h
  have h' : (u.1, u.2 + a) = (v.1, v.2 + a) := h
  simp only [Prod.mk.injEq, add_left_inj] at h'
  exact Prod.ext h'.1 h'.2

theorem adj_of {b b' : Fin 5} (hb : BaseAdjacent b b') {a a' : ZMod 19} (h : a' = a + W b b') :
    G.Adj (b, a) (b', a') := ⟨hb, h⟩

theorem ba02 : BaseAdjacent 0 2 := by unfold BaseAdjacent baseEdges; decide
theorem ba03 : BaseAdjacent 0 3 := by unfold BaseAdjacent baseEdges; decide
theorem ba04 : BaseAdjacent 0 4 := by unfold BaseAdjacent baseEdges; decide
theorem ba21 : BaseAdjacent 2 1 := by unfold BaseAdjacent baseEdges; decide
theorem ba14 : BaseAdjacent 1 4 := by unfold BaseAdjacent baseEdges; decide
theorem ba40 : BaseAdjacent 4 0 := by unfold BaseAdjacent baseEdges; decide
theorem ba41 : BaseAdjacent 4 1 := by unfold BaseAdjacent baseEdges; decide

theorem reach_step (a : ZMod 19) : G.Reachable (0, a) (0, a - 1) := by
  have h1 : G.Adj (0, a) (2, a) := adj_of ba02 (by simp [W])
  have h2 : G.Adj (2, a) (1, a - 1) := adj_of ba21 (by simp [W, sub_eq_add_neg])
  have h3 : G.Adj (1, a - 1) (4, a - 1) := adj_of ba14 (by simp [W])
  have h4 : G.Adj (4, a - 1) (0, a - 1) := adj_of ba40 (by simp [W])
  exact h1.reachable.trans (h2.reachable.trans (h3.reachable.trans h4.reachable))

theorem reach_nat (n : ℕ) : G.Reachable (0, 0) (0, -(n : ZMod 19)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ih.trans ?_
    have := reach_step (-(n : ZMod 19))
    convert this using 3
    push_cast
    ring

theorem reach_fib (a : ZMod 19) : G.Reachable (0, 0) (0, a) := by
  have := reach_nat (-a).val
  rwa [ZMod.natCast_zmod_val, neg_neg] at this

theorem reach_all (v : V) : G.Reachable (0, 0) v := by
  obtain ⟨b, a⟩ := v
  refine (reach_fib a).trans ?_
  fin_cases b
  · exact SimpleGraph.Reachable.refl _
  · have h1 : G.Adj (0, a) (4, a) := adj_of ba04 (by simp [W])
    have h2 : G.Adj (4, a) (1, a) := adj_of ba41 (by simp [W])
    exact h1.reachable.trans h2.reachable
  · have h1 : G.Adj (0, a) (2, a) := adj_of ba02 (by simp [W])
    exact h1.reachable
  · have h1 : G.Adj (0, a) (3, a) := adj_of ba03 (by simp [W])
    exact h1.reachable
  · have h1 : G.Adj (0, a) (4, a) := adj_of ba04 (by simp [W])
    exact h1.reachable

theorem connected : G.Connected := by
  refine ⟨fun u v => (reach_all u).symm.trans (reach_all v)⟩

theorem c2_0 : check 2 (0, 0) = true := by decide +kernel
theorem c2_1 : check 2 (1, 0) = true := by decide +kernel
theorem c2_2 : check 2 (2, 0) = true := by decide +kernel
theorem c2_3 : check 2 (3, 0) = true := by decide +kernel
theorem c2_4 : check 2 (4, 0) = true := by decide +kernel
theorem c4_0 : check 4 (0, 0) = true := by decide +kernel
theorem c4_1 : check 4 (1, 0) = true := by decide +kernel
theorem c4_2 : check 4 (2, 0) = true := by decide +kernel
theorem c4_3 : check 4 (3, 0) = true := by decide +kernel
theorem c4_4 : check 4 (4, 0) = true := by decide +kernel
theorem c8_0 : check 8 (0, 0) = true := by decide +kernel
theorem c8_1 : check 8 (1, 0) = true := by decide +kernel
theorem c8_2 : check 8 (2, 0) = true := by decide +kernel
theorem c8_3 : check 8 (3, 0) = true := by decide +kernel
theorem c8_4 : check 8 (4, 0) = true := by decide +kernel

theorem check_all : ∀ m ∈ ({2, 4, 8} : Finset ℕ), ∀ b : Fin 5, check m (b, 0) = true := by
  intro m hm b
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl <;> fin_cases b
  exacts [c2_0, c2_1, c2_2, c2_3, c2_4, c4_0, c4_1, c4_2, c4_3, c4_4,
    c8_0, c8_1, c8_2, c8_3, c8_4]

theorem no_len (x : V) (p : G.Walk x x) (hp : p.IsCycle) (m : ℕ)
    (hm : m ∈ ({2, 4, 8} : Finset ℕ)) : p.length ≠ 2 * m := by
  intro hlen
  have h2 : 2 ≤ m := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    omega
  have hq := hp.map (tr_injective (-x.2))
  have hs : (tr (-x.2)) x = (x.1, 0) := by
    show (x.1, x.2 + -x.2) = (x.1, 0)
    rw [add_neg_cancel]
  refine no_cycle m h2 ((tr (-x.2)) x) (by rw [hs]; exact check_all m hm x.1) _ hq ?_
  rw [SimpleGraph.Walk.length_map, hlen]

end P2M_f4f89355

open P2M_f4f89355 in
theorem solution :
    ∃ w : Fin 5 → Fin 5 → ZMod 19, ∃ hw : AntisymmetricVoltage w,
      (cover w hw).Connected ∧ ∀ x : Fin 5 × ZMod 19, ∀ p : (cover w hw).Walk x x,
        p.IsCycle → p.length≠4 ∧ p.length≠8 ∧ p.length≠16 := by
  refine ⟨W, hW, connected, ?_⟩
  intro x p hp
  exact ⟨no_len x p hp 2 (by simp), no_len x p hp 4 (by simp), no_len x p hp 8 (by simp)⟩
