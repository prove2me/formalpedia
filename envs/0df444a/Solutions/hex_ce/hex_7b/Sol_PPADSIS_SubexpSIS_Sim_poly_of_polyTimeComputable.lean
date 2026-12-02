-- Prove2me | solution 1 for PPADSIS.SubexpSIS.Sim.poly_of_polyTimeComputable
-- status  : ACCEPTED   (prove)
-- author  : @arka
-- created : 2026-12-01T23:32:23.318167+00:00
-- url     : https://prove2.me/submissions/d7158d97-eb61-4ea4-9b47-ea6bf468a661

import Mathlib
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_93.hex_2f.Def_CircuitLowerBound_Tab_Frame
import Theorems.hex_fc.hex_b4.Thm_CircuitLowerBound_Tab_stay_eq
import Theorems.hex_54.hex_ee.Thm_CircuitLowerBound_Tab_ops_le_dep
import Definitions.hex_aa.hex_7d.Def_PPADSIS_SubexpSIS_Circuit
import Theorems.hex_32.hex_24.Thm_CircuitLowerBound_Tab_stay_of_evals
import Theorems.hex_91.hex_55.Thm_CircuitLowerBound_Tab_one_le_dep
import Definitions.hex_26.hex_7d.Def_PPADSIS_SubexpSIS_Pebbling
import Theorems.hex_a2.hex_2c.Thm_FptBridge_poly_foldl
import Theorems.hex_83.hex_c1.Thm_FptBridge_poly_foldl_grow
import Definitions.hex_9f.hex_65.Def_PPADSIS_SubexpSIS_RSVL
import Definitions.hex_75.hex_f1.Def_PPSLattice_PolyTimeOn
import Definitions.hex_9a.hex_1c.Def_PPADSIS_SubexpSIS_Algorithms

/-! ## Part: Solutions.Compile_blocks -/
section

namespace PPADSIS.SubexpSIS.Compile
open PPADSIS.SubexpSIS

/-! ### Running a gate list -/

def run (gs : List Gate) (x : List Bool) : List Bool := gs.foldl (fun ws g => ws ++ [g.value ws]) x

theorem run_nil (x : List Bool) : run [] x = x := rfl
theorem run_cons (g : Gate) (gs : List Gate) (x : List Bool) :
    run (g :: gs) x = run gs (x ++ [g.value x]) := rfl
theorem run_append (g1 g2 : List Gate) (x : List Bool) : run (g1 ++ g2) x = run g2 (run g1 x) := by
  simp [run, List.foldl_append]

theorem run_prefix : ∀ (gs : List Gate) (x : List Bool), ∃ r, run gs x = x ++ r
  | [], x => ⟨[], by simp [run_nil]⟩
  | g :: gs, x => by
    obtain ⟨r, hr⟩ := run_prefix gs (x ++ [g.value x])
    exact ⟨[g.value x] ++ r, by rw [run_cons, hr, List.append_assoc]⟩

theorem run_length : ∀ (gs : List Gate) (x : List Bool), (run gs x).length = x.length + gs.length
  | [], x => by simp [run_nil]
  | g :: gs, x => by rw [run_cons, run_length]; simp; omega

theorem getD_append_lt {l r : List Bool} {i : ℕ} (h : i < l.length) :
    (l ++ r).getD i false = l.getD i false := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem run_getD_lt (gs : List Gate) (x : List Bool) {i : ℕ} (h : i < x.length) :
    (run gs x).getD i false = x.getD i false := by
  obtain ⟨r, hr⟩ := run_prefix gs x
  rw [hr, getD_append_lt h]

/-- The wire written by the first gate. -/
theorem run_cons_new (g : Gate) (gs : List Gate) (x : List Bool) :
    (run (g :: gs) x).getD x.length false = g.value x := by
  rw [run_cons, run_getD_lt _ _ (by simp)]
  simp [List.getD_eq_getElem?_getD]

theorem value_append (g : Gate) (x y : List Bool) (hg : g.WF x.length) :
    g.value (x ++ y) = g.value x := by
  cases g with
  | const b => rfl
  | not i => simp only [Gate.value]; rw [getD_append_lt hg]
  | and i j => simp only [Gate.value]; rw [getD_append_lt hg.1, getD_append_lt hg.2]
  | or i j => simp only [Gate.value]; rw [getD_append_lt hg.1, getD_append_lt hg.2]

theorem all_congr' {α : Type} {l : List α} {f g : α → Bool} (h : ∀ a ∈ l, f a = g a) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.all_cons, h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem any_congr' {α : Type} {l : List α} {f g : α → Bool} (h : ∀ a ∈ l, f a = g a) :
    l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.any_cons, h a (by simp), ih (fun b hb => h b (by simp [hb]))]

/-! ### Conjunction of literals -/

/-- A literal gate: a copy of wire `i` if `b`, its negation otherwise. -/
def litGate (i : ℕ) (b : Bool) : Gate := if b then .and i i else .not i

theorem litGate_value (i : ℕ) (b : Bool) (x : List Bool) :
    (litGate i b).value x = (x.getD i false == b) := by
  cases b <;> simp [litGate, Gate.value]

/-- With the accumulator at wire `a`, append two gates per literal: the literal, then the
conjunction with the accumulator (written at `a + 2`). -/
def andAux : List (ℕ × Bool) → ℕ → List Gate
  | [], _ => []
  | (i, b) :: l, a => litGate i b :: .and a (a + 1) :: andAux l (a + 2)

theorem andAux_length : ∀ (l : List (ℕ × Bool)) (a : ℕ), (andAux l a).length = 2 * l.length
  | [], _ => rfl
  | (i, b) :: l, a => by simp [andAux, andAux_length l]; ring

theorem andAux_spec : ∀ (l : List (ℕ × Bool)) (x : List Bool) (a : ℕ), x.length = a + 1 →
    (∀ p ∈ l, p.1 < x.length) →
    (run (andAux l a) x).getD (a + 2 * l.length) false =
      (x.getD a false && l.all (fun p => x.getD p.1 false == p.2))
  | [], x, a, _, _ => by simp [andAux, run_nil]
  | (i, b) :: l, x, a, hx, hl => by
    have hi : i < x.length := hl (i, b) (by simp)
    set lv := x.getD i false == b
    set x' := x ++ [lv] ++ [x.getD a false && lv] with hx'
    have h2 : (Gate.and a (a + 1)).value (x ++ [lv]) = (x.getD a false && lv) := by
      simp only [Gate.value]; rw [getD_append_lt (by omega)]
      congr 1; simp [List.getD_eq_getElem?_getD, show a + 1 = x.length by omega]
    have hrun : run (andAux ((i, b) :: l) a) x = run (andAux l (a + 2)) x' := by
      rw [andAux, run_cons, run_cons, litGate_value, h2]
    have hlen : x'.length = a + 2 + 1 := by simp [hx']; omega
    have hl' : ∀ p ∈ l, p.1 < x'.length := fun p hp => by
      have := hl p (List.mem_cons_of_mem _ hp); rw [hlen]; omega
    rw [hrun, show a + 2 * ((i, b) :: l).length = (a + 2) + 2 * l.length by simp; ring,
      andAux_spec l x' (a + 2) hlen hl']
    have hacc : x'.getD (a + 2) false = (x.getD a false && lv) := by
      simp [hx', List.getD_eq_getElem?_getD, List.getElem?_append_right, hx]
    have hkeep : ∀ p ∈ l, x'.getD p.1 false = x.getD p.1 false := fun p hp => by
      have := hl p (List.mem_cons_of_mem _ hp)
      rw [hx', List.append_assoc, getD_append_lt this]
    rw [hacc, List.all_cons, all_congr' (fun p hp => by rw [hkeep p hp])]
    simp [lv, Bool.and_assoc]

/-! ### Disjunction of wires -/

/-- With the accumulator at wire `a`, append one gate per wire: the disjunction with it. -/
def orAux : List ℕ → ℕ → List Gate
  | [], _ => []
  | o :: os, a => .or a o :: orAux os (a + 1)

theorem orAux_length : ∀ (os : List ℕ) (a : ℕ), (orAux os a).length = os.length
  | [], _ => rfl
  | o :: os, a => by simp [orAux, orAux_length os]

theorem orAux_spec : ∀ (os : List ℕ) (x : List Bool) (a : ℕ), x.length = a + 1 →
    (∀ o ∈ os, o < x.length) →
    (run (orAux os a) x).getD (a + os.length) false =
      (x.getD a false || os.any (fun o => x.getD o false))
  | [], x, a, _, _ => by simp [orAux, run_nil]
  | o :: os, x, a, hx, hos => by
    have ho : o < x.length := hos o (by simp)
    set x' := x ++ [x.getD a false || x.getD o false] with hx'
    have hrun : run (orAux (o :: os) a) x = run (orAux os (a + 1)) x' := by
      simp [orAux, run_cons, Gate.value, hx']
    have hlen : x'.length = a + 1 + 1 := by simp [hx']; omega
    have hos' : ∀ o' ∈ os, o' < x'.length := fun o' h => by
      have := hos o' (List.mem_cons_of_mem _ h); rw [hlen]; omega
    rw [hrun, show a + (o :: os).length = (a + 1) + os.length by simp; ring,
      orAux_spec os x' (a + 1) hlen hos']
    have hacc : x'.getD (a + 1) false = (x.getD a false || x.getD o false) := by
      simp [hx', List.getD_eq_getElem?_getD, List.getElem?_append_right, hx]
    have hkeep : ∀ o' ∈ os, x'.getD o' false = x.getD o' false := fun o' h => by
      rw [hx', getD_append_lt (hos o' (List.mem_cons_of_mem _ h))]
    rw [hacc, List.any_cons, any_congr' (fun o' h => by rw [hkeep o' h])]
    simp [Bool.or_assoc]


/-! ### Well-formedness of appended gates -/

/-- Gate `k` of `gs`, appended after `b` wires, reads only earlier wires. -/
def GWF (gs : List Gate) (b : ℕ) : Prop := ∀ k (hk : k < gs.length), (gs[k]'hk).WF (b + k)

theorem gwf_nil (b : ℕ) : GWF [] b := fun k hk => by simp at hk
theorem gwf_cons {g : Gate} {gs : List Gate} {b : ℕ} (h1 : g.WF b) (h2 : GWF gs (b + 1)) :
    GWF (g :: gs) b := by
  intro k hk
  cases k with
  | zero => simpa using h1
  | succ k => simpa [show b + (k + 1) = b + 1 + k by ring] using h2 k (by simpa using hk)
theorem gwf_append {g1 g2 : List Gate} {b : ℕ} (h1 : GWF g1 b) (h2 : GWF g2 (b + g1.length)) :
    GWF (g1 ++ g2) b := by
  intro k hk
  by_cases hk1 : k < g1.length
  · rw [List.getElem_append_left hk1]; exact h1 k hk1
  · rw [List.getElem_append_right (by omega)]
    have := h2 (k - g1.length) (by simp at hk; omega)
    rwa [show b + g1.length + (k - g1.length) = b + k by omega] at this

theorem andAux_wf : ∀ (l : List (ℕ × Bool)) (a : ℕ), (∀ p ∈ l, p.1 ≤ a) → GWF (andAux l a) (a + 1)
  | [], _, _ => gwf_nil _
  | (i, b) :: l, a, h => by
    have hi : i ≤ a := h (i, b) (by simp)
    refine gwf_cons ?_ (gwf_cons ?_ ?_)
    · cases b <;> simp [litGate, Gate.WF] <;> omega
    · simp [Gate.WF]
    · have := andAux_wf l (a + 2) (fun p hp => by have := h p (List.mem_cons_of_mem _ hp); omega)
      simpa [show a + 1 + 1 + 1 = a + 2 + 1 by ring] using this

theorem orAux_wf : ∀ (os : List ℕ) (a : ℕ), (∀ o ∈ os, o ≤ a) → GWF (orAux os a) (a + 1)
  | [], _, _ => gwf_nil _
  | o :: os, a, h => by
    refine gwf_cons ?_ ?_
    · have := h o (by simp); simp [Gate.WF]; omega
    · exact orAux_wf os (a + 1) (fun o' h' => by have := h o' (List.mem_cons_of_mem _ h'); omega)

/-! ### Truth-table blocks -/

def allBits : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allBits n).flatMap (fun a => [false :: a, true :: a])

theorem mem_allBits : ∀ (n : ℕ) (a : List Bool), a ∈ allBits n ↔ a.length = n
  | 0, a => by simp [allBits, List.length_eq_zero_iff]
  | n + 1, a => by
    cases a with
    | nil => simp [allBits]
    | cons c a => cases c <;> simp [allBits, mem_allBits n]

theorem zip_all_eq : ∀ (ins : List ℕ) (a : List Bool) (v : ℕ → Bool), a.length = ins.length →
    (ins.zip a).all (fun p => v p.1 == p.2) = (ins.map v == a)
  | [], [], _, _ => rfl
  | i :: ins, c :: a, v, h => by
    have ih := zip_all_eq ins a v (by simpa using h)
    simp only [List.zip_cons_cons, List.all_cons, List.map_cons, ih]
    cases v i <;> cases c <;> simp
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

/-- One conjunction block per assignment, each `2n + 1` gates. -/
def ands (ins : List ℕ) : List (List Bool) → ℕ → List Gate
  | [], _ => []
  | a :: as, b => (.const true :: andAux (ins.zip a) b) ++ ands ins as (b + 1 + 2 * ins.length)

theorem ands_length (ins : List ℕ) : ∀ (as : List (List Bool)) (b : ℕ), (∀ a ∈ as, a.length = ins.length) →
    (ands ins as b).length = as.length * (2 * ins.length + 1)
  | [], _, _ => by simp [ands]
  | a :: as, b, h => by
    rw [ands, List.length_append, ands_length ins as _ (fun a' h' => h a' (List.mem_cons_of_mem _ h'))]
    simp [andAux_length, List.length_zip, h a (by simp)]; ring

theorem ands_spec (ins : List ℕ) : ∀ (as : List (List Bool)) (x : List Bool) (b : ℕ), x.length = b →
    (∀ a ∈ as, a.length = ins.length) → (∀ i ∈ ins, i < b) →
    ∀ j (hj : j < as.length), (run (ands ins as b) x).getD (b + j * (2 * ins.length + 1) + 2 * ins.length) false =
      (ins.map (fun i => x.getD i false) == as[j])
  | [], _, _, _, _, _, j, hj => by simp at hj
  | a :: as, x, b, hx, has, hins, j, hj => by
    have ha : a.length = ins.length := has a (by simp)
    set blk := Gate.const true :: andAux (ins.zip a) b
    set x1 := run blk x with hx1
    have hx1len : x1.length = b + 1 + 2 * ins.length := by
      rw [hx1, run_length]; simp [blk, andAux_length, List.length_zip, ha, hx]; ring
    have hkeep : ∀ i ∈ ins, x1.getD i false = x.getD i false := fun i hi =>
      run_getD_lt _ _ (by rw [hx]; exact hins i hi)
    rw [ands, run_append]
    cases j with
    | zero =>
      rw [run_getD_lt _ _ (by rw [hx1len]; omega)]
      simp only [Nat.zero_mul, Nat.add_zero, hx1, blk, run_cons]
      have := andAux_spec (ins.zip a) (x ++ [(Gate.const true).value x]) b (by simp [hx])
        (fun p hp => by
          have := (List.of_mem_zip hp).1; simp; have := hins _ this; omega)
      rw [List.length_zip, ha, Nat.min_self] at this
      rw [this]
      have hv : ∀ p ∈ ins.zip a, (x ++ [(Gate.const true).value x]).getD p.1 false = x.getD p.1 false :=
        fun p hp => getD_append_lt (by rw [hx]; exact hins _ (List.of_mem_zip hp).1)
      rw [all_congr' (fun p hp => by rw [hv p hp])]
      have hb : (x ++ [(Gate.const true).value x]).getD b false = true := by
        simp [Gate.value, List.getD_eq_getElem?_getD, ← hx]
      rw [hb, Bool.true_and, zip_all_eq ins a (fun i => x.getD i false) ha]
      simp
    | succ j =>
      have := ands_spec ins as x1 (b + 1 + 2 * ins.length) hx1len
        (fun a' h' => has a' (List.mem_cons_of_mem _ h')) (fun i hi => by have := hins i hi; omega) j
        (by simpa using hj)
      rw [show b + (j + 1) * (2 * ins.length + 1) + 2 * ins.length =
        b + 1 + 2 * ins.length + j * (2 * ins.length + 1) + 2 * ins.length by ring, this]
      simp only [List.getElem_cons_succ]
      congr 1
      exact List.map_congr_left (fun i hi => hkeep i hi)

theorem ands_wf (ins : List ℕ) : ∀ (as : List (List Bool)) (b : ℕ), (∀ a ∈ as, a.length = ins.length) →
    (∀ i ∈ ins, i < b) → GWF (ands ins as b) b
  | [], _, _, _ => gwf_nil _
  | a :: as, b, has, hins => by
    have ha : a.length = ins.length := has a (by simp)
    refine gwf_append (gwf_cons (by simp [Gate.WF]) (andAux_wf _ _ (fun p hp => by
      have := hins _ (List.of_mem_zip hp).1; omega))) ?_
    have := ands_wf ins as (b + 1 + 2 * ins.length) (fun a' h' => has a' (List.mem_cons_of_mem _ h'))
      (fun i hi => by have := hins i hi; omega)
    simpa [andAux_length, List.length_zip, ha, show b + (2 * ins.length + 1) = b + 1 + 2 * ins.length by ring]
      using this

/-- The assignments on which `F` is true. -/
def sat (n : ℕ) (F : List Bool → Bool) : List (List Bool) := (allBits n).filter F

theorem sat_length (n : ℕ) (F : List Bool → Bool) : ∀ a ∈ sat n F, a.length = n := fun a ha =>
  (mem_allBits n a).1 (List.mem_filter.1 ha).1

/-- A DNF block computing `F` of the wires `ins`, appended after `b` wires. -/
def dnf (ins : List ℕ) (F : List Bool → Bool) (b : ℕ) : List Gate :=
  let J := (sat ins.length F).length
  let w := 2 * ins.length + 1
  ands ins (sat ins.length F) b ++
    (.const false :: orAux ((List.range J).map (fun j => b + j * w + 2 * ins.length)) (b + J * w))

/-- Its output wire. -/
def dnfOut (ins : List ℕ) (F : List Bool → Bool) (b : ℕ) : ℕ :=
  b + (sat ins.length F).length * (2 * ins.length + 1) + (sat ins.length F).length

theorem dnf_length (ins : List ℕ) (F : List Bool → Bool) (b : ℕ) :
    (dnf ins F b).length = dnfOut ins F b + 1 - b := by
  simp [dnf, dnfOut, ands_length ins _ b (sat_length _ F), orAux_length]; omega

theorem dnf_spec (ins : List ℕ) (F : List Bool → Bool) (x : List Bool) (b : ℕ) (hx : x.length = b)
    (hins : ∀ i ∈ ins, i < b) :
    (run (dnf ins F b) x).getD (dnfOut ins F b) false = F (ins.map (fun i => x.getD i false)) := by
  set n := ins.length
  set as := sat n F
  set J := as.length
  set w := 2 * n + 1
  set x2 := run (ands ins as b) x with hx2
  have hx2len : x2.length = b + J * w := by
    rw [hx2, run_length, ands_length ins as b (sat_length n F), hx]
  rw [dnf, run_append, run_cons]
  set outs := (List.range J).map (fun j => b + j * w + 2 * n)
  have hspec := orAux_spec outs (x2 ++ [(Gate.const false).value x2]) (b + J * w) (by simp [hx2len])
    (fun o ho => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ho
      rw [List.mem_range] at hj; simp [hx2len]
      have : (j + 1) * w ≤ J * w := Nat.mul_le_mul_right _ hj
      simp only [w] at this ⊢; nlinarith)
  rw [show dnfOut ins F b = b + J * w + outs.length by simp [dnfOut, outs, J, w, as, n], hspec]
  have hfalse : (x2 ++ [(Gate.const false).value x2]).getD (b + J * w) false = false := by
    simp [Gate.value, List.getD_eq_getElem?_getD, ← hx2len]
  rw [hfalse, Bool.false_or]
  have hval : ∀ o ∈ outs, (x2 ++ [(Gate.const false).value x2]).getD o false = x2.getD o false := by
    intro o ho
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ho
    rw [List.mem_range] at hj
    apply getD_append_lt; rw [hx2len]
    have : (j + 1) * w ≤ J * w := Nat.mul_le_mul_right _ hj
    simp only [w] at this ⊢; nlinarith
  rw [any_congr' hval]
  -- each output is the test `ins = a_j`
  have hout : ∀ j (hj : j < J), x2.getD (b + j * w + 2 * n) false =
      (ins.map (fun i => x.getD i false) == as[j]) := fun j hj =>
    ands_spec ins as x b hx (sat_length n F) hins j hj
  set v := ins.map (fun i => x.getD i false)
  have hvlen : v.length = n := by simp [v, n]
  calc outs.any (fun o => x2.getD o false)
      = (List.range J).any (fun j => x2.getD (b + j * w + 2 * n) false) := by
        simp [outs, List.any_map, Function.comp_def]
    _ = decide (v ∈ as) := by
        rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
        constructor
        · rintro ⟨j, hj, h⟩
          rw [List.mem_range] at hj
          rw [hout j hj, beq_iff_eq] at h
          rw [h]; exact List.getElem_mem hj
        · intro h
          obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem h
          exact ⟨j, List.mem_range.2 hj, by rw [hout j hj, beq_iff_eq, hjv]⟩
    _ = F v := by
        simp only [as, sat, List.mem_filter, mem_allBits, hvlen, true_and, decide_eq_decide]
        cases F v <;> simp

theorem dnf_wf (ins : List ℕ) (F : List Bool → Bool) (b : ℕ) (hins : ∀ i ∈ ins, i < b) :
    GWF (dnf ins F b) b := by
  set n := ins.length
  set J := (sat n F).length
  set w := 2 * n + 1
  refine gwf_append (ands_wf ins _ b (sat_length n F) hins) ?_
  rw [ands_length ins _ b (sat_length n F)]
  refine gwf_cons (by simp [Gate.WF]) (orAux_wf _ _ ?_)
  intro o ho
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ho
  rw [List.mem_range] at hj
  have : (j + 1) * w ≤ J * w := Nat.mul_le_mul_right _ hj
  simp only [w] at this ⊢; nlinarith

theorem dnfOut_lt (ins : List ℕ) (F : List Bool → Bool) (b : ℕ) : dnfOut ins F b < b + (dnf ins F b).length := by
  rw [dnf_length]; have : b ≤ dnfOut ins F b := by unfold dnfOut; omega
  omega

theorem dnfOut_ge (ins : List ℕ) (F : List Bool → Bool) (b : ℕ) : b ≤ dnfOut ins F b := by
  unfold dnfOut; omega


/-! ### Parallel truth-table blocks -/

/-- A list of finite functions of given input wires, computed one after another after `b` wires;
returns the gates and the output wires. -/
def par : List (List ℕ × (List Bool → Bool)) → ℕ → List Gate × List ℕ
  | [], _ => ([], [])
  | (ins, F) :: rest, b =>
    ((dnf ins F b) ++ (par rest (b + (dnf ins F b).length)).1,
      dnfOut ins F b :: (par rest (b + (dnf ins F b).length)).2)

theorem par_spec : ∀ (fs : List (List ℕ × (List Bool → Bool))) (x : List Bool) (b : ℕ), x.length = b →
    (∀ f ∈ fs, ∀ i ∈ f.1, i < b) →
    (par fs b).2.length = fs.length ∧
    GWF (par fs b).1 b ∧
    (∀ o ∈ (par fs b).2, b ≤ o ∧ o < b + (par fs b).1.length) ∧
    (par fs b).2.Pairwise (· < ·) ∧
    ∀ j (hj : j < fs.length), (run (par fs b).1 x).getD ((par fs b).2.getD j 0) false =
      fs[j].2 (fs[j].1.map (fun i => x.getD i false))
  | [], x, b, _, _ => by simp [par, gwf_nil]
  | (ins, F) :: rest, x, b, hx, hfs => by
    have hins : ∀ i ∈ ins, i < b := hfs (ins, F) (by simp)
    set x1 := run (dnf ins F b) x with hx1
    have hx1len : x1.length = b + (dnf ins F b).length := by rw [hx1, run_length, hx]
    obtain ⟨hl, hwf, hrange, hpw, hval⟩ := par_spec rest x1 (b + (dnf ins F b).length) hx1len
      (fun f hf i hi => by have := hfs f (List.mem_cons_of_mem _ hf) i hi; omega)
    have hout := dnfOut_lt ins F b
    have hge := dnfOut_ge ins F b
    simp only [par]
    refine ⟨by simp [hl], gwf_append (dnf_wf ins F b hins) hwf, ?_, ?_, ?_⟩
    · intro o ho
      rcases List.mem_cons.1 ho with rfl | ho
      · simp; omega
      · have := hrange o ho; simp; omega
    · refine List.Pairwise.cons (fun o ho => by have := hrange o ho; omega) hpw
    · intro j hj
      rw [run_append]
      cases j with
      | zero =>
        simp only [List.getD_cons_zero, List.getElem_cons_zero]
        rw [run_getD_lt _ _ (by rw [hx1len]; omega), dnf_spec ins F x b hx hins]
      | succ j =>
        simp only [List.getD_cons_succ, List.getElem_cons_succ]
        rw [hval j (by simpa using hj)]
        have hj' : j < rest.length := by simpa using hj
        have hm : List.map (fun i => x1.getD i false) rest[j].1 = List.map (fun i => x.getD i false) rest[j].1 :=
          List.map_congr_left (fun i hi => run_getD_lt _ _
            (by rw [hx]; exact hfs _ (List.mem_cons_of_mem _ (List.getElem_mem hj')) i hi))
        rw [hm]

end PPADSIS.SubexpSIS.Compile

end


/-! ## Part: Solutions.Compile_layer -/
section

namespace PPADSIS.SubexpSIS.Compile
open Turing CircuitLowerBound.Tab Classical
open OAI.MetricKMedian.Binary (Machine)

/-! ### Length bounds for one step -/

theorem stepAux_len {K : Type} [DecidableEq K] {Γ : K → Type} {Λ σ : Type} :
    ∀ (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k)) (k : K),
      ((TM2.stepAux q v S).stk k).length ≤ (S k).length + ops q := by
  intro q
  induction q with
  | push k' f q ih =>
    intro v S k
    have := ih v (Function.update S k' (f v :: S k')) k
    simp only [TM2.stepAux, ops]
    refine this.trans ?_
    by_cases h : k = k'
    · subst h; simp only [Function.update_self, List.length_cons]; omega
    · rw [Function.update_of_ne h]; omega
  | peek k' f q ih => intro v S k; have := ih (f v (S k').head?) S k; simp only [TM2.stepAux, ops]; omega
  | pop k' f q ih =>
    intro v S k
    have := ih (f v (S k').head?) (Function.update S k' (S k').tail) k
    simp only [TM2.stepAux, ops]
    refine this.trans ?_
    by_cases h : k = k'
    · subst h; simp only [Function.update_self, List.length_tail]; omega
    · rw [Function.update_of_ne h]; omega
  | load a q ih => intro v S k; have := ih (a v) S k; simp only [TM2.stepAux, ops]; omega
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v S k
    simp only [TM2.stepAux, ops]
    cases f v
    · have := ih₂ v S k; simp only [cond_false]; omega
    · have := ih₁ v S k; simp only [cond_true]; omega
  | goto f => intro v S k; simp [TM2.stepAux]
  | halt => intro v S k; simp [TM2.stepAux]

theorem pref_length_le {α : Type} : ∀ (l : List (Option α)), (pref l).length ≤ l.length
  | [] => by simp [pref]
  | none :: l => by simp [pref]
  | some a :: l => by simp [pref]; exact pref_length_le l

theorem nxt_len (N : TM2ComputableAux Bool Bool) (γ : Case N) (k : N.tm.K) :
    ((nxt N γ).stk k).length ≤ 2 * dep N := by
  have hw : (pref (List.ofFn (γ.2.2 k))).length ≤ dep N := (pref_length_le _).trans (by simp)
  unfold nxt
  rcases γ with ⟨l, v, w⟩
  cases l with
  | none => simpa using hw.trans (by omega)
  | some l =>
    simp only
    have := stepAux_len (N.tm.m l) v (fun k => pref (List.ofFn (w k))) k
    have h2 := ops_le_dep N l
    simp only at hw
    omega


/-! ### Encoding configurations of a library machine -/

section Enc
variable (M : Machine) (H : ℕ)

/-- The machine as a `TM2ComputableAux` over `Bool`. -/
def NM : TM2ComputableAux Bool Bool := ⟨M.tm, Equiv.refl _, Equiv.refl _⟩

/-- Bit positions of a configuration: label (one-hot, with `none`), state (one-hot), and a
(present, value) pair for each stack and height `< H`. -/
abbrev Idx := Option M.Label ⊕ M.State ⊕ (M.K × Fin H × Bool)

abbrev Cf := (NM M).tm.Cfg

variable {M H}

noncomputable def encBit (c : Cf M) : Idx M H → Bool
  | .inl l => decide (c.l = l)
  | .inr (.inl s) => decide (c.var = s)
  | .inr (.inr (k, i, b)) => if b then ((c.stk k)[i.val]?).getD false else ((c.stk k)[i.val]?).isSome

noncomputable def cellR (ρ : Idx M H → Bool) (k : M.K) (i : Fin H) : Option Bool :=
  if ρ (.inr (.inr (k, i, false))) then some (ρ (.inr (.inr (k, i, true)))) else none

noncomputable def labR (ρ : Idx M H → Bool) : Option M.Label :=
  if h : ∃ l, ρ (.inl l) = true then Classical.choose h else none

noncomputable def staR (ρ : Idx M H → Bool) : M.State :=
  if h : ∃ s, ρ (.inr (.inl s)) = true then Classical.choose h else M.initial

noncomputable def caseR (hdep : dep (NM M) ≤ H) (ρ : Idx M H → Bool) : Case (NM M) :=
  (labR ρ, staR ρ, fun k j => cellR ρ k ⟨j.val, by omega⟩)

/-- The predicted bit `p` of the next configuration, from the bits `ρ` of the current one. -/
noncomputable def G (hdep : dep (NM M) ≤ H) (p : Idx M H) (ρ : Idx M H → Bool) : Bool :=
  match p with
  | .inl l => decide ((nxt (NM M) (caseR hdep ρ)).l = l)
  | .inr (.inl s) => decide ((nxt (NM M) (caseR hdep ρ)).var = s)
  | .inr (.inr (k, i, b)) =>
    let seg := (nxt (NM M) (caseR hdep ρ)).stk k
    let cell : Option Bool := if i.val < seg.length then seg[i.val]? else
      (if h : i.val - seg.length + dep (NM M) < H then cellR ρ k ⟨_, h⟩ else none)
    if b then cell.getD false else cell.isSome

/-- The window: label, state, and the top `dep` cells of every stack. -/
noncomputable def isWin : Idx M H → Bool
  | .inl _ => true
  | .inr (.inl _) => true
  | .inr (.inr (_, i, _)) => decide (i.val < dep (NM M))

/-- Cells of the same stack within distance `dep` of the cell `p`. -/
noncomputable def isNbr : Idx M H → Idx M H → Bool
  | .inr (.inr (k, i, _)), .inr (.inr (k', j, _)) =>
    decide (k' = k) && decide (i.val ≤ j.val + dep (NM M)) && decide (j.val ≤ i.val + dep (NM M))
  | _, _ => false

theorem cellR_enc (c : Cf M) (ρ : Idx M H → Bool) (k : M.K) (i : Fin H)
    (h0 : ρ (.inr (.inr (k, i, false))) = encBit c (.inr (.inr (k, i, false))))
    (h1 : ρ (.inr (.inr (k, i, true))) = encBit c (.inr (.inr (k, i, true)))) :
    cellR ρ k i = (c.stk k)[i.val]? := by
  unfold cellR; rw [h0, h1]
  simp only [encBit, if_false, if_true]
  cases (c.stk k)[i.val]? <;> rfl

theorem caseR_eq (hdep : dep (NM M) ≤ H) (c : Cf M) (ρ : Idx M H → Bool)
    (hρ : ∀ q, isWin q = true → ρ q = encBit c q) : caseR hdep ρ = caseOf (NM M) c := by
  have hl : labR ρ = c.l := by
    have hex : ∃ l, ρ (.inl l) = true := ⟨c.l, by rw [hρ _ rfl]; simp [encBit]⟩
    unfold labR; rw [dif_pos hex]
    have := Classical.choose_spec hex
    rw [hρ _ rfl] at this; simp only [encBit, decide_eq_true_eq] at this; exact this.symm
  have hs : staR ρ = c.var := by
    have hex : ∃ s, ρ (.inr (.inl s)) = true := ⟨c.var, by rw [hρ _ rfl]; simp [encBit]⟩
    unfold staR; rw [dif_pos hex]
    have := Classical.choose_spec hex
    rw [hρ _ rfl] at this; simp only [encBit, decide_eq_true_eq] at this; exact this.symm
  simp only [caseR, caseOf, hl, hs]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext k j
  exact cellR_enc c ρ k ⟨j.val, by omega⟩ (hρ _ (by simp [isWin])) (hρ _ (by simp [isWin]))

/-- **One step, semantically**: the predicted bits are the bits of the next configuration. -/
theorem G_correct (hdep : dep (NM M) ≤ H) (c : Cf M) (hc : ∀ k, (c.stk k).length ≤ H)
    (p : Idx M H) (ρ : Idx M H → Bool)
    (hρ : ∀ q, (isWin q || isNbr p q) = true → ρ q = encBit c q) :
    G hdep p ρ = encBit (stay (NM M) c) p := by
  have hcase := caseR_eq hdep c ρ (fun q hq => hρ q (by simp [hq]))
  have hst := stay_eq (NM M) c
  rcases p with l | s | ⟨k, i, b⟩
  · simp only [G, hcase, encBit, hst]
  · simp only [G, hcase, encBit, hst]
  · simp only [G, hcase]
    have hlen := nxt_len (NM M) (caseOf (NM M) c) k
    set seg := (nxt (NM M) (caseOf (NM M) c)).stk k with hseg
    have hcell : ((stay (NM M) c).stk k)[i.val]? =
        if i.val < seg.length then seg[i.val]? else (c.stk k)[i.val - seg.length + dep (NM M)]? := by
      rw [hst]
      simp only
      rw [← hseg]
      split_ifs with h
      · rw [List.getElem?_append_left h]
      · rw [List.getElem?_append_right (by omega), List.getElem?_drop]
        congr 1; omega
    have hcell' : (if i.val < seg.length then seg[i.val]? else
        (if h : i.val - seg.length + dep (NM M) < H then cellR ρ k ⟨_, h⟩ else none)) =
        ((stay (NM M) c).stk k)[i.val]? := by
      rw [hcell]
      by_cases h1 : i.val < seg.length
      · rw [if_pos h1, if_pos h1]
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : i.val - seg.length + dep (NM M) < H
        · simp only [h2, ↓reduceDIte]
          apply cellR_enc
          · apply hρ; simp [isNbr]; omega
          · apply hρ; simp [isNbr]; omega
        · simp only [h2, ↓reduceDIte]; symm
          exact List.getElem?_eq_none (by have := hc k; omega)
    simp only [encBit]
    rw [hseg] at hcell'
    exact congrArg (fun o : Option Bool => if b then o.getD false else o.isSome) hcell'

end Enc


/-! ### One step as a layer of gates -/

section Layer
variable {M : Machine} {H : ℕ}

noncomputable def idxList (M : Machine) (H : ℕ) : List (Idx M H) := (Finset.univ : Finset (Idx M H)).toList

theorem mem_idxList (q : Idx M H) : q ∈ idxList M H := by simp [idxList]
theorem idxList_nodup : (idxList M H).Nodup := Finset.nodup_toList _

/-- The input positions of output bit `p`. -/
noncomputable def ins (p : Idx M H) : List (Idx M H) :=
  (idxList M H).filter (fun q => isWin q || isNbr p q)

/-- Position of `q` in `l` (by `findIdx`, avoiding `BEq` instances). -/
noncomputable def posIn {α : Type} (l : List α) (q : α) : ℕ := l.findIdx (fun q' => decide (q' = q))

theorem posIn_lt {α : Type} {l : List α} {q : α} (hq : q ∈ l) : posIn l q < l.length :=
  List.findIdx_lt_length_of_exists ⟨q, hq, by simp⟩

theorem getElem_posIn {α : Type} {l : List α} {q : α} (hq : q ∈ l) : l[posIn l q]'(posIn_lt hq) = q := by
  have := List.findIdx_getElem (w := posIn_lt hq) (p := fun q' => decide (q' = q))
  exact of_decide_eq_true this

noncomputable def look {α : Type} (l : List α) (bits : List Bool) (q : α) : Bool :=
  bits.getD (posIn l q) false

theorem look_map {α : Type} (l : List α) (ρ : α → Bool) {q : α} (hq : q ∈ l) :
    look l (l.map ρ) q = ρ q := by
  have h := posIn_lt hq
  simp only [look, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h,
    Option.map_some, Option.getD_some, getElem_posIn hq]

noncomputable def layerFs (hdep : dep (NM M) ≤ H) (cw : Idx M H → ℕ) :
    List (List ℕ × (List Bool → Bool)) :=
  (idxList M H).map (fun p => ((ins p).map cw, fun bits => G hdep p (look (ins p) bits)))

noncomputable def layer (hdep : dep (NM M) ≤ H) (cw : Idx M H → ℕ) (b : ℕ) : List Gate × List ℕ :=
  par (layerFs hdep cw) b

noncomputable def newCw (hdep : dep (NM M) ≤ H) (cw : Idx M H → ℕ) (b : ℕ) : Idx M H → ℕ :=
  fun q => (layer hdep cw b).2.getD (posIn (idxList M H) q) 0

theorem layer_spec (hdep : dep (NM M) ≤ H) (cw : Idx M H → ℕ) (b : ℕ) (x : List Bool) (c : Cf M)
    (hx : x.length = b) (hcw : ∀ q, cw q < b) (hval : ∀ q, x.getD (cw q) false = encBit c q)
    (hc : ∀ k, (c.stk k).length ≤ H) :
    (∀ q, (run (layer hdep cw b).1 x).getD (newCw hdep cw b q) false = encBit (stay (NM M) c) q) ∧
    (∀ q, b ≤ newCw hdep cw b q ∧ newCw hdep cw b q < b + (layer hdep cw b).1.length) ∧
    GWF (layer hdep cw b).1 b ∧ Function.Injective (newCw hdep cw b) := by
  obtain ⟨hl, hwf, hrange, hpw, hv⟩ := par_spec (layerFs hdep cw) x b hx (by
    intro f hf i hi
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hf
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hi
    exact hcw q)
  have hlen : (layer hdep cw b).2.length = (idxList M H).length := by
    simpa [layer, layerFs] using hl
  have hj : ∀ q, posIn (idxList M H) q < (layer hdep cw b).2.length := fun q => by
    rw [hlen]; exact posIn_lt (mem_idxList q)
  have hmem : ∀ q, newCw hdep cw b q ∈ (layer hdep cw b).2 := fun q => by
    simp only [newCw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hj q), Option.getD_some]
    exact List.getElem_mem _
  refine ⟨?_, fun q => hrange _ (hmem q), hwf, ?_⟩
  · intro q
    have hjq : posIn (idxList M H) q < (layerFs hdep cw).length := by
      simpa [layerFs] using posIn_lt (mem_idxList q)
    have := hv _ hjq
    rw [show newCw hdep cw b q = (par (layerFs hdep cw) b).2.getD (posIn (idxList M H) q) 0 from rfl,
      show (layer hdep cw b).1 = (par (layerFs hdep cw) b).1 from rfl, this]
    simp only [layerFs, List.getElem_map, getElem_posIn (mem_idxList q), List.map_map]
    apply G_correct hdep c hc q
    intro q' hq'
    have hq'mem : q' ∈ ins q := List.mem_filter.2 ⟨mem_idxList q', hq'⟩
    have := look_map (ins q) (fun q => x.getD (cw q) false) hq'mem
    simp only [Function.comp_def] at this ⊢
    rw [this, hval]
  · intro q1 q2 h
    simp only [newCw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hj _), Option.getD_some] at h
    have hnd := (List.Pairwise.nodup (r := (· < ·)) hpw)
    have hidx := (hnd.getElem_inj_iff).1 h
    have e1 := getElem_posIn (mem_idxList q1)
    have e2 := getElem_posIn (mem_idxList q2)
    rw [← e1, ← e2]
    simp only [hidx]

/-- `t` layers. -/
noncomputable def layers (hdep : dep (NM M) ≤ H) : ℕ → (Idx M H → ℕ) → ℕ → List Gate × (Idx M H → ℕ)
  | 0, cw, _ => ([], cw)
  | t + 1, cw, b =>
    ((layer hdep cw b).1 ++ (layers hdep t (newCw hdep cw b) (b + (layer hdep cw b).1.length)).1,
      (layers hdep t (newCw hdep cw b) (b + (layer hdep cw b).1.length)).2)

/-- **T steps of the machine as `T` layers.** -/
theorem layers_spec (hdep : dep (NM M) ≤ H) : ∀ (t : ℕ) (cw : Idx M H → ℕ) (b : ℕ) (x : List Bool) (c : Cf M),
    x.length = b → (∀ q, cw q < b) → (∀ q, x.getD (cw q) false = encBit c q) →
    (∀ s ≤ t, ∀ k, (((stay (NM M))^[s] c).stk k).length ≤ H) →
    (∀ q, (run (layers hdep t cw b).1 x).getD ((layers hdep t cw b).2 q) false =
      encBit ((stay (NM M))^[t] c) q) ∧
    (∀ q, (layers hdep t cw b).2 q < b + (layers hdep t cw b).1.length) ∧
    GWF (layers hdep t cw b).1 b
  | 0, cw, b, x, c, hx, hcw, hval, _ => by
    refine ⟨fun q => by simpa [layers, run_nil] using hval q, fun q => by simp [layers, hcw], gwf_nil _⟩
  | t + 1, cw, b, x, c, hx, hcw, hval, hc => by
    obtain ⟨hv1, hr1, hw1, -⟩ := layer_spec hdep cw b x c hx hcw hval (hc 0 (by omega))
    set x1 := run (layer hdep cw b).1 x with hx1
    have hx1len : x1.length = b + (layer hdep cw b).1.length := by rw [hx1, run_length, hx]
    obtain ⟨hv, hr, hw⟩ := layers_spec hdep t (newCw hdep cw b) (b + (layer hdep cw b).1.length) x1 (stay (NM M) c)
      hx1len (fun q => (hr1 q).2) hv1
      (fun s hs k => by have := hc (s + 1) (by omega) k; rwa [Function.iterate_succ_apply] at this)
    refine ⟨fun q => ?_, fun q => ?_, gwf_append hw1 hw⟩
    · simp only [layers, run_append]
      rw [hv q, ← Function.iterate_succ_apply]
    · have := hr q; simp only [layers, List.length_append]; omega

end Layer

end PPADSIS.SubexpSIS.Compile

end


/-! ## Part: Solutions.GC_enc -/
section

/-! # Compiling arbitrary `FinTM2` machines: allowed symbols and cell encoding -/

namespace PPADSIS.SubexpSIS.GC
open Turing CircuitLowerBound.Tab Classical PPADSIS.SubexpSIS.Compile

/-! ### Symbols a statement can push -/

def PS {K : Type} {Γ : K → Type} {Λ σ : Type} : TM2.Stmt Γ Λ σ → Set (Σ k, Γ k)
  | .push k f q => Set.range (fun v => (⟨k, f v⟩ : Σ k, Γ k)) ∪ PS q
  | .peek _ _ q => PS q
  | .pop _ _ q => PS q
  | .load _ q => PS q
  | .branch _ q₁ q₂ => PS q₁ ∪ PS q₂
  | .goto _ => ∅
  | .halt => ∅

theorem PS_finite {K : Type} {Γ : K → Type} {Λ σ : Type} [Finite σ] :
    ∀ q : TM2.Stmt Γ Λ σ, (PS q).Finite
  | .push k f q => (Set.finite_range _).union (PS_finite q)
  | .peek _ _ q => PS_finite q
  | .pop _ _ q => PS_finite q
  | .load _ q => PS_finite q
  | .branch _ q₁ q₂ => (PS_finite q₁).union (PS_finite q₂)
  | .goto _ => Set.finite_empty
  | .halt => Set.finite_empty

section A
variable (N : TM2ComputableAux Bool Bool)

/-- The symbols that can ever be on a stack: pushed ones and input symbols. -/
def Allowed : Set (Σ k, N.tm.Γ k) :=
  (⋃ l, PS (N.tm.m l)) ∪ Set.range (fun a : N.tm.Γ N.tm.k₀ => (⟨N.tm.k₀, a⟩ : Σ k, N.tm.Γ k))

theorem allowed_finite : (Allowed N).Finite := by
  have := N.tm.ΛFin; have := N.tm.σFin; have := N.tm.Γk₀Fin
  exact (Set.finite_iUnion (fun l => PS_finite (N.tm.m l))).union (Set.finite_range _)

/-- The allowed symbols of stack `k`. -/
def Sym (k : N.tm.K) : Type := {a : N.tm.Γ k // (⟨k, a⟩ : Σ k, N.tm.Γ k) ∈ Allowed N}

instance (k : N.tm.K) : Finite (Sym N k) := by
  unfold Sym
  have : ((fun a : N.tm.Γ k => (⟨k, a⟩ : Σ k, N.tm.Γ k)) ⁻¹' Allowed N).Finite :=
    (allowed_finite N).preimage (fun a _ b _ h => by simpa using h)
  exact this.to_subtype

noncomputable instance (k : N.tm.K) : Fintype (Sym N k) := Fintype.ofFinite _

/-- Every stack symbol of `c` is allowed. -/
def Good (c : N.tm.Cfg) : Prop := ∀ k, ∀ a ∈ c.stk k, (⟨k, a⟩ : Σ k, N.tm.Γ k) ∈ Allowed N

theorem stepAux_good : ∀ (q : TM2.Stmt N.tm.Γ N.tm.Λ N.tm.σ) (v : N.tm.σ) (S : ∀ k, List (N.tm.Γ k)),
    PS q ⊆ Allowed N → (∀ k, ∀ a ∈ S k, (⟨k, a⟩ : Σ k, N.tm.Γ k) ∈ Allowed N) →
    Good N (TM2.stepAux q v S) := by
  intro q
  induction q with
  | push k' f q ih =>
    intro v S hq hS
    apply ih v _ (fun x hx => hq (Or.inr hx))
    intro k a ha
    by_cases h : k = k'
    · subst h
      simp only [Function.update_self, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact hq (Or.inl ⟨v, rfl⟩)
      · exact hS k a ha
    · rw [Function.update_of_ne h] at ha; exact hS k a ha
  | peek k' f q ih => intro v S hq hS; exact ih _ S hq hS
  | pop k' f q ih =>
    intro v S hq hS
    apply ih _ _ hq
    intro k a ha
    by_cases h : k = k'
    · subst h; simp only [Function.update_self] at ha; exact hS k a (List.mem_of_mem_tail ha)
    · rw [Function.update_of_ne h] at ha; exact hS k a ha
  | load a q ih => intro v S hq hS; exact ih _ S hq hS
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v S hq hS
    simp only [TM2.stepAux]
    cases f v
    · exact ih₂ v S (fun x hx => hq (Or.inr hx)) hS
    · exact ih₁ v S (fun x hx => hq (Or.inl hx)) hS
  | goto f => intro v S _ hS; exact hS
  | halt => intro v S _ hS; exact hS

theorem stay_good (c : N.tm.Cfg) (hc : Good N c) : Good N (stay N c) := by
  rcases c with ⟨l, v, S⟩
  cases l with
  | none => exact hc
  | some l =>
    show Good N (TM2.stepAux (N.tm.m l) v S)
    exact stepAux_good N _ v S (fun x hx => Or.inl (Set.mem_iUnion.2 ⟨l, hx⟩)) hc

theorem iter_good (c : N.tm.Cfg) (hc : Good N c) : ∀ t, Good N ((stay N)^[t] c)
  | 0 => hc
  | t + 1 => by rw [Function.iterate_succ_apply']; exact stay_good N _ (iter_good c hc t)

theorem init_stk (s : List (N.tm.Γ N.tm.k₀)) (k : N.tm.K) :
    (∃ h : k = N.tm.k₀, HEq ((initList N.tm s).stk k) s) ∨ ((initList N.tm s).stk k = [] ∧ k ≠ N.tm.k₀) := by
  by_cases h : k = N.tm.k₀
  · subst h; left; refine ⟨rfl, ?_⟩; simp [initList]
  · right; refine ⟨?_, h⟩; simp [initList, h]

theorem init_good (s : List (N.tm.Γ N.tm.k₀)) : Good N (initList N.tm s) := by
  intro k a ha
  rcases init_stk N s k with ⟨rfl, h⟩ | ⟨h, -⟩
  · exact Or.inr ⟨a, rfl⟩
  · rw [h] at ha; simp at ha

end A


/-! ### Bit positions of a configuration -/

section E
variable (N : TM2ComputableAux Bool Bool) (H : ℕ)

/-- Label (one-hot, with `none`), state (one-hot), and for each stack and height `< H` a one-hot
code of the cell's content (`none` = empty, or an allowed symbol). -/
abbrev Idx := Option N.tm.Λ ⊕ N.tm.σ ⊕ (Σ k : N.tm.K, Fin H × Option (Sym N k))

noncomputable instance : Fintype (Idx N H) := by
  have := N.tm.ΛFin; have := N.tm.σFin; have := N.tm.kFin
  infer_instance

variable {N H}

noncomputable def encBit (c : N.tm.Cfg) : Idx N H → Bool
  | .inl l => decide (c.l = l)
  | .inr (.inl s) => decide (c.var = s)
  | .inr (.inr ⟨k, i, g⟩) => decide ((c.stk k)[i.val]? = g.map Subtype.val)

noncomputable def cellR (ρ : Idx N H → Bool) (k : N.tm.K) (i : Fin H) : Option (N.tm.Γ k) :=
  if h : ∃ a : Sym N k, ρ (.inr (.inr ⟨k, i, some a⟩)) = true then some (Classical.choose h).val else none

noncomputable def labR (ρ : Idx N H → Bool) : Option N.tm.Λ :=
  if h : ∃ l, ρ (.inl l) = true then Classical.choose h else none

noncomputable def staR (ρ : Idx N H → Bool) : N.tm.σ :=
  if h : ∃ s, ρ (.inr (.inl s)) = true then Classical.choose h else N.tm.initialState

noncomputable def caseR (hdep : dep N ≤ H) (ρ : Idx N H → Bool) : Case N :=
  (labR ρ, staR ρ, fun k j => cellR ρ k ⟨j.val, by omega⟩)

/-- The predicted bit `p` of the next configuration. -/
noncomputable def G (hdep : dep N ≤ H) (p : Idx N H) (ρ : Idx N H → Bool) : Bool :=
  match p with
  | .inl l => decide ((nxt N (caseR hdep ρ)).l = l)
  | .inr (.inl s) => decide ((nxt N (caseR hdep ρ)).var = s)
  | .inr (.inr ⟨k, i, g⟩) =>
    let seg := (nxt N (caseR hdep ρ)).stk k
    let cell : Option (N.tm.Γ k) := if i.val < seg.length then seg[i.val]? else
      (if h : i.val - seg.length + dep N < H then cellR ρ k ⟨_, h⟩ else none)
    decide (cell = g.map Subtype.val)

noncomputable def isWin : Idx N H → Bool
  | .inl _ => true
  | .inr (.inl _) => true
  | .inr (.inr ⟨_, i, _⟩) => decide (i.val < dep N)

noncomputable def isNbr : Idx N H → Idx N H → Bool
  | .inr (.inr ⟨k, i, _⟩), .inr (.inr ⟨k', j, _⟩) =>
    decide (k' = k) && decide (i.val ≤ j.val + dep N) && decide (j.val ≤ i.val + dep N)
  | _, _ => false

theorem cellR_enc (c : N.tm.Cfg) (hc : Good N c) (ρ : Idx N H → Bool) (k : N.tm.K) (i : Fin H)
    (h : ∀ g : Option (Sym N k), ρ (.inr (.inr ⟨k, i, g⟩)) = encBit c (.inr (.inr ⟨k, i, g⟩))) :
    cellR ρ k i = (c.stk k)[i.val]? := by
  unfold cellR
  cases hci : (c.stk k)[i.val]? with
  | none =>
    rw [dif_neg]
    rintro ⟨a, ha⟩
    rw [h, encBit, hci] at ha
    have : (none : Option (N.tm.Γ k)) = some a.val := of_decide_eq_true ha
    exact absurd this (by simp)
  | some a =>
    have hmem : a ∈ c.stk k := List.mem_of_getElem? hci
    have hex : ∃ b : Sym N k, ρ (.inr (.inr ⟨k, i, some b⟩)) = true :=
      ⟨⟨a, hc k a hmem⟩, by rw [h, encBit, hci]; exact decide_eq_true rfl⟩
    rw [dif_pos hex]
    have hs := Classical.choose_spec hex
    rw [h, encBit, hci] at hs
    have hs' : some a = some (Classical.choose hex).val := of_decide_eq_true hs
    rw [Option.some.inj hs']

theorem caseR_eq (hdep : dep N ≤ H) (c : N.tm.Cfg) (hc : Good N c) (ρ : Idx N H → Bool)
    (hρ : ∀ q, isWin q = true → ρ q = encBit c q) : caseR hdep ρ = caseOf N c := by
  have hl : labR ρ = c.l := by
    have hex : ∃ l, ρ (.inl l) = true := ⟨c.l, by rw [hρ _ rfl]; simp [encBit]⟩
    unfold labR; rw [dif_pos hex]
    have := Classical.choose_spec hex
    rw [hρ _ rfl] at this; simp only [encBit, decide_eq_true_eq] at this; exact this.symm
  have hs : staR ρ = c.var := by
    have hex : ∃ s, ρ (.inr (.inl s)) = true := ⟨c.var, by rw [hρ _ rfl]; simp [encBit]⟩
    unfold staR; rw [dif_pos hex]
    have := Classical.choose_spec hex
    rw [hρ _ rfl] at this; simp only [encBit, decide_eq_true_eq] at this; exact this.symm
  simp only [caseR, caseOf, hl, hs]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext k j
  exact cellR_enc c hc ρ k ⟨j.val, by omega⟩ (fun g => hρ _ (by simp [isWin]))

theorem G_correct (hdep : dep N ≤ H) (c : N.tm.Cfg) (hgood : Good N c) (hc : ∀ k, (c.stk k).length ≤ H)
    (p : Idx N H) (ρ : Idx N H → Bool)
    (hρ : ∀ q, (isWin q || isNbr p q) = true → ρ q = encBit c q) :
    G hdep p ρ = encBit (stay N c) p := by
  have hcase := caseR_eq hdep c hgood ρ (fun q hq => hρ q (by simp [hq]))
  have hst := stay_eq N c
  rcases p with l | s | ⟨k, i, g⟩
  · simp only [G, hcase, encBit, hst]
  · simp only [G, hcase, encBit, hst]
  · simp only [G, hcase]
    have hlen := nxt_len N (caseOf N c) k
    set seg := (nxt N (caseOf N c)).stk k with hseg
    have hcell : ((stay N c).stk k)[i.val]? =
        if i.val < seg.length then seg[i.val]? else (c.stk k)[i.val - seg.length + dep N]? := by
      rw [hst]
      simp only
      rw [← hseg]
      split_ifs with h
      · rw [List.getElem?_append_left h]
      · rw [List.getElem?_append_right (by omega), List.getElem?_drop]
        congr 1; omega
    have hcell' : (if i.val < seg.length then seg[i.val]? else
        (if h : i.val - seg.length + dep N < H then cellR ρ k ⟨_, h⟩ else none)) =
        ((stay N c).stk k)[i.val]? := by
      rw [hcell]
      by_cases h1 : i.val < seg.length
      · rw [if_pos h1, if_pos h1]
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : i.val - seg.length + dep N < H
        · simp only [h2, ↓reduceDIte]
          apply cellR_enc c hgood
          intro g'
          apply hρ; simp [isNbr]; omega
        · simp only [h2, ↓reduceDIte]; symm
          exact List.getElem?_eq_none (by have := hc k; omega)
    simp only [encBit]
    rw [hseg] at hcell'
    exact congrArg (fun o : Option (N.tm.Γ k) => decide (o = g.map Subtype.val)) hcell'

end E

end PPADSIS.SubexpSIS.GC

end


/-! ## Part: Solutions.GC_layer -/
section

/-! # Compiling arbitrary `FinTM2` machines: one step as a layer of gates -/

namespace PPADSIS.SubexpSIS.GC
open Turing CircuitLowerBound.Tab Classical PPADSIS.SubexpSIS.Compile

section Layer
variable {N : TM2ComputableAux Bool Bool} {H : ℕ}

noncomputable def idxList (N : TM2ComputableAux Bool Bool) (H : ℕ) : List (Idx N H) := (Finset.univ : Finset (Idx N H)).toList

theorem mem_idxList (q : Idx N H) : q ∈ idxList N H := by simp [idxList]
theorem idxList_nodup : (idxList N H).Nodup := Finset.nodup_toList _

/-- The input positions of output bit `p`. -/
noncomputable def ins (p : Idx N H) : List (Idx N H) :=
  (idxList N H).filter (fun q => isWin q || isNbr p q)

/-- Position of `q` in `l` (by `findIdx`, avoiding `BEq` instances). -/
noncomputable def layerFs (hdep : dep N ≤ H) (cw : Idx N H → ℕ) :
    List (List ℕ × (List Bool → Bool)) :=
  (idxList N H).map (fun p => ((ins p).map cw, fun bits => G hdep p (look (ins p) bits)))

noncomputable def layer (hdep : dep N ≤ H) (cw : Idx N H → ℕ) (b : ℕ) : List Gate × List ℕ :=
  par (layerFs hdep cw) b

noncomputable def newCw (hdep : dep N ≤ H) (cw : Idx N H → ℕ) (b : ℕ) : Idx N H → ℕ :=
  fun q => (layer hdep cw b).2.getD (posIn (idxList N H) q) 0

theorem layer_spec (hdep : dep N ≤ H) (cw : Idx N H → ℕ) (b : ℕ) (x : List Bool) (c : N.tm.Cfg)
    (hx : x.length = b) (hcw : ∀ q, cw q < b) (hval : ∀ q, x.getD (cw q) false = encBit c q)
    (hgood : Good N c) (hc : ∀ k, (c.stk k).length ≤ H) :
    (∀ q, (run (layer hdep cw b).1 x).getD (newCw hdep cw b q) false = encBit (stay N c) q) ∧
    (∀ q, b ≤ newCw hdep cw b q ∧ newCw hdep cw b q < b + (layer hdep cw b).1.length) ∧
    GWF (layer hdep cw b).1 b ∧ Function.Injective (newCw hdep cw b) := by
  obtain ⟨hl, hwf, hrange, hpw, hv⟩ := par_spec (layerFs hdep cw) x b hx (by
    intro f hf i hi
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hf
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hi
    exact hcw q)
  have hlen : (layer hdep cw b).2.length = (idxList N H).length := by
    simpa [layer, layerFs] using hl
  have hj : ∀ q, posIn (idxList N H) q < (layer hdep cw b).2.length := fun q => by
    rw [hlen]; exact posIn_lt (mem_idxList q)
  have hmem : ∀ q, newCw hdep cw b q ∈ (layer hdep cw b).2 := fun q => by
    simp only [newCw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hj q), Option.getD_some]
    exact List.getElem_mem _
  refine ⟨?_, fun q => hrange _ (hmem q), hwf, ?_⟩
  · intro q
    have hjq : posIn (idxList N H) q < (layerFs hdep cw).length := by
      simpa [layerFs] using posIn_lt (mem_idxList q)
    have := hv _ hjq
    rw [show newCw hdep cw b q = (par (layerFs hdep cw) b).2.getD (posIn (idxList N H) q) 0 from rfl,
      show (layer hdep cw b).1 = (par (layerFs hdep cw) b).1 from rfl, this]
    simp only [layerFs, List.getElem_map, getElem_posIn (mem_idxList q), List.map_map]
    apply G_correct hdep c hgood hc q
    intro q' hq'
    have hq'mem : q' ∈ ins q := List.mem_filter.2 ⟨mem_idxList q', hq'⟩
    have := look_map (ins q) (fun q => x.getD (cw q) false) hq'mem
    simp only [Function.comp_def] at this ⊢
    rw [this, hval]
  · intro q1 q2 h
    simp only [newCw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hj _), Option.getD_some] at h
    have hnd := (List.Pairwise.nodup (r := (· < ·)) hpw)
    have hidx := (hnd.getElem_inj_iff).1 h
    have e1 := getElem_posIn (mem_idxList q1)
    have e2 := getElem_posIn (mem_idxList q2)
    rw [← e1, ← e2]
    simp only [hidx]

/-- `t` layers. -/
noncomputable def layers (hdep : dep N ≤ H) : ℕ → (Idx N H → ℕ) → ℕ → List Gate × (Idx N H → ℕ)
  | 0, cw, _ => ([], cw)
  | t + 1, cw, b =>
    ((layer hdep cw b).1 ++ (layers hdep t (newCw hdep cw b) (b + (layer hdep cw b).1.length)).1,
      (layers hdep t (newCw hdep cw b) (b + (layer hdep cw b).1.length)).2)

/-- **T steps of the machine as `T` layers.** -/
theorem layers_spec (hdep : dep N ≤ H) : ∀ (t : ℕ) (cw : Idx N H → ℕ) (b : ℕ) (x : List Bool) (c : N.tm.Cfg),
    x.length = b → (∀ q, cw q < b) → (∀ q, x.getD (cw q) false = encBit c q) → Good N c →
    (∀ s ≤ t, ∀ k, (((stay N)^[s] c).stk k).length ≤ H) →
    (∀ q, (run (layers hdep t cw b).1 x).getD ((layers hdep t cw b).2 q) false =
      encBit ((stay N)^[t] c) q) ∧
    (∀ q, (layers hdep t cw b).2 q < b + (layers hdep t cw b).1.length) ∧
    GWF (layers hdep t cw b).1 b
  | 0, cw, b, x, c, hx, hcw, hval, _, _ => by
    refine ⟨fun q => by simpa [layers, run_nil] using hval q, fun q => by simp [layers, hcw], gwf_nil _⟩
  | t + 1, cw, b, x, c, hx, hcw, hval, hg, hc => by
    obtain ⟨hv1, hr1, hw1, -⟩ := layer_spec hdep cw b x c hx hcw hval hg (hc 0 (by omega))
    set x1 := run (layer hdep cw b).1 x with hx1
    have hx1len : x1.length = b + (layer hdep cw b).1.length := by rw [hx1, run_length, hx]
    obtain ⟨hv, hr, hw⟩ := layers_spec hdep t (newCw hdep cw b) (b + (layer hdep cw b).1.length) x1 (stay N c)
      hx1len (fun q => (hr1 q).2) hv1 (stay_good N c hg)
      (fun s hs k => by have := hc (s + 1) (by omega) k; rwa [Function.iterate_succ_apply] at this)
    refine ⟨fun q => ?_, fun q => ?_, gwf_append hw1 hw⟩
    · simp only [layers, run_append]
      rw [hv q, ← Function.iterate_succ_apply]
    · have := hr q; simp only [layers, List.length_append]; omega

end Layer

end PPADSIS.SubexpSIS.GC

end


/-! ## Part: Solutions.Compile_main -/
section

namespace PPADSIS.SubexpSIS.Compile
open Turing CircuitLowerBound.Tab Classical
open OAI.MetricKMedian.Binary (Machine)

variable {M : Machine}

/-! ### Stack heights along a run -/

theorem stay_len (c : Cf M) (k : M.K) :
    ((stay (NM M) c).stk k).length ≤ max (c.stk k).length (dep (NM M)) + dep (NM M) := by
  rw [stay_eq]
  simp only [List.length_append, List.length_drop]
  have := nxt_len (NM M) (caseOf (NM M) c) k
  omega

theorem iter_len (c : Cf M) (k : M.K) : ∀ s : ℕ,
    (((stay (NM M))^[s] c).stk k).length ≤ max (c.stk k).length (dep (NM M)) + s * dep (NM M)
  | 0 => by simp
  | s + 1 => by
    rw [Function.iterate_succ_apply']
    have h1 := stay_len ((stay (NM M))^[s] c) k
    have h2 := iter_len c k s
    have : max (((stay (NM M))^[s] c).stk k).length (dep (NM M)) ≤
        max (c.stk k).length (dep (NM M)) + s * dep (NM M) := by
      apply max_le h2; omega
    nlinarith

/-! ### Halting -/

theorem stay_halted (c : Cf M) (h : c.l = none) : stay (NM M) c = c := by
  rcases c with ⟨l, v, S⟩
  simp only at h; subst h
  rfl

theorem iter_halted (c : Cf M) (h : c.l = none) : ∀ j, (stay (NM M))^[j] c = c
  | 0 => rfl
  | j + 1 => by rw [Function.iterate_succ_apply, stay_halted c h, iter_halted c h j]

theorem iter_of_evalsTo {c₀ c : Cf M} {T : ℕ}
    (h : StateTransition.EvalsToInTime (NM M).tm.step c₀ (some c) T) (hc : c.l = none) :
    (stay (NM M))^[T] c₀ = c := by
  have h1 := stay_of_evals (NM M) h.steps h.evals_in_steps
  have : T = (T - h.steps) + h.steps := by have := h.steps_le_m; omega
  rw [this, Function.iterate_add_apply, h1, iter_halted c hc]

/-! ### The initial configuration -/

theorem init_stk (x : List Bool) (k : M.K) :
    (initList (NM M).tm x).stk k = if k = M.input then x else [] := by
  by_cases h : k = M.input
  · subst h; simp [initList, NM, Machine.tm]; rfl
  · simp [initList, NM, Machine.tm, h]

/-- The constant-or-copy function producing bit `q` of the start configuration on `n` inputs. -/
noncomputable def initF (n : ℕ) {H : ℕ} : Idx M H → List ℕ × (List Bool → Bool)
  | .inl l => ([], fun _ => decide (some M.main = l))
  | .inr (.inl s) => ([], fun _ => decide (M.initial = s))
  | .inr (.inr (k, i, b)) =>
    if k = M.input ∧ i.val < n then (if b then ([i.val], fun bits => bits.headD false) else ([], fun _ => true))
    else ([], fun _ => false)

theorem cellBool (l : List Bool) (i : ℕ) (b : Bool) :
    (if b then (l[i]?).getD false else (l[i]?).isSome) =
      (if i < l.length then (if b then l.getD i false else true) else false) := by
  by_cases h : i < l.length
  · cases b <;> simp [h, List.getD_eq_getElem?_getD]
  · have : l[i]? = none := List.getElem?_eq_none (by omega)
    cases b <;> simp [h, this]

theorem encBit_init_cell (x : List Bool) {H : ℕ} (k : M.K) (i : Fin H) (b : Bool) :
    encBit (H := H) (initList (NM M).tm x) (.inr (.inr (k, i, b))) =
      (if k = M.input then (if i.val < x.length then (if b then x.getD i.val false else true) else false)
        else false) := by
  by_cases hk : k = M.input
  · subst hk
    have hs : (initList (NM M).tm x).stk M.input = x := by rw [init_stk]; simp only [if_true]; rfl
    rw [if_pos rfl, ← cellBool]
    show (if b then (((initList (NM M).tm x).stk M.input)[i.val]?).getD false
      else (((initList (NM M).tm x).stk M.input)[i.val]?).isSome) = _
    rw [hs]; rfl
  · have hs : (initList (NM M).tm x).stk k = [] := by rw [init_stk]; simp only [hk, if_false]; rfl
    rw [if_neg hk]
    show (if b then (((initList (NM M).tm x).stk k)[i.val]?).getD false
      else (((initList (NM M).tm x).stk k)[i.val]?).isSome) = false
    rw [hs]; cases b <;> rfl

theorem initF_spec (n H : ℕ) (x : List Bool) (hx : x.length = n) (q : Idx M H) :
    (initF n q).2 ((initF n q).1.map (fun i => x.getD i false)) = encBit (initList (NM M).tm x) q := by
  rcases q with l | s | ⟨k, i, b⟩
  · simp [initF, encBit, initList, NM, Machine.tm, eq_comm]
  · simp [initF, encBit, initList, NM, Machine.tm, eq_comm]
  · rw [encBit_init_cell, hx]
    by_cases hk : k = M.input <;> by_cases hi : i.val < n
    · cases b <;> simp [initF, hk, hi]
    · simp [initF, hk, hi]
    · simp [initF, hk]
    · simp [initF, hk]

theorem initF_ins (n H : ℕ) (q : Idx M H) : ∀ i ∈ (initF n q).1, i < n := by
  rcases q with l | s | ⟨k, i, b⟩ <;> simp only [initF]
  · simp
  · simp
  · split_ifs with h1 h2
    · simp [h1.2]
    · simp
    · simp

noncomputable def initPar (n H : ℕ) : List Gate × List ℕ := par ((idxList M H).map (initF n)) n

noncomputable def initCw (n H : ℕ) : Idx M H → ℕ :=
  fun q => (initPar (M := M) n H).2.getD (posIn (idxList M H) q) 0

theorem initPar_spec (n H : ℕ) (x : List Bool) (hx : x.length = n) :
    (∀ q, (run (initPar (M := M) n H).1 x).getD (initCw n H q) false = encBit (initList (NM M).tm x) q) ∧
    (∀ q, initCw (M := M) n H q < n + (initPar (M := M) n H).1.length) ∧
    GWF (initPar (M := M) n H).1 n ∧ Function.Injective (initCw (M := M) n H) := by
  obtain ⟨hl, hwf, hrange, hpw, hv⟩ := par_spec ((idxList M H).map (initF n)) x n hx (by
    intro f hf i hi
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hf
    exact initF_ins n H p i hi)
  have hj : ∀ q, posIn (idxList M H) q < (initPar (M := M) n H).2.length := fun q => by
    simp only [initPar, hl, List.length_map]; exact posIn_lt (mem_idxList q)
  have hmem : ∀ q, initCw (M := M) n H q ∈ (initPar (M := M) n H).2 := fun q => by
    simp only [initCw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hj q), Option.getD_some]
    exact List.getElem_mem _
  refine ⟨?_, fun q => (hrange _ (hmem q)).2, hwf, ?_⟩
  · intro q
    have hjq : posIn (idxList M H) q < ((idxList M H).map (initF n)).length := by
      simpa using posIn_lt (mem_idxList q)
    have := hv _ hjq
    rw [show initCw (M := M) n H q = (par ((idxList M H).map (initF n)) n).2.getD (posIn (idxList M H) q) 0 from rfl,
      show (initPar (M := M) n H).1 = (par ((idxList M H).map (initF n)) n).1 from rfl, this]
    simp only [List.getElem_map, getElem_posIn (mem_idxList q)]
    exact initF_spec n H x hx q
  · intro q1 q2 h
    simp only [initCw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hj _), Option.getD_some] at h
    have hnd := (List.Pairwise.nodup (r := (· < ·)) hpw)
    have hidx := (hnd.getElem_inj_iff).1 h
    rw [← getElem_posIn (mem_idxList q1), ← getElem_posIn (mem_idxList q2)]
    simp only [hidx]


/-! ### Injectivity of the wiring (independent of the input) -/

theorem newCw_inj {H : ℕ} (hdep : dep (NM M) ≤ H) (cw : Idx M H → ℕ) (b : ℕ) (hcw : ∀ q, cw q < b) :
    Function.Injective (newCw hdep cw b) ∧ ∀ q, newCw hdep cw b q < b + (layer hdep cw b).1.length := by
  obtain ⟨hl, -, hrange, hpw, -⟩ := par_spec (layerFs hdep cw) (List.replicate b false) b (by simp) (by
    intro f hf i hi
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hf
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hi
    exact hcw q)
  have hlen : (layer hdep cw b).2.length = (idxList M H).length := by
    simpa [layer, layerFs] using hl
  have hj : ∀ q, posIn (idxList M H) q < (layer hdep cw b).2.length := fun q => by
    rw [hlen]; exact posIn_lt (mem_idxList q)
  have hmem : ∀ q, newCw hdep cw b q ∈ (layer hdep cw b).2 := fun q => by
    simp only [newCw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hj q), Option.getD_some]
    exact List.getElem_mem _
  refine ⟨?_, fun q => (hrange _ (hmem q)).2⟩
  intro q1 q2 h
  simp only [newCw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hj _), Option.getD_some] at h
  have hnd := (List.Pairwise.nodup (r := (· < ·)) hpw)
  have hidx := (hnd.getElem_inj_iff).1 h
  rw [← getElem_posIn (mem_idxList q1), ← getElem_posIn (mem_idxList q2)]
  simp only [hidx]

theorem layers_inj {H : ℕ} (hdep : dep (NM M) ≤ H) : ∀ (t : ℕ) (cw : Idx M H → ℕ) (b : ℕ),
    Function.Injective cw → (∀ q, cw q < b) → Function.Injective (layers hdep t cw b).2
  | 0, cw, b, hi, _ => hi
  | t + 1, cw, b, _, hcw => by
    obtain ⟨hi', hr'⟩ := newCw_inj hdep cw b hcw
    exact layers_inj hdep t _ _ hi' hr'

/-! ### The compiled circuit -/

theorem halt_stk (s : List Bool) (k : M.K) :
    (haltList (NM M).tm s).stk k = if k = M.output then s else [] := by
  by_cases h : k = M.output
  · subst h; simp [haltList, NM, Machine.tm]; rfl
  · simp [haltList, NM, Machine.tm, h]

theorem encBit_halt_out (s : List Bool) {H : ℕ} (i : Fin H) :
    encBit (H := H) (haltList (NM M).tm s) (.inr (.inr (M.output, i, true))) = s.getD i.val false := by
  have hs : (haltList (NM M).tm s).stk M.output = s := by
    have e := halt_stk (M := M) s M.output; rw [e]; simp only [if_true]; rfl
  show ((((haltList (NM M).tm s).stk M.output)[i.val]?).getD false) = _
  rw [hs, List.getD_eq_getElem?_getD]; rfl

variable (M)

noncomputable def height (n m T : ℕ) : ℕ := max (n + (T + 1) * dep (NM M)) m

theorem dep_le_height (n m T : ℕ) : dep (NM M) ≤ height M n m T := by
  unfold height; have : dep (NM M) ≤ (T + 1) * dep (NM M) := Nat.le_mul_of_pos_left _ (by omega)
  omega

noncomputable def outWire (n m T : ℕ) (cwT : Idx M (height M n m T) → ℕ) (i : ℕ) : ℕ :=
  if h : i < height M n m T then cwT (.inr (.inr (M.output, ⟨i, h⟩, true))) else 0

/-- **The compiled circuit**: the start block, `T` step layers, and the first `m` output cells. -/
noncomputable def circ (n m T : ℕ) : Circuit :=
  let H := height M n m T
  let I := initPar (M := M) n H
  let Ls := layers (dep_le_height M n m T) T (initCw n H) (n + I.1.length)
  ⟨n, I.1 ++ Ls.1, (List.range m).map (outWire M n m T Ls.2)⟩

variable {M}

theorem eval_eq_run (C : Circuit) (x : List Bool) :
    C.eval x = C.outs.map (fun o => (run C.gates x).getD o false) := rfl

/-- **Correctness and well-formedness of the compiled circuit.** -/
theorem circ_spec (n m T : ℕ) :
    (circ M n m T).WF ∧ (circ M n m T).nIn = n ∧ (circ M n m T).outs.length = m ∧
    ∀ (x s : List Bool), x.length = n → s.length = m →
      StateTransition.EvalsToInTime (NM M).tm.step (initList (NM M).tm x) (some (haltList (NM M).tm s)) T →
      (circ M n m T).eval x = s := by
  set H := height M n m T with hH
  have hdep := dep_le_height M n m T
  set I := initPar (M := M) n H with hI
  set Ls := layers hdep T (initCw n H) (n + I.1.length) with hLs
  -- facts that hold for every input of length n (instantiated at a dummy input)
  have hfacts : ∀ x : List Bool, x.length = n →
      (∀ q, (run Ls.1 (run I.1 x)).getD (Ls.2 q) false =
        encBit ((stay (NM M))^[T] (initList (NM M).tm x)) q) ∧
      (∀ q, Ls.2 q < n + I.1.length + Ls.1.length) ∧ GWF Ls.1 (n + I.1.length) := by
    intro x hx
    obtain ⟨hv0, hr0, hw0, -⟩ := initPar_spec (M := M) n H x hx
    have hx1 : (run I.1 x).length = n + I.1.length := by rw [run_length, hx]
    exact layers_spec hdep T (initCw n H) _ (run I.1 x) (initList (NM M).tm x) hx1 hr0 hv0
      (fun s' hs' k => by
        refine (iter_len _ k s').trans ?_
        have h0 : ((initList (NM M).tm x).stk k).length ≤ n := by
          have e := init_stk (M := M) x k
          rw [e]; split_ifs
          · exact hx.le
          · exact Nat.zero_le _
        have h1 : max ((initList (NM M).tm x).stk k).length (dep (NM M)) ≤ n + dep (NM M) :=
          max_le (by omega) (by omega)
        have h2 : s' * dep (NM M) ≤ T * dep (NM M) := Nat.mul_le_mul_right _ hs'
        have h3 : n + (T + 1) * dep (NM M) ≤ height M n m T := le_max_left _ _
        have h4 : (T + 1) * dep (NM M) = T * dep (NM M) + dep (NM M) := by ring
        omega)
  obtain ⟨-, hr, hw⟩ := hfacts (List.replicate n false) (by simp)
  obtain ⟨-, -, hwI, hinjI⟩ := initPar_spec (M := M) n H (List.replicate n false) (by simp)
  have hrI := (initPar_spec (M := M) n H (List.replicate n false) (by simp)).2.1
  have hinj := layers_inj hdep T (initCw n H) (n + I.1.length) hinjI hrI
  have hmH : m ≤ H := le_max_right _ _
  have hmH' : m ≤ height M n m T := le_max_right _ _
  have hout : ∀ i (hi : i < m), outWire M n m T Ls.2 i =
      Ls.2 (.inr (.inr (M.output, ⟨i, lt_of_lt_of_le hi hmH'⟩, true))) :=
    fun i hi => by simp only [outWire]; rw [dif_pos (lt_of_lt_of_le hi hmH')]
  refine ⟨⟨?_, ?_, ?_⟩, rfl, by simp [circ], ?_⟩
  · intro k hk
    exact gwf_append hwI (by simpa using hw) k hk
  · intro o ho
    simp only [circ, List.mem_map, List.mem_range] at ho
    obtain ⟨i, hi, rfl⟩ := ho
    rw [← hLs, hout i hi]
    have := hr (.inr (.inr (M.output, ⟨i, lt_of_lt_of_le hi hmH'⟩, true)))
    show _ < n + (I.1 ++ Ls.1).length
    rw [List.length_append]; omega
  · simp only [circ]
    rw [← hLs]
    apply List.Nodup.map_on _ List.nodup_range
    intro i hi j hj h
    rw [List.mem_range] at hi hj
    rw [hout i hi, hout j hj] at h
    have := hinj h
    simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and, and_true] at this
    exact this
  · intro x s hx hs hrun
    have hT := iter_of_evalsTo hrun rfl
    obtain ⟨hv, -, -⟩ := hfacts x hx
    rw [eval_eq_run]
    simp only [circ, run_append]
    rw [← hI, ← hLs]
    apply List.ext_getElem (by simp [hs])
    intro i hi1 hi2
    simp only [List.length_map, List.length_range] at hi1
    simp only [List.getElem_map, List.getElem_range]
    rw [hout i hi1, hv, hT]
    rw [encBit_halt_out]
    simp [List.getD_eq_getElem?_getD, hi2]


/-! ### Size bounds -/

theorem allBits_length : ∀ n, (allBits n).length = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    simp only [allBits, List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
      List.sum_replicate, smul_eq_mul]
    rw [allBits_length n]; ring

/-- The cost of a DNF block on `d` inputs. -/
def dnfCost (d : ℕ) : ℕ := 2 ^ d * (2 * d + 2) + 1

theorem dnf_length_le (ins : List ℕ) (F : List Bool → Bool) (b : ℕ) :
    (dnf ins F b).length ≤ dnfCost ins.length := by
  have hJ : (sat ins.length F).length ≤ 2 ^ ins.length := by
    rw [← allBits_length]; exact List.length_filter_le _ _
  simp only [dnf, List.length_append, List.length_cons, ands_length ins _ b (sat_length _ F),
    orAux_length, List.length_map, List.length_range, dnfCost]
  nlinarith

theorem dnfCost_mono {a b : ℕ} (h : a ≤ b) : dnfCost a ≤ dnfCost b := by
  unfold dnfCost
  have := Nat.mul_le_mul (Nat.pow_le_pow_right (show 0 < 2 by norm_num) h) (show 2 * a + 2 ≤ 2 * b + 2 by omega)
  omega

theorem par_length_le (D : ℕ) : ∀ (fs : List (List ℕ × (List Bool → Bool))) (b : ℕ),
    (∀ f ∈ fs, f.1.length ≤ D) → (par fs b).1.length ≤ fs.length * dnfCost D
  | [], _, _ => by simp [par]
  | (ins, F) :: rest, b, h => by
    simp only [par, List.length_append, List.length_cons]
    have h1 := (dnf_length_le ins F b).trans (dnfCost_mono (h (ins, F) (by simp)))
    have h2 := par_length_le D rest (b + (dnf ins F b).length) (fun f hf => h f (List.mem_cons_of_mem _ hf))
    nlinarith

theorem length_filter_or_le {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter (fun a => p a || q a)).length ≤ (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases hp : p a <;> by_cases hq : q a <;> simp [List.filter_cons, hp, hq] <;> omega

theorem length_le_of_injOn {α β : Type} [Fintype β] (l : List α) (hl : l.Nodup) (f : α → β)
    (hf : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : l.length ≤ Fintype.card β := by
  rw [← List.length_map (f := f)]
  exact List.Nodup.length_le_card (List.Nodup.map_on (fun a ha b hb h => hf a ha b hb h) hl)

/-- The number of inputs read by one output bit. -/
noncomputable def insBound (M : Machine) : ℕ :=
  Fintype.card (Option M.Label) + Fintype.card M.State + Fintype.card M.K * (dep (NM M) * 2) +
    (2 * dep (NM M) + 1) * 2

theorem isWin_cell {H : ℕ} (k : M.K) (i : Fin H) (b : Bool) :
    isWin (.inr (.inr (k, i, b)) : Idx M H) = decide (i.val < dep (NM M)) := rfl
theorem isNbr_cell {H : ℕ} (k k' : M.K) (i j : Fin H) (b c : Bool) :
    isNbr (.inr (.inr (k, i, b)) : Idx M H) (.inr (.inr (k', j, c))) =
      (decide (k' = k) && decide (i.val ≤ j.val + dep (NM M)) && decide (j.val ≤ i.val + dep (NM M))) := rfl
theorem isNbr_cell_inl {H : ℕ} (k : M.K) (i : Fin H) (b : Bool) (l : Option M.Label) :
    isNbr (.inr (.inr (k, i, b)) : Idx M H) (.inl l) = false := rfl
theorem isNbr_cell_inrl {H : ℕ} (k : M.K) (i : Fin H) (b : Bool) (s : M.State) :
    isNbr (.inr (.inr (k, i, b)) : Idx M H) (.inr (.inl s)) = false := rfl

theorem card_win : Fintype.card (Option M.Label ⊕ M.State ⊕ (M.K × Fin (dep (NM M)) × Bool)) =
    Fintype.card (Option M.Label) + Fintype.card M.State + Fintype.card M.K * (dep (NM M) * 2) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring

theorem win_length_le (H : ℕ) :
    ((idxList M H).filter isWin).length ≤
      Fintype.card (Option M.Label) + Fintype.card M.State + Fintype.card M.K * (dep (NM M) * 2) := by
  have hdep := one_le_dep (NM M)
  let f : Idx M H → Option M.Label ⊕ M.State ⊕ (M.K × Fin (dep (NM M)) × Bool) := fun q =>
    match q with
    | .inl l => .inl l
    | .inr (.inl s) => .inr (.inl s)
    | .inr (.inr (k, i, b)) => .inr (.inr (k, ⟨i.val % dep (NM M), Nat.mod_lt _ (by omega)⟩, b))
  have := length_le_of_injOn ((idxList M H).filter isWin) (idxList_nodup.filter isWin) f (by
    intro a ha b hb hab
    have ha' := (List.mem_filter.1 ha).2
    have hb' := (List.mem_filter.1 hb).2
    rcases a with l | s | ⟨k, i, c⟩ <;> rcases b with l' | s' | ⟨k', i', c'⟩ <;>
      simp only [f, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq, Fin.mk.injEq] at hab
    · rw [hab]
    · rw [hab]
    · obtain ⟨rfl, h2, rfl⟩ := hab
      rw [isWin_cell, decide_eq_true_eq] at ha' hb'
      rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h2
      rw [Fin.ext h2])
  rwa [card_win] at this

theorem nbr_length_le {H : ℕ} (p : Idx M H) :
    ((idxList M H).filter (isNbr p)).length ≤ (2 * dep (NM M) + 1) * 2 := by
  rcases p with l | s | ⟨k, i, b⟩
  · have : ∀ q : Idx M H, isNbr (.inl l) q = false := fun q => by rcases q with _ | _ | _ <;> rfl
    rw [List.filter_eq_nil_iff.2 (fun q _ => by simp [this])]; simp
  · have : ∀ q : Idx M H, isNbr (.inr (.inl s)) q = false := fun q => by rcases q with _ | _ | _ <;> rfl
    rw [List.filter_eq_nil_iff.2 (fun q _ => by simp [this])]; simp
  · let f : Idx M H → Fin (2 * dep (NM M) + 1) × Bool := fun q =>
      match q with
      | .inr (.inr (_, j, c)) => (⟨(j.val + dep (NM M) - i.val) % (2 * dep (NM M) + 1), Nat.mod_lt _ (by omega)⟩, c)
      | _ => (⟨0, by omega⟩, false)
    have := length_le_of_injOn ((idxList M H).filter (isNbr (.inr (.inr (k, i, b)))))
      (idxList_nodup.filter _) f (by
      intro a ha c hc hac
      have ha' := (List.mem_filter.1 ha).2
      have hc' := (List.mem_filter.1 hc).2
      rcases a with l1 | s1 | ⟨k1, j1, c1⟩
      · rw [isNbr_cell_inl] at ha'; exact absurd ha' (by simp)
      · rw [isNbr_cell_inrl] at ha'; exact absurd ha' (by simp)
      rcases c with l2 | s2 | ⟨k2, j2, c2⟩
      · rw [isNbr_cell_inl] at hc'; exact absurd hc' (by simp)
      · rw [isNbr_cell_inrl] at hc'; exact absurd hc' (by simp)
      rw [isNbr_cell] at ha' hc'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ha' hc'
      obtain ⟨⟨rfl, ha1⟩, ha2⟩ := ha'
      obtain ⟨⟨rfl, hc1⟩, hc2⟩ := hc'
      simp only [f, Prod.mk.injEq, Fin.mk.injEq] at hac
      obtain ⟨h1, rfl⟩ := hac
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
      have : j1 = j2 := Fin.ext (by omega)
      rw [this])
    have hcard : Fintype.card (Fin (2 * dep (NM M) + 1) × Bool) = (2 * dep (NM M) + 1) * 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    rwa [hcard] at this

theorem ins_length_le {H : ℕ} (p : Idx M H) : (ins p).length ≤ insBound M := by
  calc (ins p).length
      ≤ ((idxList M H).filter isWin).length + ((idxList M H).filter (isNbr p)).length :=
        length_filter_or_le _ _ _
    _ ≤ (Fintype.card (Option M.Label) + Fintype.card M.State + Fintype.card M.K * (dep (NM M) * 2)) +
          (2 * dep (NM M) + 1) * 2 := Nat.add_le_add (win_length_le H) (nbr_length_le p)
    _ = insBound M := by unfold insBound; ring

theorem card_idx (H : ℕ) : (idxList M H).length =
    Fintype.card (Option M.Label) + Fintype.card M.State + Fintype.card M.K * (H * 2) := by
  simp [idxList, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring

theorem layer_length_le {H : ℕ} (hdep : dep (NM M) ≤ H) (cw : Idx M H → ℕ) (b : ℕ) :
    (layer hdep cw b).1.length ≤ (idxList M H).length * dnfCost (insBound M) := by
  have := par_length_le (insBound M) (layerFs hdep cw) b (by
    intro f hf
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hf
    simpa using ins_length_le p)
  simpa [layer, layerFs] using this

theorem layers_length_le {H : ℕ} (hdep : dep (NM M) ≤ H) : ∀ (t : ℕ) (cw : Idx M H → ℕ) (b : ℕ),
    (layers hdep t cw b).1.length ≤ t * ((idxList M H).length * dnfCost (insBound M))
  | 0, _, _ => by simp [layers]
  | t + 1, cw, b => by
    simp only [layers, List.length_append]
    have := layer_length_le hdep cw b
    have := layers_length_le hdep t (newCw hdep cw b) (b + (layer hdep cw b).1.length)
    nlinarith

theorem initPar_length_le (n H : ℕ) : (initPar (M := M) n H).1.length ≤ (idxList M H).length * dnfCost 1 := by
  have := par_length_le 1 ((idxList M H).map (initF n)) n (by
    intro f hf
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hf
    rcases p with l | s | ⟨k, i, b⟩ <;> simp only [initF]
    · simp
    · simp
    · split_ifs <;> simp)
  simpa [initPar] using this

/-- **Size of the compiled circuit**: `O((T + 1) · H)` gates with `H = max(n + (T+1) dep, m)`. -/
theorem circ_size_le (n m T : ℕ) :
    (circ M n m T).size ≤ n + (T + 1) * ((Fintype.card (Option M.Label) + Fintype.card M.State +
      Fintype.card M.K * (height M n m T * 2)) * dnfCost (insBound M)) := by
  simp only [circ, Circuit.size, List.length_append]
  have h1 := initPar_length_le (M := M) n (height M n m T)
  have h2 := layers_length_le (dep_le_height M n m T) T (initCw n (height M n m T))
    (n + (initPar (M := M) n (height M n m T)).1.length)
  have h3 : dnfCost 1 ≤ dnfCost (insBound M) := dnfCost_mono (by unfold insBound; omega)
  rw [card_idx] at h1 h2
  set X := Fintype.card (Option M.Label) + Fintype.card M.State + Fintype.card M.K * (height M n m T * 2)
  have h4 := Nat.mul_le_mul_left X h3
  have h5 : (T + 1) * (X * dnfCost (insBound M)) = T * (X * dnfCost (insBound M)) + X * dnfCost (insBound M) := by ring
  omega


/-! ### Polynomial bounds -/

section Bounds

theorem le_pow_self' (K X : ℕ) (hX : 2 ≤ X) : K ≤ X ^ K := (Nat.lt_pow_self (by omega)).le

theorem add_le_pow {a b X p : ℕ} (hX : 2 ≤ X) (ha : a ≤ X ^ p) (hb : b ≤ X ^ p) : a + b ≤ X ^ (p + 1) := by
  rw [pow_succ]; nlinarith

theorem mul_le_pow {a b X p q : ℕ} (ha : a ≤ X ^ p) (hb : b ≤ X ^ q) : a * b ≤ X ^ (p + q) := by
  rw [pow_add]; exact Nat.mul_le_mul ha hb

theorem pow_mono' {X p q : ℕ} (hX : 1 ≤ X) (h : p ≤ q) : X ^ p ≤ X ^ q := Nat.pow_le_pow_right hX h

theorem poly_bound (p : Polynomial ℕ) : ∃ c, ∀ n, p.eval n ≤ (n + 2) ^ c := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨c1, h1⟩ := hp
    obtain ⟨c2, h2⟩ := hq
    refine ⟨max c1 c2 + 1, fun n => ?_⟩
    rw [Polynomial.eval_add]
    exact add_le_pow (by omega) ((h1 n).trans (pow_mono' (by omega) (le_max_left _ _)))
      ((h2 n).trans (pow_mono' (by omega) (le_max_right _ _)))
  | monomial k a =>
    refine ⟨a + k, fun n => ?_⟩
    rw [Polynomial.eval_monomial]
    exact mul_le_pow (le_pow_self' a (n + 2) (by omega)) (Nat.pow_le_pow_left (by omega) k)

end Bounds

/-- **Compilation of polynomial-time word functions into polynomial-size circuits.** For every
library program computing `f`, there is an exponent `c` such that for all `n, m` some well-formed
circuit with `n` inputs, `m` outputs and size at most `(n + m + 2)^c` agrees with `f` on every
`n`-bit input whose output has length `m`. -/
theorem compile_poly {f : List Bool → List Bool} (P : OAI.MetricKMedian.Binary.PolyProgram id id f) :
    ∃ c : ℕ, ∀ n m : ℕ, ∃ C : Circuit, C.WF ∧ C.nIn = n ∧ C.outs.length = m ∧
      C.size ≤ (n + m + 2) ^ c ∧ ∀ x, x.length = n → (f x).length = m → C.eval x = f x := by
  obtain ⟨c0, hc0⟩ := poly_bound P.time
  set M := P.machine
  set E := Fintype.card (Option M.Label) + Fintype.card M.State + Fintype.card M.K + dep (NM M) +
    dnfCost (insBound M) + 1 with hE
  refine ⟨2 * c0 + 3 * E + 8, fun n m => ⟨circ M n m (P.time.eval n), ?_⟩⟩
  obtain ⟨hwf, hn, hm, hcorr⟩ := circ_spec (M := M) n m (P.time.eval n)
  refine ⟨hwf, hn, hm, ?_, fun x hx hfx => hcorr x (f x) hx hfx ?_⟩
  · -- the size bound
    set X := n + m + 2
    have hX : 2 ≤ X := by omega
    have hX1 : 1 ≤ X := by omega
    set T := P.time.eval n
    have hT : T ≤ X ^ c0 := (hc0 n).trans (Nat.pow_le_pow_left (by omega) _)
    have hT1 : T + 1 ≤ X ^ (c0 + 1) := add_le_pow hX hT (Nat.one_le_pow _ _ (by omega))
    have hEX : E ≤ X ^ E := le_pow_self' E X hX
    have hd : dep (NM M) ≤ X ^ E := le_trans (by omega) hEX
    have hD : dnfCost (insBound M) ≤ X ^ E := le_trans (by omega) hEX
    have hcLS : Fintype.card (Option M.Label) + Fintype.card M.State ≤ X ^ E := le_trans (by omega) hEX
    have hcK : Fintype.card M.K ≤ X ^ E := le_trans (by omega) hEX
    -- height
    have hH : height M n m T ≤ X ^ (c0 + E + 3) := by
      have h1 : (T + 1) * dep (NM M) ≤ X ^ (c0 + 1 + E) := mul_le_pow hT1 hd
      have h2 : n + (T + 1) * dep (NM M) ≤ X ^ (c0 + 1 + E + 1) :=
        add_le_pow hX ((show n ≤ X by omega).trans (by simpa using pow_mono' hX1 (show 1 ≤ c0 + 1 + E by omega))) h1
      have h3 : m ≤ X ^ (c0 + 1 + E + 1) :=
        (show m ≤ X by omega).trans (by simpa using pow_mono' hX1 (show 1 ≤ c0 + 1 + E + 1 by omega))
      unfold height
      exact (max_le h2 h3).trans (pow_mono' hX1 (by omega))
    have hInner : Fintype.card (Option M.Label) + Fintype.card M.State +
        Fintype.card M.K * (height M n m T * 2) ≤ X ^ (c0 + 2 * E + 6) := by
      have h1 : height M n m T * 2 ≤ X ^ (c0 + E + 3 + 1) :=
        mul_le_pow hH ((show 2 ≤ X from hX).trans (by simpa using pow_mono' hX1 (le_refl 1)))
      have h2 : Fintype.card M.K * (height M n m T * 2) ≤ X ^ (E + (c0 + E + 3 + 1)) := mul_le_pow hcK h1
      have h3 := add_le_pow hX (hcLS.trans (pow_mono' hX1 (show E ≤ E + (c0 + E + 3 + 1) by omega))) h2
      exact h3.trans (pow_mono' hX1 (by omega))
    have hAll : (T + 1) * ((Fintype.card (Option M.Label) + Fintype.card M.State +
        Fintype.card M.K * (height M n m T * 2)) * dnfCost (insBound M)) ≤ X ^ (c0 + 1 + (c0 + 2 * E + 6 + E)) :=
      mul_le_pow hT1 (mul_le_pow hInner hD)
    have hn' : n ≤ X ^ (c0 + 1 + (c0 + 2 * E + 6 + E)) :=
      (show n ≤ X by omega).trans (by simpa using pow_mono' hX1 (show 1 ≤ c0 + 1 + (c0 + 2 * E + 6 + E) by omega))
    refine (circ_size_le (M := M) n m T).trans ((add_le_pow hX hn' hAll).trans (pow_mono' hX1 (by omega)))
  · -- the machine halts in time with output `f x`
    have h := P.outputs x
    simp only [id_eq, hx] at h
    exact h

end PPADSIS.SubexpSIS.Compile

end


/-! ## Part: Solutions.GC_main -/
section

/-! # Compiling arbitrary `FinTM2` machines with padded inputs and outputs -/

namespace PPADSIS.SubexpSIS.GC
open Turing CircuitLowerBound.Tab Classical PPADSIS.SubexpSIS.Compile

variable {N : TM2ComputableAux Bool Bool}

/-! ### Runs -/

theorem stay_len (c : N.tm.Cfg) (k : N.tm.K) :
    ((stay N c).stk k).length ≤ max (c.stk k).length (dep N) + dep N := by
  rw [stay_eq]
  simp only [List.length_append, List.length_drop]
  have := nxt_len N (caseOf N c) k
  omega

theorem iter_len (c : N.tm.Cfg) (k : N.tm.K) : ∀ s : ℕ,
    (((stay N)^[s] c).stk k).length ≤ max (c.stk k).length (dep N) + s * dep N
  | 0 => by simp
  | s + 1 => by
    rw [Function.iterate_succ_apply']
    have h1 := stay_len ((stay N)^[s] c) k
    have h2 := iter_len c k s
    have : max (((stay N)^[s] c).stk k).length (dep N) ≤ max (c.stk k).length (dep N) + s * dep N := by
      apply max_le h2; omega
    nlinarith

theorem stay_halted (c : N.tm.Cfg) (h : c.l = none) : stay N c = c := by
  rcases c with ⟨l, v, S⟩
  simp only at h; subst h
  rfl

theorem iter_halted (c : N.tm.Cfg) (h : c.l = none) : ∀ j, (stay N)^[j] c = c
  | 0 => rfl
  | j + 1 => by rw [Function.iterate_succ_apply, stay_halted c h, iter_halted c h j]

theorem iter_of_evalsTo {c₀ c : N.tm.Cfg} {T : ℕ}
    (h : StateTransition.EvalsToInTime N.tm.step c₀ (some c) T) (hc : c.l = none) :
    (stay N)^[T] c₀ = c := by
  have h1 := stay_of_evals N h.steps h.evals_in_steps
  have : T = (T - h.steps) + h.steps := by have := h.steps_le_m; omega
  rw [this, Function.iterate_add_apply, h1, iter_halted c hc]

/-! ### Padded words -/

/-- A word of length at most `n` as `n` (present, bit) pairs. -/
def pad (n : ℕ) (w : List Bool) : List Bool := (List.range n).flatMap (fun i => [decide (i < w.length), w.getD i false])

theorem pad_length (n : ℕ) (w : List Bool) : (pad n w).length = 2 * n := by
  simp [pad, List.length_flatMap, List.sum_replicate]; ring

theorem fm2_get (f : ℕ → Bool × Bool) : ∀ (n i : ℕ), i < n →
    ((List.range n).flatMap (fun i => [(f i).1, (f i).2]))[2 * i]? = some (f i).1 ∧
    ((List.range n).flatMap (fun i => [(f i).1, (f i).2]))[2 * i + 1]? = some (f i).2
  | 0, i, h => absurd h (by omega)
  | n + 1, i, h => by
    have hlen : ((List.range n).flatMap (fun i => [(f i).1, (f i).2])).length = 2 * n := by
      simp [List.length_flatMap, List.sum_replicate]; ring
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_or_ge i n with hi | hi
    · rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      exact fm2_get f n i hi
    · have : i = n := by omega
      subst this
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlen]
      simp

theorem pad_get (n : ℕ) (w : List Bool) (i : ℕ) (hi : i < n) :
    (pad n w).getD (2 * i) false = decide (i < w.length) ∧ (pad n w).getD (2 * i + 1) false = w.getD i false := by
  have := fm2_get (fun i => (decide (i < w.length), w.getD i false)) n i hi
  unfold pad
  simp only [List.getD_eq_getElem?_getD] at this ⊢
  rw [this.1, this.2]; simp

/-! ### The start block -/

/-- A word whose `i`-th letter is `val` if `pres`, and which has no `i`-th letter otherwise. -/
def wd (i : ℕ) (pres val : Bool) : List Bool := List.replicate i false ++ (if pres then [val] else [])

theorem wd_get (i : ℕ) (pres val : Bool) : (wd i pres val)[i]? = if pres then some val else none := by
  unfold wd; cases pres <;> simp [List.getElem?_append_right]

theorem init_cell_congr (s s' : List (N.tm.Γ N.tm.k₀)) (k : N.tm.K) (i : ℕ) (h : s[i]? = s'[i]?) :
    ((initList N.tm s).stk k)[i]? = ((initList N.tm s').stk k)[i]? := by
  by_cases hk : k = N.tm.k₀
  · subst hk; simpa [initList] using h
  · simp [initList, hk]

theorem encBit_init_congr {H : ℕ} (s s' : List (N.tm.Γ N.tm.k₀)) (q : Idx N H)
    (h : ∀ k (i : Fin H) g, q = .inr (.inr ⟨k, i, g⟩) → s[i.val]? = s'[i.val]?) :
    encBit (initList N.tm s) q = encBit (initList N.tm s') q := by
  rcases q with l | v | ⟨k, i, g⟩
  · rfl
  · rfl
  · simp only [encBit]; rw [init_cell_congr s s' k i.val (h k i g rfl)]

noncomputable def initF (n : ℕ) {H : ℕ} (q : Idx N H) : List ℕ × (List Bool → Bool) :=
  match q with
  | .inr (.inr ⟨_, i, _⟩) =>
    if i.val < n then ([2 * i.val, 2 * i.val + 1], fun bits =>
      encBit (initList N.tm ((wd i.val (bits.getD 0 false) (bits.getD 1 false)).map N.inputAlphabet.invFun)) q)
    else ([], fun _ => encBit (initList N.tm []) q)
  | _ => ([], fun _ => encBit (initList N.tm []) q)

theorem initF_spec (n H : ℕ) (w : List Bool) (hw : w.length ≤ n) (q : Idx N H) :
    (initF n q).2 ((initF n q).1.map (fun i => (pad n w).getD i false)) =
      encBit (initList N.tm (w.map N.inputAlphabet.invFun)) q := by
  rcases q with l | v | ⟨k, i, g⟩
  · rfl
  · rfl
  · simp only [initF]
    split_ifs with hi
    · obtain ⟨h1, h2⟩ := pad_get n w i.val hi
      simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, h1, h2]
      apply encBit_init_congr
      intro k' i' g' he
      simp only [Sum.inr.injEq, Sigma.mk.inj_iff] at he
      obtain ⟨rfl, he⟩ := he
      have hi' : i' = i := (Prod.mk.inj (eq_of_heq he)).1.symm
      subst hi'
      rw [List.getElem?_map, List.getElem?_map, wd_get]
      by_cases hl : i'.val < w.length
      · simp [hl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
      · simp [hl, List.getElem?_eq_none (by omega : w.length ≤ i'.val)]
    · dsimp only
      apply encBit_init_congr
      intro k' i' g' he
      simp only [Sum.inr.injEq, Sigma.mk.inj_iff] at he
      obtain ⟨rfl, he⟩ := he
      have hi' : i' = i := (Prod.mk.inj (eq_of_heq he)).1.symm
      subst hi'
      simp [List.getElem?_eq_none (by omega : w.length ≤ i'.val)]

theorem initF_ins (n H : ℕ) (q : Idx N H) : ∀ j ∈ (initF n q).1, j < 2 * n := by
  rcases q with l | v | ⟨k, i, g⟩ <;> simp only [initF]
  · simp
  · simp
  · split_ifs with h
    · simp; omega
    · simp


noncomputable def initPar (n H : ℕ) : List Gate × List ℕ := par ((idxList N H).map (initF n)) (2 * n)

noncomputable def initCw (n H : ℕ) : Idx N H → ℕ :=
  fun q => (initPar (N := N) n H).2.getD (posIn (idxList N H) q) 0

theorem initPar_spec (n H : ℕ) (w : List Bool) (hw : w.length ≤ n) :
    (∀ q, (run (initPar (N := N) n H).1 (pad n w)).getD (initCw n H q) false =
      encBit (initList N.tm (w.map N.inputAlphabet.invFun)) q) ∧
    (∀ q, initCw (N := N) n H q < 2 * n + (initPar (N := N) n H).1.length) ∧
    GWF (initPar (N := N) n H).1 (2 * n) ∧ Function.Injective (initCw (N := N) n H) := by
  obtain ⟨hl, hwf, hrange, hpw, hv⟩ := par_spec ((idxList N H).map (initF n)) (pad n w) (2 * n)
    (pad_length n w) (by
    intro f hf i hi
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hf
    exact initF_ins n H p i hi)
  have hj : ∀ q, posIn (idxList N H) q < (initPar (N := N) n H).2.length := fun q => by
    simp only [initPar, hl, List.length_map]; exact posIn_lt (mem_idxList q)
  have hmem : ∀ q, initCw (N := N) n H q ∈ (initPar (N := N) n H).2 := fun q => by
    simp only [initCw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hj q), Option.getD_some]
    exact List.getElem_mem _
  refine ⟨?_, fun q => (hrange _ (hmem q)).2, hwf, ?_⟩
  · intro q
    have hjq : posIn (idxList N H) q < ((idxList N H).map (initF n)).length := by
      simpa using posIn_lt (mem_idxList q)
    have := hv _ hjq
    rw [show initCw (N := N) n H q = (par ((idxList N H).map (initF n)) (2 * n)).2.getD (posIn (idxList N H) q) 0 from rfl,
      show (initPar (N := N) n H).1 = (par ((idxList N H).map (initF n)) (2 * n)).1 from rfl, this]
    simp only [List.getElem_map, getElem_posIn (mem_idxList q)]
    exact initF_spec n H w hw q
  · intro q1 q2 h
    simp only [initCw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hj _), Option.getD_some] at h
    have hnd := (List.Pairwise.nodup (r := (· < ·)) hpw)
    have hidx := (hnd.getElem_inj_iff).1 h
    rw [← getElem_posIn (mem_idxList q1), ← getElem_posIn (mem_idxList q2)]
    simp only [hidx]

/-! ### The output block -/

noncomputable def optList (k : N.tm.K) : List (Option (Sym N k)) := (Finset.univ : Finset (Option (Sym N k))).toList

theorem mem_optList (k : N.tm.K) (g : Option (Sym N k)) : g ∈ optList k := by simp [optList]

/-- Decode a one-hot cell code. -/
noncomputable def decOH (k : N.tm.K) (r : Option (Sym N k) → Bool) : Option (N.tm.Γ k) :=
  if h : ∃ a : Sym N k, r (some a) = true then some (Classical.choose h).val else none

theorem decOH_eq (k : N.tm.K) (x : Option (N.tm.Γ k)) (hx : ∀ a, x = some a → (⟨k, a⟩ : Σ k, N.tm.Γ k) ∈ Allowed N)
    (r : Option (Sym N k) → Bool) (hr : ∀ g, r g = decide (x = g.map Subtype.val)) : decOH k r = x := by
  unfold decOH
  cases x with
  | none =>
    rw [dif_neg]
    rintro ⟨a, ha⟩
    rw [hr] at ha
    have : (none : Option (N.tm.Γ k)) = some a.val := of_decide_eq_true ha
    exact absurd this (by simp)
  | some a =>
    have hex : ∃ b : Sym N k, r (some b) = true := ⟨⟨a, hx a rfl⟩, by rw [hr]; exact decide_eq_true rfl⟩
    rw [dif_pos hex]
    have hs := Classical.choose_spec hex
    rw [hr] at hs
    have hs' : some a = some (Classical.choose hex).val := of_decide_eq_true hs
    rw [Option.some.inj hs']

noncomputable def outCells {H : ℕ} (i : Fin H) : List (Idx N H) :=
  (optList N.tm.k₁).map (fun g => .inr (.inr ⟨N.tm.k₁, i, g⟩))

noncomputable def outFn (b : Bool) (bits : List Bool) : Bool :=
  let x := decOH N.tm.k₁ (fun g => look (optList N.tm.k₁) bits g)
  if b then (x.map N.outputAlphabet).getD false else x.isSome

noncomputable def outF {H : ℕ} (cw : Idx N H → ℕ) (i : Fin H) (b : Bool) : List ℕ × (List Bool → Bool) :=
  ((outCells i).map cw, outFn (N := N) b)

noncomputable def outFs {H : ℕ} (m : ℕ) (hm : m ≤ H) (cw : Idx N H → ℕ) : List (List ℕ × (List Bool → Bool)) :=
  (List.range m).flatMap (fun i => if h : i < m then [outF cw ⟨i, by omega⟩ false, outF cw ⟨i, by omega⟩ true] else [])

theorem halt_cell (s : List (N.tm.Γ N.tm.k₁)) (i : ℕ) :
    ((haltList N.tm s).stk N.tm.k₁)[i]? = s[i]? := by simp [haltList]

theorem outF_val {H : ℕ} (cw : Idx N H → ℕ) (x : List Bool) (s : List Bool) (i : Fin H) (b : Bool)
    (hv : ∀ q, x.getD (cw q) false = encBit (haltList N.tm (s.map N.outputAlphabet.invFun)) q)
    (hg : Good N (haltList N.tm (s.map N.outputAlphabet.invFun))) :
    (outF cw i b).2 ((outF cw i b).1.map (fun j => x.getD j false)) =
      if b then s.getD i.val false else decide (i.val < s.length) := by
  simp only [outF, outFn, outCells, List.map_map]
  have hdec : decOH N.tm.k₁ (fun g => look (optList N.tm.k₁)
      ((optList N.tm.k₁).map ((fun j => x.getD j false) ∘ cw ∘ fun g => .inr (.inr ⟨N.tm.k₁, i, g⟩))) g) =
      (s.map N.outputAlphabet.invFun)[i.val]? := by
    apply decOH_eq
    · intro a ha
      exact hg N.tm.k₁ a (List.mem_of_getElem? (by rw [halt_cell]; exact ha))
    · intro g
      rw [look_map _ _ (mem_optList _ g)]
      simp only [Function.comp, hv, encBit, halt_cell]
  rw [hdec, List.getElem?_map]
  by_cases hi : i.val < s.length
  · rw [List.getElem?_eq_getElem hi]; cases b <;> simp [hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  · rw [List.getElem?_eq_none (by omega)]; cases b <;> simp [hi, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : s.length ≤ i.val)]


/-! ### The compiled circuit -/

theorem outFs_length {H : ℕ} (m : ℕ) (hm : m ≤ H) (cw : Idx N H → ℕ) : (outFs m hm cw).length = 2 * m := by
  unfold outFs
  rw [List.length_flatMap]
  rw [List.map_congr_left (g := fun _ => 2) (fun i hi => by
    have : i < m := List.mem_range.1 hi
    simp [this])]
  simp [List.sum_replicate]; ring

theorem outFs_get {H : ℕ} (m : ℕ) (hm : m ≤ H) (cw : Idx N H → ℕ) (i : ℕ) (hi : i < m) (b : Bool) :
    ∃ h : 2 * i + (if b then 1 else 0) < (outFs m hm cw).length,
      (outFs m hm cw)[2 * i + (if b then 1 else 0)] = outF cw ⟨i, by omega⟩ b := by
  have hlen := outFs_length m hm cw
  refine ⟨by rw [hlen]; split_ifs <;> omega, ?_⟩
  have := fm2_get (fun j => (j, j)) m i hi  -- only for the shape; we argue directly below
  clear this
  unfold outFs
  have key : ∀ (m' : ℕ) (hm' : m' ≤ m), i < m' →
      ∀ h, ((List.range m').flatMap (fun i => if h : i < m then
        [outF cw ⟨i, by omega⟩ false, outF cw ⟨i, by omega⟩ true] else []))[2 * i + (if b then 1 else 0)]'h =
        outF cw ⟨i, by omega⟩ b := by
    intro m'
    induction m' with
    | zero => intro _ h; omega
    | succ m' ih =>
      intro hm' hi' h
      have hl : ((List.range m').flatMap (fun i => if h : i < m then
          [outF cw ⟨i, by omega⟩ false, outF cw ⟨i, by omega⟩ true] else [])).length = 2 * m' := by
        rw [List.length_flatMap]
        rw [List.map_congr_left (g := fun _ => 2) (fun j hj => by
          have : j < m := by have := List.mem_range.1 hj; omega
          simp [this])]
        simp [List.sum_replicate]; ring
      simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h ⊢
      rcases Nat.lt_or_ge i m' with hlt | hge
      · rw [List.getElem_append_left (by rw [hl]; split_ifs <;> omega)]
        exact ih (by omega) hlt _
      · have : i = m' := by omega
        subst this
        rw [List.getElem_append_right (by rw [hl]; split_ifs <;> omega)]
        simp only [hl, show i < m from hi, ↓reduceDIte]
        cases b <;> simp
  exact key m le_rfl hi _

variable (N)

noncomputable def height (n m T : ℕ) : ℕ := max (n + (T + 1) * dep N) m

theorem dep_le_height (n m T : ℕ) : dep N ≤ height N n m T := by
  unfold height; have : dep N ≤ (T + 1) * dep N := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem m_le_height (n m T : ℕ) : m ≤ height N n m T := le_max_right _ _

/-- **The compiled circuit**: start block on the padded input, `T` step layers, output block. -/
noncomputable def circ (n m T : ℕ) : Circuit :=
  let H := height N n m T
  let I := initPar (N := N) n H
  let Ls := layers (dep_le_height N n m T) T (initCw n H) (2 * n + I.1.length)
  let O := par (outFs m (m_le_height N n m T) Ls.2) (2 * n + I.1.length + Ls.1.length)
  ⟨2 * n, I.1 ++ Ls.1 ++ O.1, O.2⟩

variable {N}

theorem circ_spec (n m T : ℕ) :
    (circ N n m T).WF ∧ (circ N n m T).nIn = 2 * n ∧ (circ N n m T).outs.length = 2 * m ∧
    ∀ (w s : List Bool), w.length ≤ n → s.length ≤ m →
      TM2OutputsInTime N.tm (w.map N.inputAlphabet.invFun) (some (s.map N.outputAlphabet.invFun)) T →
      (circ N n m T).eval (pad n w) = pad m s := by
  set H := height N n m T with hH
  have hdep := dep_le_height N n m T
  have hmH := m_le_height N n m T
  set I := initPar (N := N) n H with hI
  set Ls := layers hdep T (initCw n H) (2 * n + I.1.length) with hLs
  set b2 := 2 * n + I.1.length + Ls.1.length with hb2
  set O := par (outFs m hmH Ls.2) b2 with hO
  -- input-independent facts
  have hfacts : ∀ w : List Bool, w.length ≤ n →
      (∀ q, (run Ls.1 (run I.1 (pad n w))).getD (Ls.2 q) false =
        encBit ((stay N)^[T] (initList N.tm (w.map N.inputAlphabet.invFun))) q) ∧
      (∀ q, Ls.2 q < b2) ∧ GWF Ls.1 (2 * n + I.1.length) := by
    intro w hw
    obtain ⟨hv0, hr0, hw0, -⟩ := initPar_spec (N := N) n H w hw
    have hx1 : (run I.1 (pad n w)).length = 2 * n + I.1.length := by rw [run_length, pad_length]
    have := layers_spec hdep T (initCw n H) _ (run I.1 (pad n w)) (initList N.tm (w.map N.inputAlphabet.invFun))
      hx1 hr0 hv0 (init_good N _)
      (fun s' hs' k => by
        refine (iter_len _ k s').trans ?_
        have h0 : ((initList N.tm (w.map N.inputAlphabet.invFun)).stk k).length ≤ n := by
          by_cases hk : k = N.tm.k₀
          · subst hk; simp [initList]; exact hw
          · simp [initList, hk]
        have h1 : max ((initList N.tm (w.map N.inputAlphabet.invFun)).stk k).length (dep N) ≤ n + dep N :=
          max_le (by omega) (by omega)
        have h2 : s' * dep N ≤ T * dep N := Nat.mul_le_mul_right _ hs'
        have h3 : n + (T + 1) * dep N ≤ height N n m T := le_max_left _ _
        have h4 : (T + 1) * dep N = T * dep N + dep N := by ring
        omega)
    exact ⟨this.1, this.2.1, this.2.2⟩
  obtain ⟨-, hr, hw⟩ := hfacts [] (by simp)
  obtain ⟨-, -, hwI, -⟩ := initPar_spec (N := N) n H [] (by simp)
  have hOspec := fun x (hx : x.length = b2) => par_spec (outFs m hmH Ls.2) x b2 hx (by
    intro f hf i hi
    unfold outFs at hf
    simp only [List.mem_flatMap, List.mem_range] at hf
    obtain ⟨j, hj, hf⟩ := hf
    simp only [hj, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    all_goals
      simp only [outF, outCells, List.map_map, List.mem_map] at hi
      obtain ⟨g, -, rfl⟩ := hi
      exact hr _)
  obtain ⟨hOl, hOw, hOr, hOp, -⟩ := hOspec (List.replicate b2 false) (by simp)
  rw [← hO] at hOl hOw hOr hOp
  have hc : circ N n m T = ⟨2 * n, I.1 ++ Ls.1 ++ O.1, O.2⟩ := rfl
  rw [hc]
  refine ⟨⟨?_, ?_, ?_⟩, rfl, by show O.2.length = 2 * m; exact hOl.trans (outFs_length m hmH Ls.2), ?_⟩
  · intro k hk
    have hbase : 2 * n + (I.1 ++ Ls.1).length = b2 := by simp only [List.length_append, hb2]; omega
    exact gwf_append (gwf_append hwI hw) (by rw [hbase]; exact hOw) k hk
  · intro o ho
    have := (hOr o ho).2
    show o < 2 * n + (I.1 ++ Ls.1 ++ O.1).length
    simp only [List.length_append]; omega
  · exact List.Pairwise.nodup hOp
  · intro w s hw hs hrun
    have hT := iter_of_evalsTo (N := N) hrun rfl
    obtain ⟨hv, -, -⟩ := hfacts w hw
    have hgood : Good N (haltList N.tm (s.map N.outputAlphabet.invFun)) := by
      rw [← hT]; exact iter_good N _ (init_good N _) T
    set x2 := run Ls.1 (run I.1 (pad n w)) with hx2
    have hx2l : x2.length = b2 := by rw [hx2, run_length, run_length, pad_length]
    obtain ⟨hl2, -, -, -, hv2⟩ := hOspec x2 hx2l
    rw [← hO] at hl2 hv2
    rw [eval_eq_run]
    show (O.2).map (fun o => (run (I.1 ++ Ls.1 ++ O.1) (pad n w)).getD o false) = pad m s
    rw [run_append, run_append, ← hx2]
    apply List.ext_getElem (by simp [hl2, outFs_length, pad_length])
    intro j hj1 hj2
    simp only [List.length_map] at hj1
    rw [hl2, outFs_length] at hj1
    simp only [List.getElem_map]
    have hval : ∀ q, x2.getD (Ls.2 q) false = encBit (haltList N.tm (s.map N.outputAlphabet.invFun)) q := by
      intro q; rw [hv, hT]
    obtain ⟨i, b, hib, rfl⟩ : ∃ i b, i < m ∧ j = 2 * i + (if b then 1 else 0) :=
      ⟨j / 2, decide (j % 2 = 1), by omega, by split_ifs with h <;> simp at h <;> omega⟩
    obtain ⟨hlt, hget⟩ := outFs_get m hmH Ls.2 i hib b
    have := hv2 _ hlt
    rw [List.getD_eq_getElem O.2 0 (by rw [hl2]; exact hlt)] at this
    rw [this, hget, outF_val Ls.2 x2 s ⟨i, by omega⟩ b hval hgood]
    obtain ⟨p1, p2⟩ := pad_get m s i hib
    have hp : ∀ j (hj : j < (pad m s).length), (pad m s)[j] = (pad m s).getD j false := fun j hj => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    rw [hp]
    cases b
    · simp only [Bool.false_eq_true, if_false, Nat.add_zero]; exact p1.symm
    · simp only [if_true]; exact p2.symm

end PPADSIS.SubexpSIS.GC

end


/-! ## Part: Solutions.PolyHelpers -/
section

namespace PPADSIS.SubexpSIS.Compile
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open Classical

/-! ### `Poly` helpers -/

section PolyUtil
variable {α β γ : Type} [Coding α] [Coding β] [Coding γ]

theorem take_poly : Poly (fun x : List Bool × ℕ => x.1.take x.2) := ⟨PolyProgram.listTake encodeBool false⟩
theorem bits_poly : Poly (Nat.bits : ℕ → List Bool) := ⟨PolyProgram.natAsList⟩

theorem app_c [Inhabited β] {f g : α → List β} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x ++ g x) := Poly.comp Poly.list_append (Poly.pair hf hg)
theorem add_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x + g x) :=
  Poly.comp Poly.nat_add (Poly.pair hf hg)
theorem sub_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x - g x) :=
  Poly.comp Poly.nat_sub (Poly.pair hf hg)
theorem mul_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x * g x) :=
  Poly.comp Poly.nat_mul (Poly.pair hf hg)
theorem div_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x / g x) :=
  Poly.comp (f := fun x : ℕ × ℕ => x.1 / x.2) ⟨PolyProgram.natDiv⟩ (Poly.pair hf hg)
theorem mod_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => f x % g x) :=
  Poly.comp (f := fun x : ℕ × ℕ => x.1 % x.2) ⟨PolyProgram.natMod⟩ (Poly.pair hf hg)
theorem len_c [Inhabited β] {f : α → List β} (hf : Poly f) : Poly (fun x => (f x).length) :=
  Poly.comp Poly.list_length hf
theorem range_c [Inhabited β] {f : α → List β} (hf : Poly f) :
    Poly (fun x => List.range (f x).length) :=
  Poly.comp (f := fun xs : List β => List.range xs.length) (g := f) Poly.list_indices hf
theorem const_c (b : β) : Poly (fun _ : α => b) := Automatic.Poly.const b
theorem getD_c [Inhabited β] (l : List β) (d : β) {f : α → ℕ} (hf : Poly f) : Poly (fun x => l.getD (f x) d) := by
  have : (fun x => l.getD (f x) d) = fun x => l[f x]?.getD d := by funext x; rw [List.getD_eq_getElem?_getD]
  rw [this]; exact Poly.list_getD_comp d (const_c l) hf

theorem encNat_poly : Poly encNat := by
  unfold encNat
  refine app_c ?_ (const_c _)
  exact Poly.list_flatMap (f := fun (_ : ℕ) (b : Bool) => [true, b]) (as := Nat.bits)
    (Poly.comp (f := fun x : Bool × List Bool => x.1 :: x.2) (g := fun p : ℕ × Bool => (true, [p.2]))
      Poly.list_cons (Poly.pair (const_c true)
      (Poly.comp (f := fun x : Bool × List Bool => x.1 :: x.2) (g := fun p : ℕ × Bool => (p.2, []))
        Poly.list_cons (Poly.pair Poly.snd (const_c []))))) bits_poly
theorem encNat_c {f : α → ℕ} (hf : Poly f) : Poly (fun x => encNat (f x)) := Poly.comp encNat_poly hf

theorem pow_c (k : ℕ) {f : α → ℕ} (hf : Poly f) : Poly (fun x => f x ^ k) := by
  induction k with
  | zero => simpa using const_c 1
  | succ k ih => simpa [pow_succ] using mul_c ih hf

/-- A fixed polynomial is polynomial-time. -/
theorem peval_c (p : Polynomial ℕ) {f : α → ℕ} (hf : Poly f) : Poly (fun x => p.eval (f x)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa [Polynomial.eval_add] using add_c hp hq
  | monomial k a => simpa [Polynomial.eval_monomial] using mul_c (const_c a) (pow_c k hf)

/-- Unary lists: `replicate` of a polynomial in the length of a list. -/
theorem rep_len_c [Inhabited β] {f : α → List β} (hf : Poly f) :
    Poly (fun x => List.replicate (f x).length ()) := by
  have : (fun x => List.replicate (f x).length ()) = fun x => (f x).map (fun _ => ()) := by
    funext x; simp [List.map_const']
  rw [this]
  exact Poly.list_map (f := fun (_ : α) (_ : β) => ()) (as := f) (const_c ()) hf

theorem unit_list_eq (l : List Unit) : l = List.replicate l.length () :=
  List.eq_replicate_iff.2 ⟨rfl, fun _ _ => rfl⟩

theorem rep_mul (a b : ℕ) :
    List.replicate (a * b) () = (List.replicate a ()).flatMap (fun _ => List.replicate b ()) := by
  rw [unit_list_eq ((List.replicate a ()).flatMap (fun _ => List.replicate b ()))]
  simp [List.length_flatMap, List.map_const', List.sum_replicate]

theorem rep_peval_c [Inhabited β] (p : Polynomial ℕ) {f : α → List β} (hf : Poly f) :
    Poly (fun x => List.replicate (p.eval (f x).length) ()) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have e : (fun x => List.replicate ((p + q).eval (f x).length) ()) =
        fun x => List.replicate (p.eval (f x).length) () ++ List.replicate (q.eval (f x).length) () := by
      funext x; rw [Polynomial.eval_add, List.replicate_add]
    rw [e]; exact app_c hp hq
  | monomial k a =>
    have hlen : Poly (fun p : α × Unit => List.replicate (f p.1).length ()) :=
      Poly.comp (f := fun x => List.replicate (f x).length ()) (g := Prod.fst) (rep_len_c hf) Poly.fst
    have hpow : Poly (fun x => List.replicate ((f x).length ^ k) ()) := by
      induction k with
      | zero => simpa using const_c [()]
      | succ k ih =>
        have e : (fun x => List.replicate ((f x).length ^ (k + 1)) ()) =
            fun x => (List.replicate ((f x).length ^ k) ()).flatMap (fun _ => List.replicate (f x).length ()) := by
          funext x; rw [pow_succ, rep_mul]
        rw [e]
        exact Poly.list_flatMap (f := fun x (_ : Unit) => List.replicate (f x).length ())
          (as := fun x => List.replicate ((f x).length ^ k) ()) hlen ih
    have e : (fun x => List.replicate ((Polynomial.monomial k a).eval (f x).length) ()) =
        fun x => (List.replicate a ()).flatMap (fun _ => List.replicate ((f x).length ^ k) ()) := by
      funext x; rw [Polynomial.eval_monomial, rep_mul]
    rw [e]
    exact Poly.list_flatMap (f := fun x (_ : Unit) => List.replicate ((f x).length ^ k) ())
      (as := fun _ => List.replicate a ())
      (Poly.comp (f := fun x => List.replicate ((f x).length ^ k) ()) (g := Prod.fst) hpow Poly.fst) (const_c _)

end PolyUtil

attribute [fun_prop] add_c sub_c mul_c div_c mod_c len_c encNat_c const_c app_c

section T
variable {α : Type} [Coding α]

@[fun_prop] theorem and_c {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (hp : Poly (fun x => decide (p x))) (hq : Poly (fun x => decide (q x))) :
    Poly (fun x => decide (p x ∧ q x)) := by
  have : (fun x => decide (p x ∧ q x)) = fun x => (decide (p x) && decide (q x)) := by funext x; simp
  rw [this]; exact Poly.comp Poly.bool_and (Poly.pair hp hq)


end T


section More
variable {α β : Type} [Coding α] [Coding β]

@[fun_prop] theorem cons_c {f : α → β} {g : α → List β} (hf : Poly f) (hg : Poly g) :
    Poly (fun x => f x :: g x) :=
  Poly.comp (f := fun x : β × List β => x.1 :: x.2) (g := fun x => (f x, g x)) Poly.list_cons (Poly.pair hf hg)
@[fun_prop] theorem nil_c : Poly (fun _ : α => ([] : List β)) := const_c []
@[fun_prop] theorem getD_cc [Inhabited β] (l : List β) (d : β) {f : α → ℕ} (hf : Poly f) :
    Poly (fun x => l.getD (f x) d) := getD_c l d hf
@[fun_prop] theorem min_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => min (f x) (g x)) := by
  have : (fun x => min (f x) (g x)) = fun x => if f x ≤ g x then f x else g x := by funext x; split_ifs <;> omega
  rw [this]; exact Poly.ite_prop (Poly.nat_le_comp hf hg) hf hg
@[fun_prop] theorem max_c {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly (fun x => max (f x) (g x)) := by
  have : (fun x => max (f x) (g x)) = fun x => if f x ≤ g x then g x else f x := by funext x; split_ifs <;> omega
  rw [this]; exact Poly.ite_prop (Poly.nat_le_comp hf hg) hg hf
@[fun_prop] theorem eqtrue_c {f : α → Bool} (hf : Poly f) : Poly (fun x => decide (f x = true)) := by
  simpa using hf
@[fun_prop] theorem fst_c {γ : Type} [Coding γ] {f : α → β × γ} (hf : Poly f) : Poly (fun x => (f x).1) :=
  Poly.comp Poly.fst hf
@[fun_prop] theorem snd_c {γ : Type} [Coding γ] {f : α → β × γ} (hf : Poly f) : Poly (fun x => (f x).2) :=
  Poly.comp Poly.snd hf

end More

end PPADSIS.SubexpSIS.Compile

end


/-! ## Part: Solutions.C1_proof -/
section

namespace PPADSIS.SubexpSIS.Pebble

/-! ### Toggle runs -/

/-- The net effect of a run. -/
def eff (l : List ℕ) : Finset ℕ := app l ∅

theorem app_nil (s : Finset ℕ) : app [] s = s := rfl
theorem app_cons (j : ℕ) (l : List ℕ) (s : Finset ℕ) : app (j :: l) s = app l (tog s j) := rfl
theorem app_append (l1 l2 : List ℕ) (s : Finset ℕ) : app (l1 ++ l2) s = app l2 (app l1 s) := by
  simp [app, List.foldl_append]

theorem empty_symmDiff (t : Finset ℕ) : symmDiff (∅ : Finset ℕ) t = t := by
  ext; simp [Finset.mem_symmDiff]
theorem symmDiff_empty (t : Finset ℕ) : symmDiff t (∅ : Finset ℕ) = t := by
  ext; simp [Finset.mem_symmDiff]
theorem tog_tog (s : Finset ℕ) (j : ℕ) : tog (tog s j) j = s := by
  simp [tog, symmDiff_assoc, symmDiff_self, symmDiff_empty]

theorem app_eq (l : List ℕ) (s : Finset ℕ) : app l s = symmDiff s (eff l) := by
  induction l generalizing s with
  | nil => rw [app_nil, eff, app_nil, symmDiff_empty]
  | cons j l ih =>
    have he : eff (j :: l) = symmDiff (tog ∅ j) (eff l) := by rw [eff, app_cons, ih]
    rw [app_cons, ih, he, tog, tog, empty_symmDiff, symmDiff_assoc]

theorem eff_append (l1 l2 : List ℕ) : eff (l1 ++ l2) = symmDiff (eff l1) (eff l2) := by
  rw [eff, app_append, app_eq]; rfl

theorem eff_cons (j : ℕ) (l : List ℕ) : eff (j :: l) = symmDiff {j} (eff l) := by
  rw [eff, app_cons, app_eq]; simp [tog]

theorem eff_single (j : ℕ) : eff [j] = {j} := by
  rw [eff_cons, eff, app_nil, symmDiff_empty]

theorem eff_reverse (l : List ℕ) : eff l.reverse = eff l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.reverse_cons, eff_append, ih, eff_single, eff_cons, symmDiff_comm]

theorem app_reverse_app (l : List ℕ) (s : Finset ℕ) : app l.reverse (app l s) = s := by
  rw [app_eq, app_eq, eff_reverse, symmDiff_assoc, symmDiff_self]
  exact symmDiff_empty s

theorem symmDiff_singleton_of_not_mem {s : Finset ℕ} {x : ℕ} (h : x ∉ s) :
    symmDiff s {x} = insert x s := by
  ext i; by_cases hi : i = x <;> simp [Finset.mem_symmDiff, hi, h]

theorem mem_app {l : List ℕ} {s : Finset ℕ} {i : ℕ} (h : i ∈ app l s) : i ∈ s ∨ i ∈ l := by
  induction l generalizing s with
  | nil => exact Or.inl h
  | cons j l ih =>
    rcases ih h with h' | h'
    · simp only [tog, Finset.mem_symmDiff, Finset.mem_singleton] at h'
      by_cases hij : i = j
      · exact Or.inr (by simp [hij])
      · exact Or.inl (by tauto)
    · exact Or.inr (List.mem_cons_of_mem _ h')

/-! ### Legality and pebble counts along a run -/

/-- Every toggled `j` has `j ≥ 1` and `j - 1` pebbled at that time. -/
def Legal : List ℕ → Finset ℕ → Prop
  | [], _ => True
  | j :: l, s => 1 ≤ j ∧ j - 1 ∈ s ∧ Legal l (tog s j)

/-- Every visited configuration has at most `c` pebbles. -/
def Bnd : List ℕ → Finset ℕ → ℕ → Prop
  | [], s, c => s.card ≤ c
  | j :: l, s, c => s.card ≤ c ∧ Bnd l (tog s j) c

theorem legal_append (l1 l2 : List ℕ) (s : Finset ℕ) :
    Legal (l1 ++ l2) s ↔ Legal l1 s ∧ Legal l2 (app l1 s) := by
  induction l1 generalizing s with
  | nil => simp [Legal, app]
  | cons j l ih => simp only [List.cons_append, Legal, ih, app_cons, and_assoc]

theorem bnd_first {l : List ℕ} {s : Finset ℕ} {c : ℕ} (h : Bnd l s c) : s.card ≤ c := by
  cases l with
  | nil => exact h
  | cons j l => exact h.1

theorem bnd_append (l1 l2 : List ℕ) (s : Finset ℕ) (c : ℕ) :
    Bnd (l1 ++ l2) s c ↔ Bnd l1 s c ∧ Bnd l2 (app l1 s) c := by
  induction l1 generalizing s with
  | nil =>
    simp only [List.nil_append, app_nil]
    exact ⟨fun h => ⟨bnd_first h, h⟩, fun h => h.2⟩
  | cons j l ih => simp only [List.cons_append, Bnd, ih, app_cons, and_assoc]

theorem legal_reverse (l : List ℕ) (s : Finset ℕ) (h : Legal l s) : Legal l.reverse (app l s) := by
  induction l generalizing s with
  | nil => trivial
  | cons j l ih =>
    obtain ⟨h1, h2, h3⟩ := h
    rw [List.reverse_cons, legal_append, app_cons]
    refine ⟨ih _ h3, ?_⟩
    rw [app_reverse_app]
    refine ⟨h1, ?_, trivial⟩
    simp only [tog, Finset.mem_symmDiff, Finset.mem_singleton]; left; exact ⟨h2, by omega⟩

theorem bnd_last (l : List ℕ) (s : Finset ℕ) (c : ℕ) (h : Bnd l s c) : (app l s).card ≤ c := by
  induction l generalizing s with
  | nil => exact h
  | cons j l ih => exact ih _ h.2

theorem bnd_reverse (l : List ℕ) (s : Finset ℕ) (c : ℕ) (h : Bnd l s c) :
    Bnd l.reverse (app l s) c := by
  induction l generalizing s with
  | nil => exact h
  | cons j l ih =>
    rw [List.reverse_cons, bnd_append, app_cons]
    refine ⟨ih _ h.2, ?_⟩
    rw [app_reverse_app]
    exact ⟨bnd_first h.2, by show (tog (tog s j) j).card ≤ c; rw [tog_tog]; exact h.1⟩

theorem bnd_mono {l : List ℕ} {s : Finset ℕ} {c c' : ℕ} (hc : c ≤ c') (h : Bnd l s c) : Bnd l s c' := by
  induction l generalizing s with
  | nil => exact h.trans hc
  | cons j l ih => exact ⟨h.1.trans hc, ih h.2⟩

theorem tog_symmDiff (t : Finset ℕ) (j x : ℕ) :
    tog (symmDiff t {x}) j = symmDiff (tog t j) {x} := by
  simp only [tog, symmDiff_assoc, symmDiff_comm ({x} : Finset ℕ)]

theorem legal_symmDiff {l : List ℕ} {t : Finset ℕ} {x : ℕ} (hx : ∀ j ∈ l, j - 1 ≠ x)
    (h : Legal l t) : Legal l (symmDiff t {x}) := by
  induction l generalizing t with
  | nil => trivial
  | cons j l ih =>
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1, ?_, ?_⟩
    · simp only [Finset.mem_symmDiff, Finset.mem_singleton]; left
      exact ⟨h2, hx j (by simp)⟩
    · rw [tog_symmDiff]; exact ih (fun k hk => hx k (List.mem_cons_of_mem _ hk)) h3

theorem card_symmDiff_singleton_le (t : Finset ℕ) (x : ℕ) : (symmDiff t {x}).card ≤ t.card + 1 := by
  by_cases hx : x ∈ t
  · have : symmDiff t {x} = t.erase x := by
      ext i; by_cases hi : i = x <;> simp [Finset.mem_symmDiff, hi, hx]
    rw [this]; have := Finset.card_erase_le (s := t) (a := x); omega
  · rw [symmDiff_singleton_of_not_mem hx, Finset.card_insert_of_notMem hx]

theorem bnd_symmDiff {l : List ℕ} {t : Finset ℕ} {x c : ℕ} (h : Bnd l t c) :
    Bnd l (symmDiff t {x}) (c + 1) := by
  induction l generalizing t with
  | nil => exact (card_symmDiff_singleton_le t x).trans (by have := h; simp [Bnd] at this; omega)
  | cons j l ih =>
    refine ⟨(card_symmDiff_singleton_le t x).trans (by have := h.1; omega), ?_⟩
    rw [tog_symmDiff]; exact ih h.2

/-! ### Bennett's recursive pebbling -/

theorem eff_up (a d : ℕ) : eff (up a d) = {a + 2 ^ d} := by
  induction d generalizing a with
  | zero => simp [up, eff, app, tog]
  | succ d ih =>
    rw [up, eff_append, eff_append, eff_reverse, ih, ih, pow_succ]
    ext i; by_cases h1 : i = a + 2 ^ d <;> simp [Finset.mem_symmDiff, h1]; omega

theorem mem_up {a d j : ℕ} (h : j ∈ up a d) : a < j ∧ j ≤ a + 2 ^ d := by
  induction d generalizing a with
  | zero => simp [up] at h; omega
  | succ d ih =>
    simp only [up, List.mem_append, List.mem_reverse] at h
    have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    rcases h with (h | h) | h
    · have := ih h; omega
    · have := ih h; have := Nat.one_le_two_pow (n := d); omega
    · have := ih h; omega

/-- The hypothesis on the start configuration: pebble at `a`, nothing beyond `a`. -/
def Hyp (a : ℕ) (s : Finset ℕ) : Prop := a ∈ s ∧ ∀ i ∈ s, i ≤ a

theorem app_up {a d : ℕ} {s : Finset ℕ} (h : Hyp a s) : app (up a d) s = insert (a + 2 ^ d) s := by
  rw [app_eq, eff_up, symmDiff_singleton_of_not_mem]
  intro hm; have := h.2 _ hm; have := Nat.one_le_two_pow (n := d); omega

theorem hyp_up {a d : ℕ} {s : Finset ℕ} (h : Hyp a s) : Hyp (a + 2 ^ d) (app (up a d) s) := by
  rw [app_up h]
  refine ⟨Finset.mem_insert_self _ _, ?_⟩
  intro i hi
  rcases Finset.mem_insert.1 hi with rfl | hi
  · exact le_rfl
  · exact le_trans (h.2 i hi) (Nat.le_add_right _ _)

theorem legal_bnd_up (d : ℕ) : ∀ (a : ℕ) (s : Finset ℕ), Hyp a s →
    Legal (up a d) s ∧ Bnd (up a d) s (s.card + d + 1) := by
  induction d with
  | zero =>
    intro a s h
    refine ⟨⟨by omega, by simpa using h.1, trivial⟩, ?_, ?_⟩
    · omega
    · show (tog s (a + 1)).card ≤ s.card + 0 + 1
      exact (card_symmDiff_singleton_le s _).trans le_rfl
  | succ d ih =>
    intro a s h
    obtain ⟨lA, bA⟩ := ih a s h
    have h1 := hyp_up (d := d) h
    obtain ⟨lB, bB⟩ := ih (a + 2 ^ d) _ h1
    have hAs : app (up a d) s = insert (a + 2 ^ d) s := app_up h
    have hnot : a + 2 ^ d ∉ s := by
      intro hm; have := h.2 _ hm; have := Nat.one_le_two_pow (n := d); omega
    have hcard : (app (up a d) s).card = s.card + 1 := by
      rw [hAs, Finset.card_insert_of_notMem hnot]
    have hB : app (up (a + 2 ^ d) d) (app (up a d) s) =
        symmDiff (app (up a d) s) {a + 2 ^ (d + 1)} := by
      rw [app_eq (up (a + 2 ^ d) d), eff_up, pow_succ]; congr 2; ring
    have hx : ∀ j ∈ (up a d).reverse, j - 1 ≠ a + 2 ^ (d + 1) := by
      intro j hj
      have := mem_up (List.mem_reverse.1 hj)
      have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      have := Nat.one_le_two_pow (n := d); omega
    refine ⟨?_, ?_⟩
    · rw [up, legal_append, legal_append]
      refine ⟨⟨lA, lB⟩, ?_⟩
      rw [app_append, hB]
      exact legal_symmDiff hx (legal_reverse _ _ lA)
    · rw [up, bnd_append, bnd_append]
      refine ⟨⟨bnd_mono (by omega) bA, bnd_mono (by omega) bB⟩, ?_⟩
      rw [app_append, hB]
      exact bnd_mono (by omega) (bnd_symmDiff (bnd_reverse _ _ _ bA))

theorem length_up (a d : ℕ) : (up a d).length = 3 ^ d := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih => simp [up, ih, pow_succ]; ring

/-- The pebble-count overhead of `sched` on length `L`. -/
def ovh (L : ℕ) : ℕ := if L = 0 then 0 else 2 * Nat.log 2 L + 2

theorem sched_props (L : ℕ) : ∀ (a : ℕ) (s : Finset ℕ), Hyp a s →
    Legal (sched a L) s ∧ Bnd (sched a L) s (s.card + ovh L) ∧ a + L ∈ app (sched a L) s ∧
    (∀ j ∈ sched a L, a < j ∧ j ≤ a + L) ∧ (sched a L).length ≤ 3 * L ^ 2 := by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro a s h
  by_cases hL : L = 0
  · subst hL; rw [sched]; simp only [dite_true]
    refine ⟨trivial, ?_, by simpa [app_nil] using h.1, by simp, by simp⟩
    simp [Bnd, ovh]
  · rw [sched, dif_neg hL]
    set d := Nat.log 2 L with hd
    have hpow : 2 ^ d ≤ L := Nat.pow_log_le_self 2 hL
    have hlt : L < 2 ^ (d + 1) := Nat.lt_pow_succ_log_self (by norm_num) L
    have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    set L' := L - 2 ^ d with hL'
    have hL'lt : L' < 2 ^ d := by omega
    have hL'L : L' < L := by have := Nat.one_le_two_pow (n := d); omega
    obtain ⟨lU, bU⟩ := legal_bnd_up d a s h
    have h1 := hyp_up (d := d) h
    obtain ⟨lR, bR, fR, mR, nR⟩ := ih L' hL'L (a + 2 ^ d) _ h1
    have hnot : a + 2 ^ d ∉ s := by
      intro hm; have := h.2 _ hm; have := Nat.one_le_two_pow (n := d); omega
    have hcard : (app (up a d) s).card = s.card + 1 := by
      rw [app_up h, Finset.card_insert_of_notMem hnot]
    have hovh : 1 + ovh L' ≤ 2 * d + 2 := by
      unfold ovh; split_ifs with h0
      · omega
      · have : Nat.log 2 L' < d := Nat.log_lt_of_lt_pow h0 hL'lt
        omega
    have hovhL : ovh L = 2 * d + 2 := by simp [ovh, hL, hd]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [legal_append]; exact ⟨lU, lR⟩
    · rw [bnd_append]
      refine ⟨bnd_mono ?_ bU, bnd_mono ?_ bR⟩
      · rw [hovhL]; omega
      · rw [hcard, hovhL]; omega
    · rw [app_append]; have : a + 2 ^ d + L' = a + L := by omega
      rw [← this]; exact fR
    · intro j hj
      rcases List.mem_append.1 hj with hj | hj
      · have := mem_up hj; omega
      · have := mR j hj; omega
    · rw [List.length_append, length_up]
      have h34 : 3 ^ d ≤ (2 ^ d) ^ 2 := by
        rw [← pow_mul, pow_mul']; exact Nat.pow_le_pow_left (by norm_num) d
      have : L = 2 ^ d + L' := by omega
      rw [this]; nlinarith


open Classical

variable {X : Type} (D : Data X)

/-- Hypotheses: the RSVL promise and the schedule properties. -/
structure Data.Good : Prop where
  promise : ∀ i ≤ D.L, D.V (D.S^[i] D.v0) i = true
  init : D.I 0 = {0}
  step : ∀ k < D.T, ∀ j, (j ∈ D.I k ↔ j ∉ D.I (k + 1)) →
    1 ≤ j ∧ j - 1 ∈ D.I k ∧ j - 1 ∈ D.I (k + 1)
  bound : ∀ k ≤ D.T, ∀ i ∈ D.I k, i ≤ D.L
  final : D.L ∈ D.I D.T
  pos : 1 ≤ D.T

theorem lookup_honest (x₀ : X) (f : ℕ → X) (l : List ℕ) (i : ℕ) (hi : i ∈ l) :
    lookup x₀ (l.map (fun j => (f j, j))) i = f i := by
  induction l with
  | nil => simp at hi
  | cons a l ih =>
    by_cases h : a = i
    · subst h; simp [lookup]
    · have hi' : i ∈ l := by simpa [Ne.symm h] using hi
      have := ih hi'
      simpa [lookup, List.find?_cons, h] using this

theorem trans_honest (S : X → X) (x₀ : X) (A B : Finset ℕ)
    (h : ∀ j ∈ B, j ∉ A → 1 ≤ j ∧ j - 1 ∈ A) :
    trans S x₀ A B ((A.sort (· ≤ ·)).map (fun i => (S^[i] x₀, i))) =
      (B.sort (· ≤ ·)).map (fun i => (S^[i] x₀, i)) := by
  unfold trans
  apply List.map_congr_left
  intro i hi
  rw [Finset.mem_sort] at hi
  by_cases hA : i ∈ A
  · simp [hA, lookup_honest x₀ (fun j => S^[j] x₀) _ i ((Finset.mem_sort _).2 hA)]
  · obtain ⟨h1, h2⟩ := h i hi hA
    simp only [hA, if_false, lookup_honest x₀ (fun j => S^[j] x₀) _ (i - 1) ((Finset.mem_sort _).2 h2)]
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
    simp [Function.iterate_succ_apply']

variable {D}

theorem honest_valid (hD : D.Good) {k : ℕ} (hk : k ≤ D.T) : D.Valid (D.honest k) := by
  refine ⟨hk, ?_, ?_⟩
  · simp [Data.honest, Function.comp_def]
  · intro p hp
    simp only [Data.honest, List.mem_map, Finset.mem_sort] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    exact hD.promise i (hD.bound k hk i hi)

theorem succ_honest (hD : D.Good) {k : ℕ} (hk : k < D.T) : D.succ (D.honest k) = D.honest (k + 1) := by
  have hv := honest_valid hD hk.le
  unfold Data.succ
  rw [if_pos (show D.Valid (D.honest k) ∧ (D.honest k).1 < D.T from ⟨hv, hk⟩)]
  simp only [Data.honest]
  congr 1
  apply trans_honest
  intro j hj hjA
  have := hD.step k hk j (by constructor <;> intro <;> simp_all)
  exact ⟨this.1, this.2.1⟩

theorem pred_honest (hD : D.Good) {k : ℕ} (hk : k < D.T) : D.pred (D.honest (k + 1)) = D.honest k := by
  have hv := honest_valid hD (show k + 1 ≤ D.T by omega)
  unfold Data.pred
  rw [if_pos (show D.Valid (D.honest (k + 1)) ∧ 0 < (D.honest (k + 1)).1 from ⟨hv, Nat.succ_pos k⟩)]
  simp only [Data.honest, Nat.add_sub_cancel]
  congr 1
  apply trans_honest
  intro j hj hjA
  have := hD.step k hk j (by constructor <;> intro <;> simp_all)
  exact ⟨this.1, this.2.2⟩

theorem meter_honest (hD : D.Good) {k : ℕ} (hk : k ≤ D.T) : D.meter (D.honest k) = k + 1 := by
  unfold Data.meter; rw [if_pos (honest_valid hD hk)]; rfl

/-- A valid vertex all of whose pebbles are honest is the honest vertex of its step. -/
theorem eq_honest_of_valid {y : Vtx X} (hv : D.Valid y) (hh : ∀ p ∈ y.2, p.1 = D.S^[p.2] D.v0) :
    y = D.honest y.1 := by
  obtain ⟨k, c⟩ := y
  simp only [Data.honest, Prod.mk.injEq, true_and]
  rw [← hv.2.1, List.map_map]
  conv_lhs => rw [← List.map_id c]
  apply List.map_congr_left
  intro p hp
  exact Prod.ext (hh p hp) rfl

theorem not_sol_of_not_valid {y : Vtx X} (hv : ¬ D.Valid y) : ¬ D.IsSol y := by
  have hs : D.succ y = y := by simp [Data.succ, hv]
  have hp : D.pred y = y := by simp [Data.pred, hv]
  have hm : D.meter y = 0 := by simp [Data.meter, hv]
  simp [Data.IsSol, hs, hp, hm]

theorem honest_ne {k l : ℕ} (h : k ≠ l) : D.honest k ≠ D.honest l := by
  simp [Data.honest, h]

/-- **Guarantee** of the abstract EOML instance. -/
theorem guarantee (hD : D.Good) :
    D.pred D.y0 = D.y0 ∧ D.y0 ≠ D.succ D.y0 ∧ D.meter D.y0 = 1 := by
  refine ⟨by simp [Data.pred, Data.y0, Data.honest], ?_, ?_⟩
  · rw [Data.y0, succ_honest hD hD.pos]; exact honest_ne (by omega)
  · simpa [Data.y0] using meter_honest hD (Nat.zero_le D.T)

theorem pred_zero : D.pred (D.honest 0) = D.honest 0 := by
  simp [Data.pred, Data.honest]

/-- An honest vertex before the last step is not a solution. -/
theorem not_sol_honest (hD : D.Good) {k : ℕ} (hk : k < D.T) : ¬ D.IsSol (D.honest k) := by
  have hs := succ_honest hD hk
  have hp := pred_honest hD hk
  have hm := meter_honest hD hk.le
  have hm1 := meter_honest hD (show k + 1 ≤ D.T by omega)
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp only [Data.IsSol, hs, hp, pred_zero, hm, hm1, Data.y0]
    simp
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hp' := pred_honest hD (show k' < D.T by omega)
    have hs' := succ_honest hD (show k' < D.T by omega)
    have hm' := meter_honest hD (show k' ≤ D.T by omega)
    have hne : D.honest (k' + 1) ≠ D.y0 := by rw [Data.y0]; exact honest_ne (by omega)
    simp only [Data.IsSol, hs, hp, hp', hs', hm, hm1, hm']
    push_cast
    simp only [hm', ne_eq, not_true_eq_false, false_and, false_or, or_false]
    rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩)
    · exact h
    · exact h (by ring)
    · exact h (by ring)

/-- **Decoding**: every EOML solution of the abstract line is valid and stores an RSVL solution:
a pebble `(v, i)`, `i ≤ L`, accepted by `V`, that is a sink (`i = L`) or a false positive. -/
theorem decode (hD : D.Good) {y : Vtx X} (hs : D.IsSol y) :
    D.Valid y ∧ ∃ p ∈ y.2, D.V p.1 p.2 = true ∧ p.2 ≤ D.L ∧ (p.2 = D.L ∨ p.1 ≠ D.S^[p.2] D.v0) := by
  by_cases hv : D.Valid y
  swap; · exact absurd hs (not_sol_of_not_valid hv)
  refine ⟨hv, ?_⟩
  have hidx : ∀ p ∈ y.2, p.2 ∈ D.I y.1 := by
    intro p hp
    have : p.2 ∈ y.2.map Prod.snd := List.mem_map_of_mem hp
    rwa [hv.2.1, Finset.mem_sort] at this
  by_contra hno
  have hall : ∀ p ∈ y.2, p.1 = D.S^[p.2] D.v0 ∧ p.2 ≠ D.L := by
    intro p hp
    have hV := hv.2.2 p hp
    have hL := hD.bound y.1 hv.1 p.2 (hidx p hp)
    refine ⟨?_, ?_⟩
    · by_contra h; exact hno ⟨p, hp, hV, hL, Or.inr h⟩
    · intro h; exact hno ⟨p, hp, hV, hL, Or.inl h⟩
  have hy := eq_honest_of_valid hv (fun p hp => (hall p hp).1)
  have hkT : y.1 < D.T := by
    rcases Nat.lt_or_ge y.1 D.T with h | h
    · exact h
    · exfalso
      have hk : y.1 = D.T := le_antisymm hv.1 h
      have hmem : D.L ∈ y.2.map Prod.snd := by rw [hv.2.1, Finset.mem_sort, hk]; exact hD.final
      obtain ⟨p, hp, hpL⟩ := List.mem_map.1 hmem
      exact (hall p hp).2 hpL
  rw [hy] at hs
  exact not_sol_honest hD hkT hs



/-! ### The Bennett line -/

theorem legal_get : ∀ (l : List ℕ) (s : Finset ℕ), Legal l s → ∀ k (hk : k < l.length),
    1 ≤ l[k] ∧ l[k] - 1 ∈ app (l.take k) s
  | [], _, _, k, hk => by simp at hk
  | j :: l, s, h, 0, _ => ⟨h.1, h.2.1⟩
  | j :: l, s, h, k + 1, hk => by
      simpa [app_cons] using legal_get l (tog s j) h.2.2 k (by simpa using hk)

theorem bnd_get : ∀ (l : List ℕ) (s : Finset ℕ) (c : ℕ), Bnd l s c → ∀ k,
    (app (l.take k) s).card ≤ c
  | [], s, c, h, k => by rw [List.take_nil, app_nil]; exact h
  | j :: l, s, c, h, 0 => h.1
  | j :: l, s, c, h, k + 1 => by simpa [app_cons] using bnd_get l (tog s j) c h.2 k

theorem hyp0 : Hyp 0 {0} := ⟨by simp, by simp⟩

theorem step_of_legal (l : List ℕ) (s : Finset ℕ) (lg : Legal l s) (k : ℕ) (j : ℕ)
    (hj : j ∈ app (l.take k) s ↔ j ∉ app (l.take (k + 1)) s) :
    1 ≤ j ∧ j - 1 ∈ app (l.take k) s ∧ j - 1 ∈ app (l.take (k + 1)) s := by
  rcases Nat.lt_or_ge k l.length with hkl | hkl
  · have htake : l.take (k + 1) = l.take k ++ [l[k]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hkl]; rfl
    rw [htake, app_append] at hj ⊢
    obtain ⟨h1, h2⟩ := legal_get l s lg k hkl
    have hjx : j = l[k] := by
      by_contra hne
      simp [app, tog, Finset.mem_symmDiff, hne] at hj
    subst hjx
    refine ⟨h1, h2, ?_⟩
    simp only [app, List.foldl_cons, List.foldl_nil, tog, Finset.mem_symmDiff, Finset.mem_singleton]
    left; exact ⟨h2, by omega⟩
  · rw [List.take_of_length_le hkl, List.take_of_length_le (by omega)] at hj
    exact absurd hj (by tauto)

theorem bennett_good {X : Type} (S : X → X) (V : X → ℕ → Bool) (v0 : X) (L : ℕ)
    (hp : ∀ i ≤ L, V (S^[i] v0) i = true) : (bennett S V v0 L).Good := by
  obtain ⟨lg, -, fin, mem, -⟩ := sched_props L 0 {0} hyp0
  refine ⟨hp, by simp [bennett, app_nil], ?_, ?_, ?_, by simp [bennett]⟩
  · intro k _ j hj
    exact step_of_legal _ _ lg k j hj
  · intro k _ i hi
    show i ≤ L
    rcases mem_app hi with hi | hi
    · simp at hi; omega
    · have := mem (i) (List.mem_of_mem_take hi); omega
  · simp only [bennett]
    rw [List.take_of_length_le (by omega)]
    simpa using fin

theorem bennett_card {X : Type} (S : X → X) (V : X → ℕ → Bool) (v0 : X) (L : ℕ) (k : ℕ) :
    ((bennett S V v0 L).I k).card ≤ 2 * Nat.log 2 L + 3 := by
  obtain ⟨-, bd, -, -, -⟩ := sched_props L 0 {0} hyp0
  have := bnd_get _ _ _ bd k
  simp only [bennett]
  refine this.trans ?_
  simp [ovh]; split_ifs <;> omega

/-- **C1 (combinatorial core of Theorem 3.3).** For every RSVL-like instance `(S, V, v0, L)`
satisfying the promise, the Bennett line satisfies the EOML guarantee, every EOML solution of it is
a valid vertex with at most `2 log L + 3` pebbles one of which is an RSVL solution (a sink or a
false positive), and the line has at most `3 L² + 1` steps. -/
theorem C1 {X : Type} (S : X → X) (V : X → ℕ → Bool) (v0 : X) (L : ℕ)
    (hp : ∀ i ≤ L, V (S^[i] v0) i = true) :
    ((bennett S V v0 L).pred (bennett S V v0 L).y0 = (bennett S V v0 L).y0 ∧
      (bennett S V v0 L).y0 ≠ (bennett S V v0 L).succ (bennett S V v0 L).y0 ∧
      (bennett S V v0 L).meter (bennett S V v0 L).y0 = 1) ∧
    (∀ y, (bennett S V v0 L).IsSol y →
      (bennett S V v0 L).Valid y ∧ y.2.length ≤ 2 * Nat.log 2 L + 3 ∧
      ∃ p ∈ y.2, V p.1 p.2 = true ∧ p.2 ≤ L ∧ (p.2 = L ∨ p.1 ≠ S^[p.2] v0)) ∧
    (bennett S V v0 L).T ≤ 3 * L ^ 2 + 1 := by
  have hD := bennett_good S V v0 L hp
  refine ⟨guarantee hD, ?_, ?_⟩
  · intro y hs
    obtain ⟨hv, hdec⟩ := decode hD hs
    refine ⟨hv, ?_, hdec⟩
    have hlen : y.2.length = ((bennett S V v0 L).I y.1).card := by
      rw [← List.length_map (f := Prod.snd), hv.2.1, Finset.length_sort]
    rw [hlen]; exact bennett_card S V v0 L y.1
  · obtain ⟨-, -, -, -, hlen⟩ := sched_props L 0 {0} hyp0
    simp only [bennett]; omega

end PPADSIS.SubexpSIS.Pebble

end


/-! ## Part: Solutions.C2_descent -/
section

namespace PPADSIS.SubexpSIS.Pebble

/-! ### Closed-form descent for `up` -/

/-- The pebbles added by the first `r` moves of `up a d` (as a list). -/
def upCfg : ℕ → ℕ → ℕ → List ℕ
  | 0, a, r => if r = 0 then [] else [a + 1]
  | d + 1, a, r =>
    if r ≤ 3 ^ d then upCfg d a r
    else if r ≤ 2 * 3 ^ d then (a + 2 ^ d) :: upCfg d (a + 2 ^ d) (r - 3 ^ d)
    else (a + 2 ^ (d + 1)) :: upCfg d a (3 * 3 ^ d - r)

/-- The `r`-th move of `up a d`. -/
def upMv : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a + 1
  | d + 1, a, r =>
    if r < 3 ^ d then upMv d a r
    else if r < 2 * 3 ^ d then upMv d (a + 2 ^ d) (r - 3 ^ d)
    else upMv d a (3 * 3 ^ d - 1 - r)

theorem eff_take_drop (l : List ℕ) (m : ℕ) : eff (l.drop m) = symmDiff (eff l) (eff (l.take m)) := by
  have h := eff_append (l.take m) (l.drop m)
  rw [List.take_append_drop] at h
  rw [h, symmDiff_comm (eff (l.take m)) (eff (l.drop m)), symmDiff_assoc, symmDiff_self]
  exact (symmDiff_empty _).symm

theorem toFinset_cons_of_not_mem {x : ℕ} {l : List ℕ} (h : x ∉ l) :
    (x :: l).toFinset = symmDiff {x} l.toFinset := by
  rw [List.toFinset_cons, symmDiff_comm, symmDiff_singleton_of_not_mem (by simpa using h)]

theorem upCfg_spec : ∀ (d a r : ℕ), r ≤ 3 ^ d →
    eff ((up a d).take r) = (upCfg d a r).toFinset ∧ (upCfg d a r).Nodup ∧
      ∀ x ∈ upCfg d a r, a < x ∧ x ≤ a + 2 ^ d
  | 0, a, r, hr => by
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · simp [upCfg, eff, app]
    · have : r = 1 := by simp at hr; omega
      subst this
      simp [upCfg, up, eff, app, tog]
  | d + 1, a, r, hr => by
    have hn : 3 ^ (d + 1) = 3 * 3 ^ d := by ring
    have hlen : (up a d).length = 3 ^ d := length_up a d
    have hlen' : (up (a + 2 ^ d) d).length = 3 ^ d := length_up _ d
    have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    simp only [upCfg, up]
    by_cases h1 : r ≤ 3 ^ d
    · rw [if_pos h1, List.append_assoc, List.take_append, hlen,
        show r - 3 ^ d = 0 by omega, List.take_zero, List.append_nil]
      obtain ⟨e, nd, rg⟩ := upCfg_spec d a r h1
      refine ⟨e, nd, fun x hx => ?_⟩
      have := rg x hx; omega
    rw [if_neg h1]
    by_cases h2' : r ≤ 2 * 3 ^ d
    · rw [if_pos h2']
      obtain ⟨e, nd, rg⟩ := upCfg_spec d (a + 2 ^ d) (r - 3 ^ d) (by omega)
      have hnot : a + 2 ^ d ∉ upCfg d (a + 2 ^ d) (r - 3 ^ d) := fun h => by have := rg _ h; omega
      refine ⟨?_, List.nodup_cons.2 ⟨hnot, nd⟩, fun x hx => ?_⟩
      · rw [List.append_assoc, List.take_append, hlen, List.take_of_length_le (by omega),
          List.take_append, hlen', show r - 3 ^ d - 3 ^ d = 0 by omega, List.take_zero,
          List.append_nil, eff_append, eff_up, e, toFinset_cons_of_not_mem hnot]
      · rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · have := rg x hx; omega
    · rw [if_neg h2']
      obtain ⟨e, nd, rg⟩ := upCfg_spec d a (3 * 3 ^ d - r) (by omega)
      have hnot : a + 2 ^ (d + 1) ∉ upCfg d a (3 * 3 ^ d - r) := fun h => by have := rg _ h; omega
      refine ⟨?_, List.nodup_cons.2 ⟨hnot, nd⟩, fun x hx => ?_⟩
      · have htake : (up a d ++ up (a + 2 ^ d) d ++ (up a d).reverse).take r =
            up a d ++ up (a + 2 ^ d) d ++ ((up a d).drop (3 * 3 ^ d - r)).reverse := by
          rw [List.take_append, List.length_append, hlen, hlen',
            List.take_of_length_le (by rw [List.length_append, hlen, hlen']; omega), List.take_reverse, hlen]
          rw [show 3 ^ d - (r - (3 ^ d + 3 ^ d)) = 3 * 3 ^ d - r by omega]
        rw [htake, eff_append, eff_append, eff_reverse, eff_take_drop, eff_up, eff_up, e,
          toFinset_cons_of_not_mem hnot]
        rw [show a + 2 ^ d + 2 ^ d = a + 2 ^ (d + 1) by omega]
        ext y
        simp only [Finset.mem_symmDiff, Finset.mem_singleton]
        tauto
      · rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · have := rg x hx; omega

theorem upMv_spec : ∀ (d a r : ℕ), r < 3 ^ d → (up a d)[r]? = some (upMv d a r)
  | 0, a, r, hr => by
    have : r = 0 := by simp at hr; omega
    subst this; rfl
  | d + 1, a, r, hr => by
    have hlen : (up a d).length = 3 ^ d := length_up a d
    have hlen' : (up (a + 2 ^ d) d).length = 3 ^ d := length_up _ d
    have hn : 3 ^ (d + 1) = 3 * 3 ^ d := by ring
    simp only [upMv, up]
    by_cases h1 : r < 3 ^ d
    · rw [if_pos h1, List.append_assoc, List.getElem?_append_left (by omega)]
      exact upMv_spec d a r h1
    rw [if_neg h1, List.append_assoc, List.getElem?_append_right (by omega), hlen]
    by_cases h2 : r < 2 * 3 ^ d
    · rw [if_pos h2, List.getElem?_append_left (by omega)]
      exact upMv_spec d (a + 2 ^ d) (r - 3 ^ d) (by omega)
    · rw [if_neg h2, List.getElem?_append_right (by omega), hlen', List.getElem?_reverse (by omega), hlen,
        show 3 ^ d - 1 - (r - 3 ^ d - 3 ^ d) = 3 * 3 ^ d - 1 - r by omega]
      exact upMv_spec d a (3 * 3 ^ d - 1 - r) (by omega)


/-! ### Closed-form descent for `sched` -/

/-- The pebbles added by the first `k` moves of `sched a L`. -/
def schedCfg (a L k : ℕ) : List ℕ :=
  if h : L = 0 then [] else
    if k ≤ 3 ^ Nat.log 2 L then upCfg (Nat.log 2 L) a k
    else (a + 2 ^ Nat.log 2 L) :: schedCfg (a + 2 ^ Nat.log 2 L) (L - 2 ^ Nat.log 2 L) (k - 3 ^ Nat.log 2 L)
termination_by L
decreasing_by have := Nat.pow_log_le_self 2 h; have := Nat.one_le_two_pow (n := Nat.log 2 L); omega

theorem schedCfg_spec (L : ℕ) : ∀ (a k : ℕ),
    eff ((sched a L).take k) = (schedCfg a L k).toFinset ∧ (schedCfg a L k).Nodup ∧
      ∀ x ∈ schedCfg a L k, a < x ∧ x ≤ a + L := by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro a k
  by_cases hL : L = 0
  · subst hL; rw [sched, schedCfg]; simp [eff, app]
  rw [sched, schedCfg, dif_neg hL, dif_neg hL]
  set d := Nat.log 2 L with hd
  have hpow : 2 ^ d ≤ L := Nat.pow_log_le_self 2 hL
  have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have hlen : (up a d).length = 3 ^ d := length_up a d
  by_cases hk : k ≤ 3 ^ d
  · rw [if_pos hk, List.take_append, hlen, show k - 3 ^ d = 0 by omega, List.take_zero, List.append_nil]
    obtain ⟨e, nd, rg⟩ := upCfg_spec d a k hk
    exact ⟨e, nd, fun x hx => by have := rg x hx; omega⟩
  · rw [if_neg hk, List.take_append, hlen, List.take_of_length_le (by omega), eff_append, eff_up]
    obtain ⟨e, nd, rg⟩ := ih (L - 2 ^ d) (by omega) (a + 2 ^ d) (k - 3 ^ d)
    have hnot : a + 2 ^ d ∉ schedCfg (a + 2 ^ d) (L - 2 ^ d) (k - 3 ^ d) := fun h => by have := rg _ h; omega
    refine ⟨by rw [e, toFinset_cons_of_not_mem hnot], List.nodup_cons.2 ⟨hnot, nd⟩, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · have := rg x hx; omega

/-- **The pebble set at step `k` of the Bennett line**, in closed form. -/
def cfgList (L k : ℕ) : List ℕ := 0 :: schedCfg 0 L k

theorem bennett_I {X : Type} (S : X → X) (V : X → ℕ → Bool) (v0 : X) (L k : ℕ) :
    (bennett S V v0 L).I k = (cfgList L k).toFinset ∧ (cfgList L k).Nodup := by
  obtain ⟨e, nd, rg⟩ := schedCfg_spec L 0 k
  have h0 : 0 ∉ schedCfg 0 L k := fun h => by have := rg 0 h; omega
  refine ⟨?_, List.nodup_cons.2 ⟨h0, nd⟩⟩
  show app ((sched 0 L).take k) {0} = _
  rw [app_eq, e, cfgList, toFinset_cons_of_not_mem h0]


/-! ### The descent as an iterated state machine -/

theorem size_eq_log (n : ℕ) (h : n ≠ 0) : Nat.size n = Nat.log 2 n + 1 := by
  apply le_antisymm
  · rw [Nat.size_le]; exact Nat.lt_pow_succ_log_self (by norm_num) n
  · exact Nat.lt_size.2 (Nat.pow_log_le_self 2 h)

/-- The state: phase (0 schedule, 1 `up`, 2 done), base `a`, remaining length, the depth as a unary
list, the step counter, and the pebbles found so far. -/
abbrev DS := ℕ × ℕ × ℕ × List Unit × ℕ × List ℕ

/-- One step of the descent. -/
def dstep (s : DS) : DS :=
  if s.1 = 0 then
    if s.2.2.1 = 0 then (2, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2)
    else if s.2.2.2.2.1 ≤ 3 ^ (Nat.size s.2.2.1 - 1) then
      (1, s.2.1, s.2.2.1, List.replicate (Nat.size s.2.2.1 - 1) (), s.2.2.2.2.1, s.2.2.2.2.2)
    else (0, s.2.1 + 2 ^ (Nat.size s.2.2.1 - 1), s.2.2.1 - 2 ^ (Nat.size s.2.2.1 - 1), s.2.2.2.1,
      s.2.2.2.2.1 - 3 ^ (Nat.size s.2.2.1 - 1), s.2.2.2.2.2 ++ [s.2.1 + 2 ^ (Nat.size s.2.2.1 - 1)])
  else if s.1 = 1 then
    if s.2.2.2.1.length = 0 then
      (2, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2 ++ (if s.2.2.2.2.1 = 0 then [] else [s.2.1 + 1]))
    else if s.2.2.2.2.1 ≤ 3 ^ s.2.2.2.1.tail.length then
      (1, s.2.1, s.2.2.1, s.2.2.2.1.tail, s.2.2.2.2.1, s.2.2.2.2.2)
    else if s.2.2.2.2.1 ≤ 2 * 3 ^ s.2.2.2.1.tail.length then
      (1, s.2.1 + 2 ^ s.2.2.2.1.tail.length, s.2.2.1, s.2.2.2.1.tail, s.2.2.2.2.1 - 3 ^ s.2.2.2.1.tail.length,
        s.2.2.2.2.2 ++ [s.2.1 + 2 ^ s.2.2.2.1.tail.length])
    else (1, s.2.1, s.2.2.1, s.2.2.2.1.tail, 3 * 3 ^ s.2.2.2.1.tail.length - s.2.2.2.2.1,
      s.2.2.2.2.2 ++ [s.2.1 + 2 ^ s.2.2.2.1.length])
  else s

theorem dstep_done (a Lr : ℕ) (dl : List Unit) (r : ℕ) (acc : List ℕ) :
    ∀ j, dstep^[j] (2, a, Lr, dl, r, acc) = (2, a, Lr, dl, r, acc)
  | 0 => rfl
  | j + 1 => by rw [Function.iterate_succ_apply, show dstep (2, a, Lr, dl, r, acc) = (2, a, Lr, dl, r, acc) from rfl,
      dstep_done a Lr dl r acc j]

/-- In phase 1, `d + 1` steps run the `up` descent. -/
theorem dstep_up : ∀ (d a Lr r : ℕ) (acc : List ℕ) (j : ℕ), d + 1 ≤ j →
    (dstep^[j] (1, a, Lr, List.replicate d (), r, acc)).2.2.2.2.2 = acc ++ upCfg d a r
  | 0, a, Lr, r, acc, j, hj => by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [Function.iterate_succ_apply]
    have : dstep (1, a, Lr, List.replicate 0 (), r, acc) =
        (2, a, Lr, [], r, acc ++ (if r = 0 then [] else [a + 1])) := by simp [dstep]
    rw [this, dstep_done]
    simp [upCfg]
  | d + 1, a, Lr, r, acc, j, hj => by
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [Function.iterate_succ_apply]
    simp only [upCfg]
    by_cases h1 : r ≤ 3 ^ d
    · have : dstep (1, a, Lr, List.replicate (d + 1) (), r, acc) = (1, a, Lr, List.replicate d (), r, acc) := by
        simp [dstep, h1]
      rw [this, dstep_up d a Lr r acc j' (by omega), if_pos h1]
    by_cases h2 : r ≤ 2 * 3 ^ d
    · have : dstep (1, a, Lr, List.replicate (d + 1) (), r, acc) =
          (1, a + 2 ^ d, Lr, List.replicate d (), r - 3 ^ d, acc ++ [a + 2 ^ d]) := by
        simp [dstep, h1, h2]
      rw [this, dstep_up d _ Lr _ _ j' (by omega), if_neg h1, if_pos h2]; simp
    · have : dstep (1, a, Lr, List.replicate (d + 1) (), r, acc) =
          (1, a, Lr, List.replicate d (), 3 * 3 ^ d - r, acc ++ [a + 2 ^ (d + 1)]) := by
        simp [dstep, h1, h2]
      rw [this, dstep_up d _ Lr _ _ j' (by omega), if_neg h1, if_neg h2]; simp

/-- In phase 0, `2 size(Lr) + 2` steps run the whole schedule descent. -/
theorem dstep_sched (Lr : ℕ) : ∀ (a r : ℕ) (dl : List Unit) (acc : List ℕ) (j : ℕ), 2 * Nat.size Lr + 2 ≤ j →
    (dstep^[j] (0, a, Lr, dl, r, acc)).2.2.2.2.2 = acc ++ schedCfg a Lr r := by
  induction Lr using Nat.strong_induction_on with
  | _ Lr ih =>
  intro a r dl acc j hj
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [Function.iterate_succ_apply]
  by_cases hL : Lr = 0
  · subst hL
    have : dstep (0, a, 0, dl, r, acc) = (2, a, 0, dl, r, acc) := by simp [dstep]
    rw [this, dstep_done, schedCfg]; simp
  have hs := size_eq_log Lr hL
  set d := Nat.log 2 Lr with hd
  have hpow : 2 ^ d ≤ Lr := Nat.pow_log_le_self 2 hL
  have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  rw [schedCfg, dif_neg hL]
  by_cases hk : r ≤ 3 ^ d
  · have : dstep (0, a, Lr, dl, r, acc) = (1, a, Lr, List.replicate d (), r, acc) := by
      simp [dstep, hL, hs, hk]
    rw [this, dstep_up d a Lr r acc j' (by omega), if_pos hk]
  · have : dstep (0, a, Lr, dl, r, acc) =
        (0, a + 2 ^ d, Lr - 2 ^ d, dl, r - 3 ^ d, acc ++ [a + 2 ^ d]) := by
      simp [dstep, hL, hs, hk]
    have hlt : Lr - 2 ^ d < 2 ^ d := by
      have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) Lr
      rw [← hd, pow_succ] at this; omega
    have hsz : Nat.size (Lr - 2 ^ d) ≤ d := Nat.size_le.2 hlt
    rw [this, ih (Lr - 2 ^ d) (by omega) _ _ _ _ j' (by omega), if_neg hk]; simp [← hd]

/-- **The pebble set by iteration.** -/
def cfgIt (L k : ℕ) : List ℕ := 0 :: (dstep^[2 * Nat.size L + 2] (0, 0, L, [], k, [])).2.2.2.2.2

theorem cfgIt_eq (L k : ℕ) : cfgIt L k = cfgList L k := by
  unfold cfgIt cfgList
  rw [dstep_sched L 0 k [] [] _ le_rfl]; rfl

end PPADSIS.SubexpSIS.Pebble

end


/-! ## Part: Solutions.C2_poly -/
section

namespace PPADSIS.SubexpSIS.Pebble
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile

section PowPoly
variable {α : Type} [Coding α]

theorem size_poly : Poly Nat.size := ⟨PolyProgram.natSize⟩

theorem value_pow2 (n : ℕ) : Word.value (List.replicate n false ++ [true]) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, Word.value_cons, ih, pow_succ]; ring

@[fun_prop] theorem pow2len_c {g : α → List Unit} (hg : Poly g) : Poly (fun x => 2 ^ (g x).length) := by
  have e : (fun x => 2 ^ (g x).length) = fun x => Word.value ((g x).map (fun _ => false) ++ [true]) := by
    funext x; rw [← value_pow2]; congr 2; simp [List.map_const']
  rw [e]
  have hv : Poly Word.value := ⟨BooleanLists.valueProgram⟩
  refine Poly.comp hv (app_c ?_ (const_c _))
  exact Poly.list_map (f := fun (_ : α) (_ : Unit) => false) (as := g) (const_c false) hg

@[fun_prop] theorem pow3len_c {g : α → List Unit} (hg : Poly g) : Poly (fun x => 3 ^ (g x).length) := by
  have e : (fun x => 3 ^ (g x).length) = fun x => (g x).foldl (fun acc _ => 3 * acc) 1 := by
    funext x
    have : ∀ (l : List Unit) (c : ℕ), l.foldl (fun acc _ => 3 * acc) c = 3 ^ l.length * c := by
      intro l; induction l with
      | nil => intro c; simp
      | cons u l ih => intro c; simp [List.foldl_cons, ih, pow_succ]; ring
    rw [this]; ring
  rw [e]
  refine FptBridge.poly_foldl_grow (op := fun (_ : α) (acc : ℕ) (_ : Unit) => 3 * acc)
    (Poly.comp (f := fun x : ℕ × ℕ => x.1 * x.2) (g := fun p : α × (ℕ × Unit) => (3, p.2.1)) Poly.nat_mul
      (Poly.pair (const_c 3) (Poly.comp Poly.fst Poly.snd))) hg (const_c 1) 0 (Polynomial.C 2) ?_
  intro a g b
  change (Nat.bits (3 * g)).length ≤ (Nat.bits g).length + 0 * _ + Polynomial.eval _ (Polynomial.C 2)
  have e1 : ∀ n : ℕ, n.bits.length = Nat.size n := fun n => by rw [Nat.size_eq_bits_len]
  rw [e1, e1, Polynomial.eval_C, Nat.zero_mul, Nat.add_zero]
  rw [Nat.size_le]
  calc 3 * g < 4 * 2 ^ Nat.size g := by have := Nat.lt_size_self g; omega
    _ = 2 ^ (Nat.size g + 2) := by ring

theorem rep_size (n : ℕ) : List.replicate (Nat.size n - 1) () = (Nat.bits n).tail.map (fun _ => ()) := by
  rw [List.map_const', List.length_tail, Nat.size_eq_bits_len]

@[fun_prop] theorem repsz_c {f : α → ℕ} (hf : Poly f) : Poly (fun x => List.replicate (Nat.size (f x) - 1) ()) := by
  have e : (fun x => List.replicate (Nat.size (f x) - 1) ()) = fun x => (Nat.bits (f x)).tail.map (fun _ => ()) := by
    funext x; exact rep_size _
  rw [e]
  exact Poly.list_map (f := fun (_ : α) (_ : Bool) => ()) (as := fun x => (Nat.bits (f x)).tail) (const_c ())
    (Poly.comp Poly.list_tail (Poly.comp bits_poly hf))

@[fun_prop] theorem pow2sz_c {f : α → ℕ} (hf : Poly f) : Poly (fun x => 2 ^ (Nat.size (f x) - 1)) := by
  have := pow2len_c (repsz_c hf); simpa using this
@[fun_prop] theorem pow3sz_c {f : α → ℕ} (hf : Poly f) : Poly (fun x => 3 ^ (Nat.size (f x) - 1)) := by
  have := pow3len_c (repsz_c hf); simpa using this
@[fun_prop] theorem tail_c {β : Type} [Coding β] [Inhabited β] {g : α → List β} (hg : Poly g) :
    Poly (fun x => (g x).tail) := Poly.comp Poly.list_tail hg

end PowPoly

attribute [fun_prop] and_c cons_c min_c max_c fst_c snd_c getD_cc eqtrue_c

theorem dstep_poly : Poly dstep := by
  unfold dstep
  fun_prop


/-! ### The run invariant -/

def DInv (L k j : ℕ) (s : DS) : Prop :=
  s.1 ≤ 2 ∧ s.2.1 ≤ L ∧ s.2.2.1 ≤ L ∧ s.2.2.2.1.length ≤ Nat.size L ∧ s.2.2.2.2.1 ≤ k + 3 ^ Nat.size L ∧
  (∀ x ∈ s.2.2.2.2.2, x ≤ 2 * L + 1) ∧ s.2.2.2.2.2.length ≤ j ∧
  (s.1 = 0 → s.2.1 + s.2.2.1 ≤ L) ∧ (s.1 = 1 → s.2.1 + 2 ^ s.2.2.2.1.length ≤ L)

theorem pow_size_sub_le (n : ℕ) (h : n ≠ 0) : 2 ^ (Nat.size n - 1) ≤ n := by
  rw [size_eq_log n h, Nat.add_sub_cancel]; exact Nat.pow_log_le_self 2 h

theorem dinv_step {L k j : ℕ} {s : DS} (h : DInv L k j s) : DInv L k (j + 1) (dstep s) := by
  obtain ⟨ph, a, Lr, dl, r, acc⟩ := s
  obtain ⟨hph, ha, hLr, hdl, hr, hacc, hlen, h0, h1⟩ := h
  simp only at hph ha hLr hdl hr hacc hlen h0 h1
  have hsL : Nat.size Lr ≤ Nat.size L := Nat.size_le_size hLr
  have hpow3 : ∀ t, t ≤ Nat.size L → 3 ^ t ≤ 3 ^ Nat.size L := fun t ht => Nat.pow_le_pow_right (by norm_num) ht
  unfold dstep
  simp only
  split_ifs with p0 pL pk p1 pd pr1 pr2 <;> unfold DInv <;> dsimp only
  · exact ⟨by omega, ha, hLr, hdl, hr, hacc, by omega, fun h => by omega, fun h => by omega⟩
  · have hp := pow_size_sub_le Lr pL
    exact ⟨by omega, ha, hLr, by simp; omega, hr, hacc, by omega, fun h => by omega,
      fun _ => by simp; have := h0 p0; omega⟩
  · have hp := pow_size_sub_le Lr pL
    have := h0 p0
    have hs1 : Lr - 2 ^ (Nat.size Lr - 1) ≤ Lr := Nat.sub_le _ _
    have hs2 : r - 3 ^ (Nat.size Lr - 1) ≤ r := Nat.sub_le _ _
    have hs3 : a + 2 ^ (Nat.size Lr - 1) + (Lr - 2 ^ (Nat.size Lr - 1)) = a + Lr := by omega
    refine ⟨by omega, by omega, by omega, hdl, by omega, ?_, by simp; omega, fun _ => by omega, fun h => by omega⟩
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hacc x hx
    · simp at hx; omega
  · have := h1 p1
    refine ⟨by omega, ha, hLr, hdl, hr, ?_, by simp; omega, fun h => by omega, fun h => by omega⟩
    intro x hx
    simp only [List.append_nil] at hx
    exact hacc x hx
  · have := h1 p1
    have h2 : 2 ^ dl.length ≥ 1 := Nat.one_le_two_pow
    refine ⟨by omega, ha, hLr, hdl, hr, ?_, by simp; omega, fun h => by omega, fun h => by omega⟩
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hacc x hx
    · rw [List.mem_singleton] at hx; omega
  · have := h1 p1
    have hl : dl.tail.length + 1 = dl.length := by
      cases dl with
      | nil => simp at pd
      | cons u t => simp
    have hp : 2 ^ dl.tail.length ≤ 2 ^ dl.length := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact ⟨by omega, ha, hLr, by omega, hr, hacc, by omega, fun h => by omega, fun _ => by omega⟩
  · have := h1 p1
    have hl : dl.tail.length + 1 = dl.length := by
      cases dl with
      | nil => simp at pd
      | cons u t => simp
    have e2 : 2 ^ dl.length = 2 ^ dl.tail.length + 2 ^ dl.tail.length := by rw [← hl, pow_succ]; ring
    refine ⟨by omega, by omega, hLr, by omega, by omega, ?_, by simp; omega, fun h => by omega, fun _ => by omega⟩
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hacc x hx
    · rw [List.mem_singleton] at hx; omega
  · have := h1 p1
    have hl : dl.tail.length + 1 = dl.length := by
      cases dl with
      | nil => simp at pd
      | cons u t => simp
    have e3 : 3 * 3 ^ dl.tail.length = 3 ^ dl.length := by rw [← hl, pow_succ]; ring
    have hp2 : 2 ^ dl.tail.length ≤ 2 ^ dl.length := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := hpow3 dl.length hdl
    refine ⟨by omega, ha, hLr, by omega, by omega, ?_, by simp; omega, fun h => by omega, fun _ => by omega⟩
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hacc x hx
    · rw [List.mem_singleton] at hx; omega
  · exact ⟨hph, ha, hLr, hdl, hr, hacc, by omega, h0, h1⟩

theorem dinv_iter (L k : ℕ) : ∀ j, DInv L k j (dstep^[j] (0, 0, L, [], k, []))
  | 0 => ⟨by simp, by simp, le_rfl, by simp, by simp, by simp, by simp, fun _ => by simp, fun h => by simp at h⟩
  | j + 1 => by rw [Function.iterate_succ_apply']; exact dinv_step (dinv_iter L k j)


/-! ### Encoding sizes and the polynomial-time descent -/

theorem bits_len (n : ℕ) : (Nat.bits n).length = Nat.size n := by rw [Nat.size_eq_bits_len]

theorem enc_list_le {β : Type} (e : β → List Bool) (l : List β) (M : ℕ) (h : ∀ x ∈ l, (e x).length ≤ M) :
    (encodeList e l).length ≤ l.length * (2 * M + 1) := by
  induction l with
  | nil => simp [encodeList]
  | cons x l ih =>
    rw [EncodedList.cons_length]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.length_cons]; nlinarith

theorem enc_units (l : List Unit) : (encodeList (fun _ : Unit => ([] : List Bool)) l).length = l.length := by
  induction l with
  | nil => rfl
  | cons u l ih => rw [EncodedList.cons_length, ih]; simp; ring

theorem enc_pair_len {α β : Type} [Coding α] [Coding β] (x : α × β) :
    (enc x).length = 2 * (enc x.1).length + 1 + (enc x.2).length := encodePair_length enc enc x
theorem enc_nat_len (n : ℕ) : (enc n).length = Nat.size n := bits_len n

theorem size_le_of_le {x y : ℕ} (h : x ≤ y) : Nat.size x ≤ Nat.size y := Nat.size_le_size h

theorem dstate_size {L k j : ℕ} {s : DS} (h : DInv L k j s) (hj : j ≤ 2 * Nat.size L + 2) :
    (enc s).length ≤ (2 * (enc (L, k)).length + 6) ^ 2 := by
  obtain ⟨ph, a, Lr, dl, r, acc⟩ := s
  obtain ⟨hph, ha, hLr, hdl, hr, hacc, hlen, -, -⟩ := h
  simp only at hph ha hLr hdl hr hacc hlen
  have hn : (enc (L, k)).length = 2 * (Nat.size L) + 1 + (Nat.size k) := by
    show (encodePair enc enc (L, k)).length = _
    rw [encodePair_length]; show 2 * (Nat.bits L).length + 1 + (Nat.bits k).length = _
    rw [bits_len, bits_len]
  have hph' : Nat.size ph ≤ 2 := Nat.size_le.2 (by omega)
  have ha' : Nat.size a ≤ (Nat.size L) := size_le_of_le ha
  have hLr' : Nat.size Lr ≤ (Nat.size L) := size_le_of_le hLr
  have hr' : Nat.size r ≤ (Nat.size k) + 2 * (Nat.size L) + 1 := by
    rw [Nat.size_le]
    have h1 : k < 2 ^ (Nat.size k) := Nat.lt_size_self k
    have h2 : 3 ^ (Nat.size L) ≤ 2 ^ (2 * (Nat.size L)) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) (Nat.size L)
    have h3 : 2 ^ (Nat.size k) ≤ 2 ^ ((Nat.size k) + 2 * (Nat.size L)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 2 ^ (2 * (Nat.size L)) ≤ 2 ^ ((Nat.size k) + 2 * (Nat.size L)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h5 : r < 2 ^ ((Nat.size k) + 2 * (Nat.size L)) + 2 ^ ((Nat.size k) + 2 * (Nat.size L)) := by omega
    rw [pow_succ]; omega
  have hx' : ∀ x ∈ acc, (enc x).length ≤ (Nat.size L) + 1 := by
    intro x hx
    show (Nat.bits x).length ≤ _
    rw [bits_len, Nat.size_le]
    have := hacc x hx
    have := Nat.lt_size_self L
    rw [pow_succ]; omega
  have hacc' : (enc acc).length ≤ acc.length * (2 * ((Nat.size L) + 1) + 1) := enc_list_le Nat.bits acc ((Nat.size L) + 1) hx'
  have hdl' : (enc dl).length = dl.length := enc_units dl
  have hs : (enc (ph, a, Lr, dl, r, acc)).length =
      2 * Nat.size ph + 1 + (2 * Nat.size a + 1 + (2 * Nat.size Lr + 1 + (2 * (enc dl).length + 1 +
        (2 * Nat.size r + 1 + (enc acc).length)))) := by
    simp only [enc_pair_len, enc_nat_len]
  rw [hs, hn]
  have : acc.length * (2 * ((Nat.size L) + 1) + 1) ≤ (2 * (Nat.size L) + 2) * (2 * (Nat.size L) + 3) := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

theorem foldl_rep (n : ℕ) (s : DS) : (List.replicate n ()).foldl (fun s _ => dstep s) s = dstep^[n] s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.foldl_cons, ih, Function.iterate_succ_apply]

/-- **The closed-form pebble set is polynomial-time.** -/
theorem cfgIt_poly : Poly (fun x : ℕ × ℕ => cfgIt x.1 x.2) := by
  have hxs : Poly (fun x : ℕ × ℕ => List.replicate (2 * Nat.size x.1 + 2) ()) := by
    have e : (fun x : ℕ × ℕ => List.replicate (2 * Nat.size x.1 + 2) ()) =
        fun x => (Nat.bits x.1 ++ Nat.bits x.1).map (fun _ => ()) ++ [(), ()] := by
      funext x
      rw [unit_list_eq ((Nat.bits x.1 ++ Nat.bits x.1).map (fun _ => ()) ++ [(), ()])]
      congr 1; simp [bits_len]; ring
    rw [e]
    refine app_c ?_ (const_c _)
    exact Poly.list_map (f := fun (_ : ℕ × ℕ) (_ : Bool) => ()) (as := fun x => Nat.bits x.1 ++ Nat.bits x.1)
      (const_c ()) (app_c (Poly.comp bits_poly Poly.fst) (Poly.comp bits_poly Poly.fst))
  have hfold : Poly (fun x : ℕ × ℕ => (List.replicate (2 * Nat.size x.1 + 2) ()).foldl (fun s _ => dstep s)
      ((0, 0, x.1, [], x.2, []) : DS)) := by
    refine FptBridge.poly_foldl (op := fun (_ : ℕ × ℕ) (s : DS) (_ : Unit) => dstep s)
      (Poly.comp dstep_poly (Poly.comp Poly.fst Poly.snd)) hxs (by fun_prop)
      ((2 * Polynomial.X + Polynomial.C 6) ^ 2) ?_
    intro x pre suf hps
    have hpre : pre = List.replicate pre.length () := unit_list_eq pre
    have hlen : pre.length ≤ 2 * Nat.size x.1 + 2 := by
      have := congrArg List.length hps; simp at this; omega
    rw [hpre, foldl_rep]
    have := dstate_size (dinv_iter x.1 x.2 pre.length) hlen
    simpa [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul] using this
  have e : (fun x : ℕ × ℕ => cfgIt x.1 x.2) = fun x => 0 :: ((List.replicate (2 * Nat.size x.1 + 2) ()).foldl
      (fun s _ => dstep s) ((0, 0, x.1, [], x.2, []) : DS)).2.2.2.2.2 := by
    funext x; rw [foldl_rep]; rfl
  rw [e]
  fun_prop

end PPADSIS.SubexpSIS.Pebble

end


/-! ## Part: Solutions.C3_parse -/
section

/-! # Parsing the self-delimiting codes `encNat` and `encStr` in polynomial time -/

namespace PPADSIS.SubexpSIS.Parse
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile

/-- Number of `(true, b)` pairs before the terminating `false`. -/
def pCnt (w : List Bool) : ℕ := (List.range (w.length + 1)).findIdx (fun j => !(w[2 * j]?.getD false))
/-- The bits carried by those pairs. -/
def pBits (w : List Bool) : List Bool := (List.range (pCnt w)).map (fun j => w[2 * j + 1]?.getD false)
/-- Length of the leading code. -/
def pLen (w : List Bool) : ℕ := 2 * pCnt w + 1
def natVal (w : List Bool) : ℕ := Word.value (pBits w)

theorem pair_get (x rest : List Bool) :
    (∀ j < x.length, (x.flatMap (fun b => [true, b]) ++ rest)[2 * j]? = some true ∧
      (x.flatMap (fun b => [true, b]) ++ rest)[2 * j + 1]? = x[j]?) ∧
    ∀ i, (x.flatMap (fun b => [true, b]) ++ rest)[2 * x.length + i]? = rest[i]? := by
  induction x with
  | nil => simp
  | cons b x ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨fun j hj => ?_, fun i => ?_⟩
    · cases j with
      | zero => simp
      | succ j =>
        have := h1 j (by simpa using hj)
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc] at this ⊢
        rw [show 2 * (j + 1) = 2 * j + 2 by ring, show 2 * j + 1 + 1 + 1 = 2 * j + 1 + 2 by ring]
        simp only [List.getElem?_cons_succ, List.length_cons, List.getElem?_cons_succ] at *
        simpa [List.append_assoc] using this
    · have := h2 i
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc, List.length_cons] at this ⊢
      rw [show 2 * (x.length + 1) + i = 2 * x.length + i + 1 + 1 by ring]
      simpa [List.append_assoc] using this

theorem enc_get (x rest : List Bool) :
    (∀ j < x.length, (encStr x ++ rest)[2 * j]? = some true ∧ (encStr x ++ rest)[2 * j + 1]? = x[j]?) ∧
    (encStr x ++ rest)[2 * x.length]? = some false ∧
    ∀ i, (encStr x ++ rest)[2 * x.length + 1 + i]? = rest[i]? := by
  obtain ⟨h1, h2⟩ := pair_get x (false :: rest)
  unfold encStr
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  refine ⟨h1, by simpa using h2 0, fun i => by rw [show 2 * x.length + 1 + i = 2 * x.length + (i + 1) by ring, h2]; simp⟩

theorem pCnt_enc (x rest : List Bool) : pCnt (encStr x ++ rest) = x.length := by
  obtain ⟨h1, h2, -⟩ := enc_get x rest
  unfold pCnt
  have hlen : x.length < (List.range ((encStr x ++ rest).length + 1)).length := by
    simp [encStr]; omega
  rw [List.findIdx_eq hlen]
  refine ⟨by simp [h2], fun j hj => ?_⟩
  have := (h1 j (by simpa using hj)).1
  simp [this]

theorem pBits_enc (x rest : List Bool) : pBits (encStr x ++ rest) = x := by
  obtain ⟨h1, -, -⟩ := enc_get x rest
  unfold pBits; rw [pCnt_enc]
  apply List.ext_getElem (by simp)
  intro j hj _
  simp at hj
  simp [(h1 j hj).2, hj]

theorem drop_enc (x rest : List Bool) : (encStr x ++ rest).drop (pLen (encStr x ++ rest)) = rest := by
  unfold pLen; rw [pCnt_enc]
  have : (encStr x).length = 2 * x.length + 1 := by simp [encStr]; ring
  rw [← this, List.drop_left]

theorem encNat_eq (a : ℕ) : encNat a = encStr (Nat.bits a) := rfl

theorem natVal_enc (a : ℕ) (rest : List Bool) : natVal (encNat a ++ rest) = a := by
  rw [encNat_eq, natVal, pBits_enc, Word.value_bits]

attribute [fun_prop] range_c

section P
variable {α : Type} [Coding α]

theorem range_succ_c {w : α → List Bool} (hw : Poly w) : Poly (fun x => List.range ((w x).length + 1)) := by
  have e : (fun x => List.range ((w x).length + 1)) = fun x => List.range ((w x) ++ [false]).length := by
    funext x; simp
  rw [e]; exact range_c (app_c hw (const_c _))

theorem take_c {β : Type} [Coding β] [Inhabited β] {l : α → List β} {n : α → ℕ} (hl : Poly l) (hn : Poly n) :
    Poly (fun x => (l x).take (n x)) := Poly.comp QMCNumericRuntime.parser_take_poly (Poly.pair hl hn)

theorem drop_c {β : Type} [Coding β] [Inhabited β] {l : α → List β} {n : α → ℕ} (hl : Poly l) (hn : Poly n) :
    Poly (fun x => (l x).drop (n x)) := Poly.comp QMCNumericRuntime.parser_drop_poly (Poly.pair hl hn)

@[fun_prop] theorem pCnt_c {w : α → List Bool} (hw : Poly w) : Poly (fun x => pCnt (w x)) := by
  unfold pCnt
  exact Poly.list_findIdx (f := fun x (j : ℕ) => !((w x)[2 * j]?.getD false)) (by fun_prop) (range_succ_c hw)

theorem pCnt_le (w : List Bool) : pCnt w ≤ w.length + 1 := by
  unfold pCnt
  have := List.findIdx_le_length (p := fun j => !(w[2 * j]?.getD false)) (xs := List.range (w.length + 1))
  simpa using this

@[fun_prop] theorem pBits_c {w : α → List Bool} (hw : Poly w) : Poly (fun x => pBits (w x)) := by
  have e : (fun x => pBits (w x)) = fun x =>
      ((List.range ((w x).length + 1)).take (pCnt (w x))).map (fun j => (w x)[2 * j + 1]?.getD false) := by
    funext x; unfold pBits; rw [List.take_range, min_eq_left (pCnt_le _)]
  rw [e]
  exact Poly.list_map (f := fun x (j : ℕ) => (w x)[2 * j + 1]?.getD false) (by fun_prop)
    (take_c (range_succ_c hw) (pCnt_c hw))

@[fun_prop] theorem pLen_c {w : α → List Bool} (hw : Poly w) : Poly (fun x => pLen (w x)) := by
  unfold pLen; fun_prop

@[fun_prop] theorem natVal_c {w : α → List Bool} (hw : Poly w) : Poly (fun x => natVal (w x)) := by
  unfold natVal
  exact Poly.comp ⟨BooleanLists.valueProgram⟩ (pBits_c hw)

end P

/-! ### Sequences of tokens -/

/-- One step of the token scan: record the current position and jump over the token there
(positions are capped at the length of the word). -/
def seqStep (tl : List Bool → ℕ) (w : List Bool) (s : ℕ × List ℕ) : ℕ × List ℕ :=
  (min (s.1 + tl (w.drop s.1)) w.length, s.2 ++ [s.1])

/-- The start positions of `k` consecutive tokens beginning at `p0` (at most `|w|` of them). -/
def seqPos (tl : List Bool → ℕ) (w : List Bool) (p0 k : ℕ) : ℕ × List ℕ :=
  ((w.take k).map (fun _ => ())).foldl (fun s _ => seqStep tl w s) (min p0 w.length, [])

theorem seq_fold {β : Type} (tl : List Bool → ℕ) (dec : List Bool → β) :
    ∀ (ts : List (List Bool)) (pre rest : List Bool) (acc : List ℕ),
      (∀ t ∈ ts, ∀ r, dec (t ++ r) = dec t ∧ tl (t ++ r) = t.length) →
      let w := pre ++ ts.flatten ++ rest
      let s := (List.replicate ts.length ()).foldl (fun s _ => seqStep tl w s) (pre.length, acc)
      s.1 = pre.length + ts.flatten.length ∧
        s.2.map (fun p => dec (w.drop p)) = acc.map (fun p => dec (w.drop p)) ++ ts.map dec
  | [], pre, rest, acc, _ => by simp
  | t :: ts, pre, rest, acc, hts => by
    intro w s
    have ht := hts t (by simp)
    have hw : w = (pre ++ t) ++ ts.flatten ++ rest := by simp [w]
    have hd : w.drop pre.length = t ++ (ts.flatten ++ rest) := by simp [w]
    have hstep : seqStep tl w (pre.length, acc) = ((pre ++ t).length, acc ++ [pre.length]) := by
      unfold seqStep
      rw [hd, (ht _).2]; simp [w]
    have ih := seq_fold tl dec ts (pre ++ t) rest (acc ++ [pre.length]) (fun t' h' => hts t' (by simp [h']))
    simp only at ih
    rw [← hw] at ih
    have hs : s = (List.replicate ts.length ()).foldl (fun s _ => seqStep tl w s)
        ((pre ++ t).length, acc ++ [pre.length]) := by
      simp only [s, List.length_cons, List.replicate_succ, List.foldl_cons, hstep]
    rw [hs]
    refine ⟨by rw [ih.1]; simp; ring, ?_⟩
    rw [ih.2]
    simp [hd, (ht _).1]

theorem seqPos_spec {β : Type} (tl : List Bool → ℕ) (dec : List Bool → β)
    (ts : List (List Bool)) (hts : ∀ t ∈ ts, ∀ r, dec (t ++ r) = dec t ∧ tl (t ++ r) = t.length)
    (hne : ∀ t ∈ ts, t ≠ []) (pre rest : List Bool) :
    let w := pre ++ ts.flatten ++ rest
    (seqPos tl w pre.length ts.length).1 = pre.length + ts.flatten.length ∧
      (seqPos tl w pre.length ts.length).2.map (fun p => dec (w.drop p)) = ts.map dec := by
  intro w
  have hk : ts.length ≤ ts.flatten.length := by
    clear hts
    induction ts with
    | nil => simp
    | cons t ts ih =>
      have := List.length_pos_iff.2 (hne t (by simp))
      have := ih (fun t' ht' => hne t' (by simp [ht']))
      simp only [List.flatten_cons, List.length_append, List.length_cons]; omega
  have hrep : (w.take ts.length).map (fun _ => ()) = List.replicate ts.length () := by
    rw [List.map_const', List.length_take]; congr 1; simp only [w, List.length_append]; omega
  have hmin : min pre.length w.length = pre.length := by simp only [w, List.length_append]; omega
  unfold seqPos; rw [hrep, hmin]
  have := seq_fold tl dec ts pre rest [] hts
  simp only at this
  have hw : w = pre ++ (ts.flatten ++ rest) := by simp [w]
  rw [hw]
  simpa using this

section SP
variable {α : Type} [Coding α]

theorem enc_bool_list (l : List Bool) : (enc l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    show (encodeList enc (b :: l)).length = _
    rw [EncodedList.cons_length]; change _ + (enc l).length = _; rw [ih]; simp [enc, Coding.encode, encodeBool]; ring

theorem seqPos_poly (tl : List Bool → ℕ) (htl : Poly tl) :
    Poly (fun a : List Bool × ℕ × ℕ => seqPos tl a.1 a.2.1 a.2.2) := by
  unfold seqPos
  have hst : Poly (fun p : (List Bool × ℕ × ℕ) × ((ℕ × List ℕ) × Unit) => seqStep tl p.1.1 p.2.1) := by
    unfold seqStep
    have h1 : Poly (fun p : (List Bool × ℕ × ℕ) × ((ℕ × List ℕ) × Unit) => tl (p.1.1.drop p.2.1.1)) :=
      Poly.comp htl (drop_c (by fun_prop) (by fun_prop))
    refine Poly.pair (min_c (add_c (by fun_prop) h1) (len_c (by fun_prop))) (app_c (by fun_prop) (cons_c (by fun_prop) (const_c [])))
  refine FptBridge.poly_foldl (op := fun (a : List Bool × ℕ × ℕ) s (_ : Unit) => seqStep tl a.1 s) hst
    (Poly.list_map (f := fun (_ : List Bool × ℕ × ℕ) (_ : Bool) => ()) (const_c ())
      (take_c (by fun_prop) (by fun_prop))) (by fun_prop) ((Polynomial.X + 2) ^ 3) ?_
  intro a pre suf hps
  -- invariant: position ≤ |w|, all recorded positions ≤ |w|, at most |pre| of them
  have inv : ∀ (l : List Unit), l.length ≤ a.1.length →
      let s := l.foldl (fun s _ => seqStep tl a.1 s) (min a.2.1 a.1.length, [])
      s.1 ≤ a.1.length ∧ (∀ p ∈ s.2, p ≤ a.1.length) ∧ s.2.length = l.length := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro _; simp
    | append_singleton l u ih =>
      intro hl
      simp only [List.length_append, List.length_singleton] at hl
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set s0 := List.foldl (fun s x => seqStep tl a.1 s) (min a.2.1 a.1.length, []) l
      have e : seqStep tl a.1 s0 = (min (s0.1 + tl (a.1.drop s0.1)) a.1.length, s0.2 ++ [s0.1]) := rfl
      rw [e]
      refine ⟨min_le_right _ _, fun p hp => ?_, by simp [h3]⟩
      rcases List.mem_append.1 hp with hp | hp
      · exact h2 p hp
      · simp at hp; omega
  have hlen : pre.length ≤ a.1.length := by
    have := congrArg List.length hps; simp at this; omega
  obtain ⟨h1, h2, h3⟩ := inv pre hlen
  set s := pre.foldl (fun s _ => seqStep tl a.1 s) (min a.2.1 a.1.length, [])
  have hw : a.1.length ≤ (enc a).length := by
    have e1 : (enc a).length = 2 * (enc a.1).length + 1 + (enc a.2).length := Pebble.enc_pair_len a
    have e2 := enc_bool_list a.1
    omega
  have hsz : Nat.size a.1.length ≤ a.1.length := by
    rw [Nat.size_le]; exact Nat.lt_two_pow_self
  have hp : ∀ p ∈ s.2, (enc p).length ≤ a.1.length := fun p hp =>
    (Pebble.enc_nat_len p).trans_le ((Nat.size_le_size (h2 p hp)).trans hsz)
  have hl := Pebble.enc_list_le Nat.bits s.2 a.1.length hp
  have e : (enc s).length = 2 * Nat.size s.1 + 1 + (encodeList Nat.bits s.2).length := by
    rw [Pebble.enc_pair_len, Pebble.enc_nat_len]; rfl
  have hs1 : Nat.size s.1 ≤ a.1.length := (Nat.size_le_size h1).trans hsz
  rw [e]
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
  set n := (enc a).length
  have : s.2.length * (2 * a.1.length + 1) ≤ n * (2 * n + 1) := Nat.mul_le_mul (by omega) (by omega)
  nlinarith

end SP
end PPADSIS.SubexpSIS.Parse

end


/-! ## Part: Solutions.C3_circ -/
section

/-! # Parsing and evaluating circuit descriptions in polynomial time -/

namespace PPADSIS.SubexpSIS.Parse
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile

theorem pLen_enc (a : ℕ) (r : List Bool) : pLen (encNat a ++ r) = (encNat a).length := by
  rw [encNat_eq, pLen, pCnt_enc]; simp [encStr]; ring

theorem natVal_enc' (a : ℕ) (r : List Bool) : natVal (encNat a ++ r) = a := natVal_enc a r

theorem encNat_ne (a : ℕ) : encNat a ≠ [] := by simp [encNat]

/-- A gate as a triple `(tag, i, j)`. -/
def gRep : Gate → ℕ × ℕ × ℕ
  | .const b => (0, if b then 1 else 0, 0)
  | .not i => (1, i, 0)
  | .and i j => (2, i, j)
  | .or i j => (3, i, j)

def gTag (w : List Bool) : ℕ :=
  if w[0]?.getD false then (if w[1]?.getD false then 3 else 2) else (if w[1]?.getD false then 1 else 0)

def gTok (w : List Bool) : ℕ × ℕ × ℕ :=
  if gTag w = 0 then (0, if w[2]?.getD false then 1 else 0, 0)
  else (gTag w, natVal (w.drop 2), if gTag w = 1 then 0 else natVal (w.drop (2 + pLen (w.drop 2))))

def gLen (w : List Bool) : ℕ :=
  if gTag w = 0 then 3 else if gTag w = 1 then 2 + pLen (w.drop 2)
  else 2 + pLen (w.drop 2) + pLen (w.drop (2 + pLen (w.drop 2)))

theorem gate_tok (g : Gate) (r : List Bool) :
    gTok (g.enc ++ r) = gRep g ∧ gLen (g.enc ++ r) = g.enc.length := by
  cases g with
  | const b => cases b <;> simp [gTok, gLen, gTag, Gate.enc, gRep]
  | not i =>
    have e : (Gate.not i).enc ++ r = [false, true] ++ (encNat i ++ r) := by simp [Gate.enc]
    rw [e]
    simp only [gTok, gLen, gTag, gRep, Gate.enc]
    simp [pLen_enc, natVal_enc']; ring
  | and i j =>
    have e : (Gate.and i j).enc ++ r = [true, false] ++ (encNat i ++ (encNat j ++ r)) := by simp [Gate.enc]
    rw [e]
    have hd : ∀ (c d : Bool), List.drop (2 + (encNat i).length) (c :: d :: (encNat i ++ (encNat j ++ r))) = encNat j ++ r := by
      intro c d
      rw [show c :: d :: (encNat i ++ (encNat j ++ r)) = ([c, d] ++ encNat i) ++ (encNat j ++ r) by simp,
        show 2 + (encNat i).length = ([c, d] ++ encNat i).length by simp; ring, List.drop_left]
    simp only [gTok, gLen, gTag, gRep, Gate.enc]
    simp [pLen_enc, natVal_enc', hd]; ring
  | or i j =>
    have e : (Gate.or i j).enc ++ r = [true, true] ++ (encNat i ++ (encNat j ++ r)) := by simp [Gate.enc]
    rw [e]
    have hd : ∀ (c d : Bool), List.drop (2 + (encNat i).length) (c :: d :: (encNat i ++ (encNat j ++ r))) = encNat j ++ r := by
      intro c d
      rw [show c :: d :: (encNat i ++ (encNat j ++ r)) = ([c, d] ++ encNat i) ++ (encNat j ++ r) by simp,
        show 2 + (encNat i).length = ([c, d] ++ encNat i).length by simp; ring, List.drop_left]
    simp only [gTok, gLen, gTag, gRep, Gate.enc]
    simp [pLen_enc, natVal_enc', hd]; ring

theorem gate_ne (g : Gate) : g.enc ≠ [] := by cases g <;> simp [Gate.enc]

/-- A parsed circuit: inputs, gates as triples, outputs. -/
abbrev CR := ℕ × List (ℕ × ℕ × ℕ) × List ℕ

def cRep (C : Circuit) : CR := (C.nIn, C.gates.map gRep, C.outs)

/-- Parse a circuit description at the front of `w`; also return the length read. -/
def parseC (w : List Bool) : CR × ℕ :=
  let p1 := pLen w
  let p2 := p1 + pLen (w.drop p1)
  let sg := seqPos gLen w p2 (natVal (w.drop p1))
  let p4 := sg.1 + pLen (w.drop sg.1)
  let so := seqPos pLen w p4 (natVal (w.drop sg.1))
  ((natVal w, sg.2.map (fun p => gTok (w.drop p)), so.2.map (fun p => natVal (w.drop p))), so.1)

theorem parseC_enc (C : Circuit) (r : List Bool) : parseC (C.enc ++ r) = (cRep C, C.enc.length) := by
  set ng := C.gates.length
  set gs := C.gates.map Gate.enc
  set os := C.outs.map encNat
  have hgs : C.gates.flatMap Gate.enc = gs.flatten := by simp [gs, List.flatMap]
  have hos : C.outs.flatMap encNat = os.flatten := by simp [os, List.flatMap]
  set w := C.enc ++ r with hw
  have hw1 : w = encNat C.nIn ++ (encNat ng ++ (gs.flatten ++ (encNat C.outs.length ++ (os.flatten ++ r)))) := by
    simp [w, Circuit.enc, hgs, hos, ng]
  -- gate tokens
  have hG := seqPos_spec gLen gTok gs
    (by intro t ht r'; simp only [gs, List.mem_map] at ht; obtain ⟨g, -, rfl⟩ := ht
        exact ⟨by rw [(gate_tok g r').1, ← (gate_tok g []).1, List.append_nil], (gate_tok g r').2⟩)
    (by intro t ht; simp only [gs, List.mem_map] at ht; obtain ⟨g, -, rfl⟩ := ht; exact gate_ne g)
    (encNat C.nIn ++ encNat ng) (encNat C.outs.length ++ (os.flatten ++ r))
  have hO := seqPos_spec pLen natVal os
    (by intro t ht r'; simp only [os, List.mem_map] at ht; obtain ⟨o, -, rfl⟩ := ht
        exact ⟨by rw [natVal_enc', ← List.append_nil (encNat o), natVal_enc'], by rw [pLen_enc]⟩)
    (by intro t ht; simp only [os, List.mem_map] at ht; obtain ⟨o, -, rfl⟩ := ht; exact encNat_ne o)
    (encNat C.nIn ++ encNat ng ++ gs.flatten ++ encNat C.outs.length) r
  simp only at hG hO
  have ew1 : encNat C.nIn ++ encNat ng ++ gs.flatten ++ (encNat C.outs.length ++ (os.flatten ++ r)) = w := by
    rw [hw1]; simp
  have ew2 : encNat C.nIn ++ encNat ng ++ gs.flatten ++ encNat C.outs.length ++ os.flatten ++ r = w := by
    rw [hw1]; simp
  rw [ew1] at hG; rw [ew2] at hO
  have hgl : gs.length = ng := by simp [gs, ng]
  have hol : os.length = C.outs.length := by simp [os]
  rw [hgl] at hG; rw [hol] at hO
  -- the reads
  have d1 : pLen w = (encNat C.nIn).length := by rw [hw1, pLen_enc]
  have d1' : w.drop (encNat C.nIn).length = encNat ng ++ (gs.flatten ++ (encNat C.outs.length ++ (os.flatten ++ r))) := by
    rw [hw1, List.drop_left]
  have d2 : pLen (w.drop (encNat C.nIn).length) = (encNat ng).length := by rw [d1', pLen_enc]
  have v2 : natVal (w.drop (encNat C.nIn).length) = ng := by rw [d1', natVal_enc']
  have hp3 : (encNat C.nIn ++ encNat ng).length + gs.flatten.length =
      (encNat C.nIn ++ encNat ng ++ gs.flatten).length := by simp only [List.length_append]
  have d3 : w.drop (encNat C.nIn ++ encNat ng ++ gs.flatten).length = encNat C.outs.length ++ (os.flatten ++ r) := by
    rw [← ew1, List.drop_left]
  have hp5 : (encNat C.nIn ++ encNat ng ++ gs.flatten).length + (encNat C.outs.length).length =
      (encNat C.nIn ++ encNat ng ++ gs.flatten ++ encNat C.outs.length).length := by simp only [List.length_append]
  unfold parseC
  simp only [d1, d2, v2]
  rw [show (encNat C.nIn).length + (encNat ng).length = (encNat C.nIn ++ encNat ng).length by simp]
  rw [hG.1, hp3, d3, pLen_enc, natVal_enc', hp5, hO.1, hG.2, hO.2]
  simp only [cRep, gs, os, List.map_map, Prod.mk.injEq]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hw1, natVal_enc']
  · apply List.map_congr_left; intro g _
    simp only [Function.comp]; rw [← (gate_tok g []).1, List.append_nil]
  · conv_rhs => rw [← List.map_id C.outs]
    apply List.map_congr_left; intro o _
    simp only [Function.comp, id]; rw [← List.append_nil (encNat o), natVal_enc']
  · simp [Circuit.enc, hgs, hos, gs, os, ng]; ring


/-! ### Polynomial time of the parser -/

section PC
variable {α : Type} [Coding α]

@[fun_prop] theorem gTag_c {w : α → List Bool} (hw : Poly w) : Poly (fun x => gTag (w x)) := by
  unfold gTag; fun_prop

@[fun_prop] theorem gTok_c {w : α → List Bool} (hw : Poly w) : Poly (fun x => gTok (w x)) := by
  unfold gTok
  have h2 : Poly (fun x => (w x).drop 2) := drop_c hw (const_c 2)
  have h3 : Poly (fun x => (w x).drop (2 + pLen ((w x).drop 2))) := drop_c hw (by fun_prop)
  fun_prop

@[fun_prop] theorem gLen_c {w : α → List Bool} (hw : Poly w) : Poly (fun x => gLen (w x)) := by
  unfold gLen
  have h2 : Poly (fun x => (w x).drop 2) := drop_c hw (const_c 2)
  have h3 : Poly (fun x => (w x).drop (2 + pLen ((w x).drop 2))) := drop_c hw (by fun_prop)
  fun_prop

theorem seqPos_c (tl : List Bool → ℕ) (htl : Poly tl) {w : α → List Bool} {p k : α → ℕ}
    (hw : Poly w) (hp : Poly p) (hk : Poly k) : Poly (fun x => seqPos tl (w x) (p x) (k x)) :=
  Poly.comp (f := fun a : List Bool × ℕ × ℕ => seqPos tl a.1 a.2.1 a.2.2) (seqPos_poly tl htl)
    (Poly.pair hw (Poly.pair hp hk))

end PC

def gStart (w : List Bool) : ℕ := pLen w + pLen (w.drop (pLen w))
def sgOf (w : List Bool) : ℕ × List ℕ := seqPos gLen w (gStart w) (natVal (w.drop (pLen w)))
def oStart (w : List Bool) : ℕ := (sgOf w).1 + pLen (w.drop (sgOf w).1)
def soOf (w : List Bool) : ℕ × List ℕ := seqPos pLen w (oStart w) (natVal (w.drop (sgOf w).1))

theorem parseC_eq (w : List Bool) : parseC w =
    ((natVal w, (sgOf w).2.map (fun p => gTok (w.drop p)), (soOf w).2.map (fun p => natVal (w.drop p))), (soOf w).1) :=
  rfl

theorem dropPL_poly : Poly (fun w : List Bool => w.drop (pLen w)) := drop_c Poly.identity (pLen_c Poly.identity)
theorem gStart_poly : Poly gStart := by
  unfold gStart; exact add_c (pLen_c Poly.identity) (pLen_c dropPL_poly)
theorem sgOf_poly : Poly sgOf := by
  unfold sgOf; exact seqPos_c gLen (gLen_c Poly.identity) Poly.identity gStart_poly (natVal_c dropPL_poly)
theorem dropSG_poly : Poly (fun w : List Bool => w.drop (sgOf w).1) :=
  drop_c Poly.identity (Poly.comp Poly.fst sgOf_poly)
theorem oStart_poly : Poly oStart := by
  unfold oStart; exact add_c (Poly.comp Poly.fst sgOf_poly) (pLen_c dropSG_poly)
theorem soOf_poly : Poly soOf := by
  unfold soOf; exact seqPos_c pLen (pLen_c Poly.identity) Poly.identity oStart_poly (natVal_c dropSG_poly)

theorem mapTok_poly : Poly (fun a : List Bool × List ℕ => a.2.map (fun p => gTok (a.1.drop p))) := by
  refine Poly.list_map (f := fun (a : List Bool × List ℕ) (p : ℕ) => gTok (a.1.drop p)) ?_ Poly.snd
  exact gTok_c (drop_c (Poly.comp Poly.fst Poly.fst) Poly.snd)

theorem mapNat_poly : Poly (fun a : List Bool × List ℕ => a.2.map (fun p => natVal (a.1.drop p))) := by
  refine Poly.list_map (f := fun (a : List Bool × List ℕ) (p : ℕ) => natVal (a.1.drop p)) ?_ Poly.snd
  exact natVal_c (drop_c (Poly.comp Poly.fst Poly.fst) Poly.snd)

attribute [irreducible] gStart sgOf oStart soOf

set_option maxHeartbeats 1000000 in
theorem mapG_poly : Poly (fun w : List Bool => (sgOf w).2.map (fun p => gTok (w.drop p))) :=
  Poly.comp (f := fun a : List Bool × List ℕ => a.2.map (fun p => gTok (a.1.drop p)))
    (g := fun w => (w, (sgOf w).2)) mapTok_poly (Poly.pair Poly.identity (Poly.comp Poly.snd sgOf_poly))

set_option maxHeartbeats 1000000 in
theorem mapO_poly : Poly (fun w : List Bool => (soOf w).2.map (fun p => natVal (w.drop p))) :=
  Poly.comp (f := fun a : List Bool × List ℕ => a.2.map (fun p => natVal (a.1.drop p)))
    (g := fun w => (w, (soOf w).2)) mapNat_poly (Poly.pair Poly.identity (Poly.comp Poly.snd soOf_poly))

set_option maxHeartbeats 1000000 in
theorem parseC_poly : Poly parseC := by
  have e : parseC = (fun w : List Bool => ((natVal w, (sgOf w).2.map (fun p => gTok (w.drop p)),
      (soOf w).2.map (fun p => natVal (w.drop p))), (soOf w).1)) := funext parseC_eq
  rw [e]
  exact Poly.pair (Poly.pair (natVal_c Poly.identity) (Poly.pair mapG_poly mapO_poly)) (Poly.comp Poly.fst soOf_poly)


/-! ### Evaluating a parsed circuit -/

def gVal (ws : List Bool) (g : ℕ × ℕ × ℕ) : Bool :=
  if g.1 = 0 then decide (g.2.1 = 1)
  else if g.1 = 1 then !(ws[g.2.1]?.getD false)
  else if g.1 = 2 then (ws[g.2.1]?.getD false && ws[g.2.2]?.getD false)
  else (ws[g.2.1]?.getD false || ws[g.2.2]?.getD false)

def wires (gs : List (ℕ × ℕ × ℕ)) (x : List Bool) : List Bool := gs.foldl (fun ws g => ws ++ [gVal ws g]) x

def evalR (c : CR) (x : List Bool) : List Bool := c.2.2.map (fun o => (wires c.2.1 x)[o]?.getD false)

theorem gVal_rep (ws : List Bool) (g : Gate) : gVal ws (gRep g) = g.value ws := by
  cases g with
  | const b => cases b <;> simp [gVal, gRep, Gate.value]
  | not i => simp [gVal, gRep, Gate.value, List.getD_eq_getElem?_getD]
  | and i j => simp [gVal, gRep, Gate.value, List.getD_eq_getElem?_getD]
  | or i j => simp [gVal, gRep, Gate.value, List.getD_eq_getElem?_getD]

theorem evalR_rep (C : Circuit) (x : List Bool) : evalR (cRep C) x = C.eval x := by
  unfold evalR cRep wires Circuit.eval
  simp only [List.foldl_map, gVal_rep, List.getD_eq_getElem?_getD]

theorem len_le_enc {β : Type} [Coding β] (l : List β) : l.length ≤ (enc l).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    show _ ≤ (encodeList enc (x :: l)).length
    rw [EncodedList.cons_length]; change _ ≤ _ + (enc l).length; simp; omega

theorem wires_len (gs : List (ℕ × ℕ × ℕ)) (x : List Bool) : (wires gs x).length = x.length + gs.length := by
  unfold wires
  induction gs generalizing x with
  | nil => simp
  | cons g gs ih => simp only [List.foldl_cons, List.length_cons]; rw [ih]; simp; ring

theorem gVal_poly : Poly (fun p : List Bool × (ℕ × ℕ × ℕ) => gVal p.1 p.2) := by
  unfold gVal; fun_prop

theorem wires_poly : Poly (fun a : List (ℕ × ℕ × ℕ) × List Bool => wires a.1 a.2) := by
  unfold wires
  refine FptBridge.poly_foldl (op := fun (_ : List (ℕ × ℕ × ℕ) × List Bool) ws g => ws ++ [gVal ws g])
    ?_ Poly.fst Poly.snd (Polynomial.C 3 * Polynomial.X) ?_
  · have := gVal_poly
    refine app_c (Poly.comp Poly.fst Poly.snd) (cons_c ?_ (const_c []))
    exact Poly.comp (f := fun p : List Bool × (ℕ × ℕ × ℕ) => gVal p.1 p.2) (g := fun p : (List (ℕ × ℕ × ℕ) × List Bool) × (List Bool × (ℕ × ℕ × ℕ)) => p.2) this Poly.snd
  · intro a pre suf hps
    have h1 := wires_len pre a.2
    unfold wires at h1
    rw [enc_bool_list, h1]
    have hp : pre.length ≤ a.1.length := by rw [hps]; simp
    have h2 := len_le_enc a.1
    have h3 := enc_bool_list a.2
    have h4 := Pebble.enc_pair_len a
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega

theorem evalR_poly : Poly (fun a : CR × List Bool => evalR a.1 a.2) := by
  unfold evalR
  have hw : Poly (fun a : CR × List Bool => wires a.1.2.1 a.2) :=
    Poly.comp (f := fun a : List (ℕ × ℕ × ℕ) × List Bool => wires a.1 a.2) wires_poly
      (Poly.pair (Poly.comp Poly.fst (Poly.comp Poly.snd Poly.fst)) Poly.snd)
  exact Poly.list_map (f := fun (a : CR × List Bool) (o : ℕ) => (wires a.1.2.1 a.2)[o]?.getD false)
    (Poly.list_getD_comp false (Poly.comp hw Poly.fst) Poly.snd) (by fun_prop)


/-! ### Parsing an RSVL instance -/

/-- A parsed RSVL instance: `m`, `S`, `V`, `L`, `v0`. -/
abbrev IR := ℕ × CR × CR × ℕ × List Bool

def iRep (I : RSVLInstance) : IR := (I.m, cRep I.S, cRep I.V, I.L, I.v0)

def q1 (w : List Bool) : ℕ := pLen w
def q2 (w : List Bool) : ℕ := q1 w + (parseC (w.drop (q1 w))).2
def q3 (w : List Bool) : ℕ := q2 w + (parseC (w.drop (q2 w))).2
def q4 (w : List Bool) : ℕ := q3 w + pLen (w.drop (q3 w))

def parseI (w : List Bool) : IR :=
  (natVal w, (parseC (w.drop (q1 w))).1, (parseC (w.drop (q2 w))).1, natVal (w.drop (q3 w)), pBits (w.drop (q4 w)))

theorem parseI_enc (I : RSVLInstance) : parseI I.enc = iRep I := by
  have hw : I.enc = encNat I.m ++ (I.S.enc ++ (I.V.enc ++ (encNat I.L ++ (encStr I.v0 ++ [])))) := by
    simp [RSVLInstance.enc]
  have e1 : q1 I.enc = (encNat I.m).length := by unfold q1; rw [hw, pLen_enc]
  have d1 : I.enc.drop (q1 I.enc) = I.S.enc ++ (I.V.enc ++ (encNat I.L ++ (encStr I.v0 ++ []))) := by
    rw [e1, hw, List.drop_left]
  have e2 : q2 I.enc = (encNat I.m ++ I.S.enc).length := by
    unfold q2; rw [d1, parseC_enc, e1]; simp only [List.length_append]
  have d2 : I.enc.drop (q2 I.enc) = I.V.enc ++ (encNat I.L ++ (encStr I.v0 ++ [])) := by
    rw [e2, hw, ← List.append_assoc, List.drop_left]
  have e3 : q3 I.enc = (encNat I.m ++ I.S.enc ++ I.V.enc).length := by
    unfold q3; rw [d2, parseC_enc, e2]; simp only [List.length_append, Nat.add_assoc]
  have d3 : I.enc.drop (q3 I.enc) = encNat I.L ++ (encStr I.v0 ++ []) := by
    rw [e3, hw]; simp only [← List.append_assoc]; rw [List.append_assoc _ (encNat I.L), List.append_assoc _ (encNat I.L ++ _)]
    rw [List.drop_left]
  have e4 : q4 I.enc = (encNat I.m ++ I.S.enc ++ I.V.enc ++ encNat I.L).length := by
    unfold q4; rw [d3, pLen_enc, e3]; simp only [List.length_append, Nat.add_assoc]
  have d4 : I.enc.drop (q4 I.enc) = encStr I.v0 ++ [] := by
    rw [e4, hw]; simp only [← List.append_assoc]; rw [List.append_assoc _ (encStr I.v0), List.drop_left]
  unfold parseI iRep
  rw [d1, d2, d3, d4, parseC_enc, parseC_enc, natVal_enc', pBits_enc, hw, natVal_enc']

theorem q1_poly : Poly q1 := pLen_c Poly.identity
theorem q2_poly : Poly q2 := by
  unfold q2; exact add_c q1_poly (Poly.comp Poly.snd (Poly.comp parseC_poly (drop_c Poly.identity q1_poly)))
theorem q3_poly : Poly q3 := by
  unfold q3; exact add_c q2_poly (Poly.comp Poly.snd (Poly.comp parseC_poly (drop_c Poly.identity q2_poly)))
theorem q4_poly : Poly q4 := by
  unfold q4; exact add_c q3_poly (pLen_c (drop_c Poly.identity q3_poly))

attribute [irreducible] q1 q2 q3 q4

set_option maxHeartbeats 1000000 in
theorem parseI_poly : Poly parseI := by
  unfold parseI
  exact Poly.pair (natVal_c Poly.identity)
    (Poly.pair (Poly.comp Poly.fst (Poly.comp parseC_poly (drop_c Poly.identity q1_poly)))
      (Poly.pair (Poly.comp Poly.fst (Poly.comp parseC_poly (drop_c Poly.identity q2_poly)))
        (Poly.pair (natVal_c (drop_c Poly.identity q3_poly)) (pBits_c (drop_c Poly.identity q4_poly)))))

end PPADSIS.SubexpSIS.Parse

end


/-! ## Part: Solutions.C3_vertex -/
section

/-! # Bit encoding of line vertices -/

namespace PPADSIS.SubexpSIS.Parse
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Pebble

/-! ### Big-endian bits -/

theorem valBE_cons (b : Bool) (l : List Bool) : valBE (b :: l) = (if b then 1 else 0) * 2 ^ l.length + valBE l := by
  have key : ∀ (l : List Bool) (c : ℕ), l.foldl (fun acc b => 2 * acc + if b then 1 else 0) c =
      c * 2 ^ l.length + l.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0 := by
    intro l; induction l with
    | nil => intro c; simp
    | cons x l ih => intro c; simp only [List.foldl_cons]; rw [ih, ih (2 * 0 + _)]; split_ifs <;> simp [pow_succ] <;> ring
  unfold valBE; simp only [List.foldl_cons]; rw [key]; simp

theorem valBE_bitsBE : ∀ (w a : ℕ), valBE (bitsBE w a) = a % 2 ^ w
  | 0, a => by simp [bitsBE, valBE, Nat.mod_one]
  | w + 1, a => by
    rw [bitsBE, valBE_cons, valBE_bitsBE w a, length_bitsBE, Nat.pow_succ, Nat.mod_mul]
    have : a / 2 ^ w % 2 < 2 := Nat.mod_lt _ (by norm_num)
    by_cases h : a / 2 ^ w % 2 = 1
    · simp [h]; ring
    · have h0 : a / 2 ^ w % 2 = 0 := by omega
      simp [h, h0]
where length_bitsBE : ∀ w a, (bitsBE w a).length = w
  | 0, _ => rfl
  | w + 1, a => by simp [bitsBE, length_bitsBE w a]

theorem bitsBE_len (w a : ℕ) : (bitsBE w a).length = w := valBE_bitsBE.length_bitsBE w a

theorem bitsBE_eq : ∀ (w a : ℕ), bitsBE w a = (List.range w).reverse.map (fun t => (Nat.bits a)[t]?.getD false)
  | 0, a => rfl
  | w + 1, a => by
    rw [bitsBE, bitsBE_eq w a, List.range_succ, List.reverse_append, List.map_append]
    simp only [List.reverse_singleton, List.map_cons, List.map_nil, List.singleton_append]
    congr 1
    rw [← Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_inth, List.getI_eq_getElem?_getD]; rfl

/-! ### The layout -/

def wC (n : ℕ) : ℕ := 2 * n + 2
def wS (n : ℕ) : ℕ := 2 * n + 1
def nS (n : ℕ) : ℕ := 2 * n + 3
/-- Length of a vertex code. -/
def vLen (n : ℕ) : ℕ := wC n + nS n * wS n

abbrev V := Vtx (List Bool)

def slotEnc (n : ℕ) (y : V) (j : ℕ) : List Bool :=
  if j < y.2.length then true :: ((y.2.getD j ([], 0)).1 ++ bitsBE n (y.2.getD j ([], 0)).2)
  else List.replicate (wS n) false

def encV (n : ℕ) (y : V) : List Bool := bitsBE (wC n) y.1 ++ (List.range (nS n)).flatMap (slotEnc n y)

def slotAt (n : ℕ) (z : List Bool) (j : ℕ) : List Bool := (z.drop (wC n + j * wS n)).take (wS n)

def decV (n : ℕ) (z : List Bool) : V :=
  (valBE (z.take (wC n)),
    ((List.range (nS n)).filter (fun j => (slotAt n z j).head?.getD false)).map
      (fun j => ((slotAt n z j).tail.take n, valBE ((slotAt n z j).tail.drop n))))

/-- `y` fits the layout. -/
def Rep (n : ℕ) (y : V) : Prop :=
  y.1 < 2 ^ wC n ∧ y.2.length ≤ nS n ∧ ∀ p ∈ y.2, p.1.length = n ∧ p.2 < 2 ^ n

theorem slotEnc_len (n : ℕ) (y : V) (hy : Rep n y) (j : ℕ) : (slotEnc n y j).length = wS n := by
  unfold slotEnc
  split_ifs with h
  · have hm : y.2.getD j ([], 0) ∈ y.2 := by rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
    have hl := (hy.2.2 _ hm).1
    simp only [List.length_cons, List.length_append, hl, bitsBE_len, wS]; ring
  · simp

theorem drop_app_len {β : Type} {A R : List β} {k : ℕ} (h : A.length = k) (i : ℕ) :
    (A ++ R).drop (k + i) = R.drop i := by subst h; simp [List.drop_append]
theorem take_app_len {β : Type} {A R : List β} {k : ℕ} (h : A.length = k) : (A ++ R).take k = A := by
  subst h; exact List.take_left

theorem block_get {β : Type} (B : ℕ) : ∀ (bs : List (List β)), (∀ b ∈ bs, b.length = B) →
    ∀ j (hj : j < bs.length), (bs.flatten.drop (j * B)).take B = bs[j]
  | [], _, j, hj => by simp at hj
  | b :: bs, hb, j, hj => by
    have hb0 := hb b (by simp)
    cases j with
    | zero => simp [← hb0]
    | succ j =>
      have ih := block_get B bs (fun b' h' => hb b' (by simp [h'])) j (by simpa using hj)
      rw [List.flatten_cons, show (j + 1) * B = b.length + j * B by rw [hb0]; ring, ← List.drop_drop,
        List.drop_left]
      simpa using ih

theorem encV_len (n : ℕ) (y : V) (hy : Rep n y) : (encV n y).length = vLen n := by
  unfold encV vLen
  rw [List.length_append, bitsBE_len, List.length_flatMap]
  rw [List.map_congr_left (fun j _ => slotEnc_len n y hy j)]
  simp [List.sum_replicate]

theorem slotAt_enc (n : ℕ) (y : V) (hy : Rep n y) (j : ℕ) (hj : j < nS n) :
    slotAt n (encV n y) j = slotEnc n y j := by
  unfold slotAt encV
  rw [drop_app_len (bitsBE_len _ _), List.flatMap_def]
  have := block_get (wS n) ((List.range (nS n)).map (slotEnc n y))
    (by intro b hb; simp only [List.mem_map] at hb; obtain ⟨j, -, rfl⟩ := hb; exact slotEnc_len n y hy j)
    j (by simpa using hj)
  rw [this]; simp

theorem range_filter_lt : ∀ (K a : ℕ), a ≤ K → (List.range K).filter (fun j => decide (j < a)) = List.range a
  | 0, a, h => by simp at h; subst h; simp
  | K + 1, a, h => by
    rw [List.range_succ, List.filter_append]
    rcases Nat.lt_or_ge K a with hK | hK
    · have ha : a = K + 1 := by omega
      subst ha
      rw [List.filter_eq_self.2 (by intro x hx; simp at hx; simp; omega)]
      simp [List.range_succ]
    · rw [range_filter_lt K a hK]; simp; omega

theorem decV_enc (n : ℕ) (y : V) (hy : Rep n y) : decV n (encV n y) = y := by
  obtain ⟨y1, ps⟩ := y
  obtain ⟨h1, h2, h3⟩ := hy
  have hy : Rep n (y1, ps) := ⟨h1, h2, h3⟩
  simp only at h1 h2 h3
  unfold decV
  have hc : (encV n (y1, ps)).take (wC n) = bitsBE (wC n) y1 := by
    unfold encV; rw [take_app_len (bitsBE_len _ _)]
  have hfilt : (List.range (nS n)).filter (fun j => (slotAt n (encV n (y1, ps)) j).head?.getD false) =
      List.range ps.length := by
    rw [← range_filter_lt (nS n) ps.length h2]
    apply List.filter_congr; intro j hj
    rw [slotAt_enc n _ hy j (List.mem_range.1 hj)]
    unfold slotEnc; split_ifs with h
    · simp [h]
    · simp only [wS, List.replicate_succ, List.head?_cons, Option.getD_some]; simp [h]
  rw [hc, valBE_bitsBE, Nat.mod_eq_of_lt h1, hfilt]
  congr 1
  apply List.ext_getElem (by simp)
  intro j hj _
  simp only [List.length_map, List.length_range] at hj
  simp only [List.getElem_map, List.getElem_range]
  rw [slotAt_enc n _ hy j (by omega)]
  unfold slotEnc
  rw [if_pos (by simpa using hj)]
  have hgd : ps.getD j ([], 0) = ps[j] := by simp [List.getD_eq_getElem?_getD, hj]
  simp only [hgd, List.tail_cons]
  have hl := (h3 ps[j] (List.getElem_mem hj)).1
  have hi := (h3 ps[j] (List.getElem_mem hj)).2
  rw [take_app_len hl, show n = ps[j].1.length from hl.symm, List.drop_left, ← show n = ps[j].1.length from hl.symm,
    valBE_bitsBE, Nat.mod_eq_of_lt hi]


/-! ### Polynomial time of the vertex code (the width parameter is the length of a list) -/

theorem valBE_eq (l : List Bool) : valBE l = Word.value l.reverse := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    unfold valBE at *; rw [List.foldl_append, ih]; simp [Word.value_append]; cases b <;> simp; ring

theorem valBE_poly : Poly valBE := by
  rw [show valBE = fun l => Word.value l.reverse from funext valBE_eq]
  exact Poly.comp ⟨BooleanLists.valueProgram⟩ QMCNumericRuntime.parser_reverse_poly

section VP
variable {α : Type} [Coding α]

@[fun_prop] theorem valBE_c {l : α → List Bool} (hl : Poly l) : Poly (fun x => valBE (l x)) := Poly.comp valBE_poly hl

/-- A unary list of length `c₁ |u| + c₀`. -/
def uLin (c1 c0 : ℕ) (u : List Bool) : List Unit :=
  ((List.replicate c1 ()).flatMap (fun _ => u.map (fun _ => ()))) ++ List.replicate c0 ()

theorem uLin_len (c1 c0 : ℕ) (u : List Bool) : (uLin c1 c0 u).length = c1 * u.length + c0 := by
  simp [uLin, List.length_flatMap, List.sum_replicate]

theorem uLin_c (c1 c0 : ℕ) {u : α → List Bool} (hu : Poly u) : Poly (fun x => uLin c1 c0 (u x)) := by
  unfold uLin
  refine app_c ?_ (const_c _)
  refine Poly.list_flatMap (f := fun x (_ : Unit) => (u x).map (fun _ => ())) ?_ (const_c _)
  exact Poly.list_map (f := fun (_ : α × Unit) (_ : Bool) => ()) (const_c ()) (Poly.comp hu Poly.fst)

variable [Inhabited α]

/-- `List.range` of a linear function of a list length. -/
theorem rangeLin_c (c1 c0 : ℕ) {u : α → List Bool} (hu : Poly u) :
    Poly (fun x => List.range (c1 * (u x).length + c0)) := by
  have e : (fun x => List.range (c1 * (u x).length + c0)) = fun x => List.range (uLin c1 c0 (u x)).length := by
    funext x; rw [uLin_len]
  rw [e]; exact range_c (uLin_c c1 c0 hu)

theorem bitsBE_c (c1 c0 : ℕ) {u : α → List Bool} {a : α → ℕ} (hu : Poly u) (ha : Poly a) :
    Poly (fun x => bitsBE (c1 * (u x).length + c0) (a x)) := by
  have e : (fun x => bitsBE (c1 * (u x).length + c0) (a x)) =
      fun x => (List.range (c1 * (u x).length + c0)).reverse.map (fun t => (Nat.bits (a x))[t]?.getD false) := by
    funext x; rw [bitsBE_eq]
  rw [e]
  refine Poly.list_map (f := fun x (t : ℕ) => (Nat.bits (a x))[t]?.getD false) ?_
    (Poly.comp QMCNumericRuntime.parser_reverse_poly (rangeLin_c c1 c0 hu))
  exact Poly.list_getD_comp false (Poly.comp bits_poly (Poly.comp ha Poly.fst)) Poly.snd

theorem bitsBE1_c {u : α → List Bool} {a : α → ℕ} (hu : Poly u) (ha : Poly a) :
    Poly (fun x => bitsBE (u x).length (a x)) := by simpa using bitsBE_c 1 0 hu ha

theorem rep_c (c1 c0 : ℕ) (b : Bool) {u : α → List Bool} (hu : Poly u) :
    Poly (fun x => List.replicate (c1 * (u x).length + c0) b) := by
  have e : (fun x => List.replicate (c1 * (u x).length + c0) b) = fun x => (uLin c1 c0 (u x)).map (fun _ => b) := by
    funext x; rw [List.map_const', uLin_len]
  rw [e]
  exact Poly.list_map (f := fun (_ : α) (_ : Unit) => b) (const_c b) (uLin_c c1 c0 hu)

theorem encV_c {u : α → List Bool} {y : α → V} (hu : Poly u) (hy : Poly y) :
    Poly (fun x => encV (u x).length (y x)) := by
  unfold encV wC nS slotEnc wS
  refine app_c (bitsBE_c 2 2 hu (Poly.comp Poly.fst hy)) ?_
  refine Poly.list_flatMap (f := fun x j => if j < (y x).2.length then true :: (((y x).2.getD j ([], 0)).1 ++
      bitsBE (u x).length ((y x).2.getD j ([], 0)).2) else List.replicate (2 * (u x).length + 1) false) ?_
    (rangeLin_c 2 3 hu)
  have hg : Poly (fun p : α × ℕ => (y p.1).2.getD p.2 ([], 0)) := by
    have : (fun p : α × ℕ => (y p.1).2.getD p.2 ([], 0)) = fun p => (y p.1).2[p.2]?.getD ([], 0) := by
      funext p; rw [List.getD_eq_getElem?_getD]
    rw [this]; exact Poly.list_getD_comp _ (Poly.comp Poly.snd (Poly.comp hy Poly.fst)) Poly.snd
  have hb : Poly (fun p : α × ℕ => bitsBE (u p.1).length ((y p.1).2.getD p.2 ([], 0)).2) :=
    bitsBE1_c (Poly.comp hu Poly.fst) (Poly.comp Poly.snd hg)
  have hr : Poly (fun p : α × ℕ => List.replicate (2 * (u p.1).length + 1) false) := rep_c 2 1 false (Poly.comp hu Poly.fst)
  have : (fun p : α × ℕ => if p.2 < (y p.1).2.length then true :: (((y p.1).2.getD p.2 ([], 0)).1 ++
      bitsBE (u p.1).length ((y p.1).2.getD p.2 ([], 0)).2) else List.replicate (2 * (u p.1).length + 1) false) =
      fun p => if decide (p.2 < (y p.1).2.length) then true :: (((y p.1).2.getD p.2 ([], 0)).1 ++
      bitsBE (u p.1).length ((y p.1).2.getD p.2 ([], 0)).2) else List.replicate (2 * (u p.1).length + 1) false := by
    funext p; simp
  rw [this]
  refine Poly.ite (by fun_prop) (cons_c (const_c true) (app_c (Poly.comp Poly.fst hg) hb)) hr

theorem slotAt_c {u : α → List Bool} {z : α → List Bool} {k : α → ℕ} (hu : Poly u) (hz : Poly z) (hk : Poly k) :
    Poly (fun x => slotAt (u x).length (z x) (k x)) := by
  unfold slotAt wC wS
  have hn : Poly (fun x => (u x).length) := len_c hu
  exact take_c (drop_c hz (add_c (add_c (mul_c (const_c 2) hn) (const_c 2)) (mul_c hk (add_c (mul_c (const_c 2) hn) (const_c 1)))))
    (add_c (mul_c (const_c 2) hn) (const_c 1))

theorem decV_c {u : α → List Bool} {z : α → List Bool} (hu : Poly u) (hz : Poly z) :
    Poly (fun x => decV (u x).length (z x)) := by
  unfold decV
  have hn : Poly (fun x => (u x).length) := len_c hu
  refine Poly.pair (valBE_c (take_c hz (by unfold wC; exact add_c (mul_c (const_c 2) hn) (const_c 2)))) ?_
  have hs : Poly (fun p : α × ℕ => slotAt (u p.1).length (z p.1) p.2) :=
    slotAt_c (Poly.comp hu Poly.fst) (Poly.comp hz Poly.fst) Poly.snd
  have hf : Poly (fun x => (List.range (nS (u x).length)).filter (fun j => (slotAt (u x).length (z x) j).head?.getD false)) := by
    refine Poly.list_filter (f := fun x j => (slotAt (u x).length (z x) j).head?.getD false) ?_ ?_
    · exact Poly.list_head_comp false hs
    · unfold nS; exact rangeLin_c 2 3 hu
  refine Poly.list_map (f := fun x j => ((slotAt (u x).length (z x) j).tail.take (u x).length,
    valBE ((slotAt (u x).length (z x) j).tail.drop (u x).length))) ?_ hf
  have ht : Poly (fun p : α × ℕ => (slotAt (u p.1).length (z p.1) p.2).tail) := tail_c hs
  have hn' : Poly (fun p : α × ℕ => (u p.1).length) := len_c (Poly.comp hu Poly.fst)
  exact Poly.pair (take_c ht hn') (valBE_c (drop_c ht hn'))

end VP
end PPADSIS.SubexpSIS.Parse

end


/-! ## Part: Solutions.C3_line -/
section

/-! # The Bennett line, computably -/

namespace PPADSIS.SubexpSIS.Line
open PPADSIS.SubexpSIS.Pebble PPADSIS.SubexpSIS.Parse

/-! ### Sorting a configuration -/

def ins (x : ℕ) (l : List ℕ) : List ℕ := l.filter (fun y => decide (y < x)) ++ x :: l.filter (fun y => decide (x < y))
def srt (c : List ℕ) : List ℕ := c.foldl (fun l x => ins x l) []

theorem ins_spec (x : ℕ) (l : List ℕ) (h : l.Pairwise (· < ·)) :
    (ins x l).Pairwise (· < ·) ∧ ∀ y, y ∈ ins x l ↔ y = x ∨ y ∈ l := by
  unfold ins
  refine ⟨?_, fun y => ?_⟩
  · rw [List.pairwise_append, List.pairwise_cons]
    refine ⟨h.filter _, ⟨fun a ha => by simp at ha; exact ha.2, h.filter _⟩, fun a ha b hb => ?_⟩
    simp only [List.mem_filter, decide_eq_true_eq] at ha
    simp only [List.mem_cons, List.mem_filter, decide_eq_true_eq] at hb
    rcases hb with rfl | hb
    · exact ha.2
    · exact ha.2.trans hb.2
  · simp only [List.mem_append, List.mem_cons, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro (h | h | h) <;> tauto
    · rintro (h | h)
      · tauto
      · rcases lt_trichotomy y x with hy | hy | hy <;> tauto

theorem srt_spec (c : List ℕ) : (srt c).Pairwise (· < ·) ∧ ∀ y, y ∈ srt c ↔ y ∈ c := by
  have key : ∀ (c : List ℕ) (l : List ℕ), l.Pairwise (· < ·) →
      (c.foldl (fun l x => ins x l) l).Pairwise (· < ·) ∧
        ∀ y, y ∈ c.foldl (fun l x => ins x l) l ↔ y ∈ c ∨ y ∈ l := by
    intro c
    induction c with
    | nil => intro l h; simpa using h
    | cons x c ih =>
      intro l h
      obtain ⟨h1, h2⟩ := ins_spec x l h
      obtain ⟨h3, h4⟩ := ih (ins x l) h1
      refine ⟨h3, fun y => ?_⟩
      simp only [List.foldl_cons, h4, h2, List.mem_cons]; tauto
  obtain ⟨h1, h2⟩ := key c [] List.Pairwise.nil
  unfold srt; exact ⟨h1, fun y => by simpa using h2 y⟩

theorem sort_eq_srt (c : List ℕ) : (c.toFinset).sort (· ≤ ·) = srt c := by
  obtain ⟨h1, h2⟩ := srt_spec c
  have hn : (srt c).Nodup := h1.imp ne_of_lt
  have ht : (srt c).toFinset = c.toFinset := by ext y; simp [h2]
  rw [← ht]
  exact (List.toFinset_sort (r := (· ≤ ·)) hn).2 (h1.imp le_of_lt)

/-- The sorted index set of step `k`. -/
def sI (L k : ℕ) : List ℕ := srt (cfgIt L k)

theorem I_eq {X : Type} (S : X → X) (V : X → ℕ → Bool) (v0 : X) (L k : ℕ) :
    (bennett S V v0 L).I k = (cfgIt L k).toFinset := by
  rw [cfgIt_eq]; exact (bennett_I S V v0 L k).1

theorem sort_I {X : Type} (S : X → X) (V : X → ℕ → Bool) (v0 : X) (L k : ℕ) :
    ((bennett S V v0 L).I k).sort (· ≤ ·) = sI L k := by
  rw [I_eq, sort_eq_srt]; rfl

/-! ### The number of steps -/

def tern (n : ℕ) : ℕ := (Nat.bits n).foldr (fun b acc => (if b then 1 else 0) + 3 * acc) 0

theorem tern_bit (b : Bool) (n : ℕ) : tern (Nat.bit b n) = (if b then 1 else 0) + 3 * tern n := by
  by_cases h : n = 0 → b = true
  · unfold tern; rw [Nat.bits_append_bit n b h]; rfl
  · push Not at h; obtain ⟨rfl, hb⟩ := h; simp at hb; subst hb; simp [tern]

theorem tern_pow_add : ∀ (d r : ℕ), r < 2 ^ d → tern (2 ^ d + r) = 3 ^ d + tern r
  | 0, r, h => by
    have : r = 0 := by simpa using h
    subst this; simp [tern]
  | d + 1, r, h => by
    have e1 : 2 ^ (d + 1) + r = Nat.bit (decide (r % 2 = 1)) (2 ^ d + r / 2) := by
      rw [Nat.bit_val]; rcases Nat.mod_two_eq_zero_or_one r with h' | h' <;> simp [h', pow_succ] <;> omega
    have e2 : r = Nat.bit (decide (r % 2 = 1)) (r / 2) := by
      rw [Nat.bit_val]; rcases Nat.mod_two_eq_zero_or_one r with h' | h' <;> simp [h'] <;> omega
    rw [e1, tern_bit, tern_pow_add d (r / 2) (by rw [pow_succ] at h; omega)]
    conv_rhs => rw [e2, tern_bit]
    ring

theorem sched_len : ∀ (L a : ℕ), (sched a L).length = tern L := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro a
  by_cases hL : L = 0
  · subst hL; rw [sched]; simp [tern]
  rw [sched, dif_neg hL, List.length_append, length_up, ih _ (by
    have := Nat.pow_log_le_self 2 hL; have := Nat.one_le_two_pow (n := Nat.log 2 L); omega)]
  have h1 := Nat.pow_log_le_self 2 hL
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) L
  have := tern_pow_add (Nat.log 2 L) (L - 2 ^ Nat.log 2 L) (by rw [pow_succ] at h2; omega)
  rw [show 2 ^ Nat.log 2 L + (L - 2 ^ Nat.log 2 L) = L by omega] at this
  rw [this]

theorem T_eq {X : Type} (S : X → X) (V : X → ℕ → Bool) (v0 : X) (L : ℕ) :
    (bennett S V v0 L).T = tern L + 1 := by
  simp only [bennett]; rw [sched_len]


/-! ### Computable successor, predecessor and meter -/

def memB (x : ℕ) (l : List ℕ) : Bool := !(l.filter (fun y => decide (y = x))).isEmpty
def eqN (a b : List ℕ) : Bool :=
  decide (a.length = b.length) && ((a.zip b).filter (fun p => !decide (p.1 = p.2))).isEmpty

section M
variable (Sf : List Bool → List Bool) (Vf : List Bool → ℕ → Bool) (v0 : List Bool) (L : ℕ)

def allV (c : List (List Bool × ℕ)) : Bool := (c.filter (fun p => !Vf p.1 p.2)).isEmpty
def validC (y : V) : Bool := decide (y.1 ≤ tern L + 1) && eqN (y.2.map Prod.snd) (sI L y.1) && allV Vf y.2
def lookC (c : List (List Bool × ℕ)) (i : ℕ) : List Bool :=
  ((c.filter (fun p => decide (p.2 = i))).map Prod.fst).head?.getD v0
def transC (A B : List ℕ) (c : List (List Bool × ℕ)) : List (List Bool × ℕ) :=
  B.map (fun i => (if memB i A then lookC v0 c i else Sf (lookC v0 c (i - 1)), i))
def succC (y : V) : V :=
  if validC Vf L y && decide (y.1 < tern L + 1) then (y.1 + 1, transC Sf v0 (cfgIt L y.1) (sI L (y.1 + 1)) y.2) else y
def predC (y : V) : V :=
  if validC Vf L y && decide (0 < y.1) then (y.1 - 1, transC Sf v0 (cfgIt L y.1) (sI L (y.1 - 1)) y.2) else y
def meterC (y : V) : ℕ := if validC Vf L y then y.1 + 1 else 0

end M

theorem memB_iff (x : ℕ) (l : List ℕ) : memB x l = true ↔ x ∈ l := by
  unfold memB; simp [List.isEmpty_iff, List.filter_eq_nil_iff]

theorem eqN_iff (a b : List ℕ) : eqN a b = true ↔ a = b := by
  unfold eqN
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, List.filter_eq_nil_iff, Bool.not_eq_true',
    decide_eq_false_iff_not, not_not]
  constructor
  · rintro ⟨hl, hz⟩
    apply List.ext_getElem hl
    intro i h1 h2
    exact hz (a[i], b[i]) (by rw [List.mem_iff_getElem]; exact ⟨i, by simp [h1, h2], by simp⟩)
  · rintro rfl
    refine ⟨rfl, fun p hp => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    simp

theorem lookC_eq (v0 : List Bool) (c : List (List Bool × ℕ)) (i : ℕ) : lookC v0 c i = lookup v0 c i := by
  unfold lookC lookup
  rw [← List.head?_filter, List.head?_map]

section C
variable (Sf : List Bool → List Bool) (Vf : List Bool → ℕ → Bool) (v0 : List Bool) (L : ℕ)

theorem validC_iff (y : V) : validC Vf L y = true ↔ (bennett Sf Vf v0 L).Valid y := by
  unfold validC allV Data.Valid
  rw [T_eq, sort_I]
  simp only [Bool.and_eq_true, decide_eq_true_eq, eqN_iff, List.isEmpty_iff, List.filter_eq_nil_iff,
    Bool.not_eq_true', Bool.not_eq_false]
  simp only [bennett]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, fun p hp => by simpa using h3 p hp⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, fun p hp => by simpa using h3 p hp⟩

theorem transC_eq (k k' : ℕ) (c : List (List Bool × ℕ)) :
    transC Sf v0 (cfgIt L k) (sI L k') c = Pebble.trans Sf v0 ((bennett Sf Vf v0 L).I k) ((bennett Sf Vf v0 L).I k') c := by
  unfold transC Pebble.trans
  rw [sort_I]
  apply List.map_congr_left
  intro i _
  rw [I_eq Sf Vf v0 L k]
  simp only [lookC_eq]
  congr 1
  by_cases h : i ∈ cfgIt L k
  · rw [if_pos ((memB_iff _ _).2 h), if_pos (List.mem_toFinset.2 h)]
  · rw [if_neg (fun h' => h ((memB_iff _ _).1 h')), if_neg (fun h' => h (List.mem_toFinset.1 h'))]

theorem succC_eq (y : V) : succC Sf Vf v0 L y = (bennett Sf Vf v0 L).succ y := by
  unfold succC Data.succ
  have hv := validC_iff Sf Vf v0 L y
  have hT := T_eq Sf Vf v0 L
  by_cases h : (bennett Sf Vf v0 L).Valid y ∧ y.1 < (bennett Sf Vf v0 L).T
  · rw [if_pos h, if_pos (by simp [hv.2 h.1, ← hT, h.2]), transC_eq Sf Vf]; rfl
  · rw [if_neg h, if_neg]
    intro h'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    exact h ⟨hv.1 h'.1, hT ▸ h'.2⟩

theorem predC_eq (y : V) : predC Sf Vf v0 L y = (bennett Sf Vf v0 L).pred y := by
  unfold predC Data.pred
  have hv := validC_iff Sf Vf v0 L y
  by_cases h : (bennett Sf Vf v0 L).Valid y ∧ 0 < y.1
  · rw [if_pos h, if_pos (by simp [hv.2 h.1, h.2]), transC_eq Sf Vf]; rfl
  · rw [if_neg h, if_neg]
    intro h'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    exact h ⟨hv.1 h'.1, h'.2⟩

theorem meterC_eq (y : V) : meterC Vf L y = (bennett Sf Vf v0 L).meter y := by
  unfold meterC Data.meter
  have hv := validC_iff Sf Vf v0 L y
  by_cases h : (bennett Sf Vf v0 L).Valid y
  · rw [if_pos h, if_pos (hv.2 h)]
  · rw [if_neg h, if_neg (fun h' => h (hv.1 h'))]

end C
end PPADSIS.SubexpSIS.Line

end


/-! ## Part: Solutions.C3_linepoly -/
section

/-! # The computable line maps are polynomial-time -/

namespace PPADSIS.SubexpSIS.Line
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic
open PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Pebble PPADSIS.SubexpSIS.Parse

/-! ### Sorting -/

theorem srt_fold (pre : List ℕ) : (pre.foldl (fun l x => ins x l) []).Pairwise (· < ·) ∧
    ∀ y ∈ pre.foldl (fun l x => ins x l) [], y ∈ pre := by
  have := srt_spec pre
  exact ⟨this.1, fun y hy => (this.2 y).1 hy⟩

theorem enc_mem_le {β : Type} [Coding β] {l : List β} {x : β} (h : x ∈ l) : (enc x).length ≤ (enc l).length := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    show _ ≤ (encodeList enc (y :: l)).length
    rw [EncodedList.cons_length]; change _ ≤ _ + (enc l).length
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem ins_poly : Poly (fun p : List ℕ × (List ℕ × ℕ) => ins p.2.2 p.2.1) := by
  unfold ins
  refine app_c ?_ (cons_c (by fun_prop) ?_)
  · exact Poly.list_filter (f := fun (p : List ℕ × (List ℕ × ℕ)) (y : ℕ) => decide (y < p.2.2)) (by fun_prop) (by fun_prop)
  · exact Poly.list_filter (f := fun (p : List ℕ × (List ℕ × ℕ)) (y : ℕ) => decide (p.2.2 < y)) (by fun_prop) (by fun_prop)

theorem srt_poly : Poly srt := by
  unfold srt
  refine FptBridge.poly_foldl (op := fun (_ : List ℕ) l x => ins x l) ins_poly Poly.identity (const_c [])
    (2 * Polynomial.X ^ 2 + Polynomial.X) ?_
  intro c pre suf hps
  obtain ⟨h1, h2⟩ := srt_fold pre
  set s := pre.foldl (fun l x => ins x l) []
  have hsub : ∀ y ∈ s, y ∈ c := fun y hy => by have := h2 y hy; rw [show c = pre ++ suf from hps]; simp [this]
  have hn : s.Nodup := h1.imp ne_of_lt
  have hlen : s.length ≤ c.length := by
    rw [← List.toFinset_card_of_nodup hn]
    exact (Finset.card_le_card (fun y hy => List.mem_toFinset.2 (hsub y (List.mem_toFinset.1 hy)))).trans
      (List.toFinset_card_le c)
  have hel : ∀ y ∈ s, (enc y).length ≤ (enc c).length := fun y hy => enc_mem_le (hsub y hy)
  have hb := Pebble.enc_list_le Nat.bits s (enc c).length hel
  have hc := len_le_enc c
  change (encodeList Nat.bits s).length ≤ _
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
  have : s.length * (2 * (enc c).length + 1) ≤ (enc c).length * (2 * (enc c).length + 1) :=
    Nat.mul_le_mul_right _ (hlen.trans hc)
  nlinarith

/-! ### The step count -/

theorem tern_eq (n : ℕ) : tern n = (Nat.bits n).reverse.foldl (fun acc b => (if b then 1 else 0) + 3 * acc) 0 := by
  unfold tern; rw [List.foldl_reverse]

theorem tern_poly : Poly tern := by
  rw [show tern = fun n => (Nat.bits n).reverse.foldl (fun acc b => (if b then 1 else 0) + 3 * acc) 0 from funext tern_eq]
  refine FptBridge.poly_foldl_grow (op := fun (_ : ℕ) (acc : ℕ) (b : Bool) => (if b then 1 else 0) + 3 * acc)
    (by fun_prop) (Poly.comp QMCNumericRuntime.parser_reverse_poly bits_poly) (const_c 0) 0 (Polynomial.C 3) ?_
  intro a g b
  change (Nat.bits _).length ≤ (Nat.bits g).length + 0 * _ + Polynomial.eval _ (Polynomial.C 3)
  rw [Pebble.bits_len, Pebble.bits_len, Polynomial.eval_C, Nat.zero_mul, Nat.add_zero, Nat.size_le]
  have := Nat.lt_size_self g
  calc (if b then 1 else 0) + 3 * g < 8 * 2 ^ Nat.size g := by split_ifs <;> omega
    _ = 2 ^ (Nat.size g + 3) := by ring

/-! ### Building blocks -/

attribute [local irreducible] cfgIt srt tern evalR

section B
variable {α : Type} [Coding α] [Inhabited α]

theorem memB_c {x : α → ℕ} {l : α → List ℕ} (hx : Poly x) (hl : Poly l) : Poly (fun a => memB (x a) (l a)) := by
  unfold memB
  exact Poly.comp Poly.bool_not (Poly.comp Poly.list_empty
    (Poly.list_filter (f := fun a (y : ℕ) => decide (y = x a)) (by fun_prop) hl))

theorem eqN_c {u v : α → List ℕ} (hu : Poly u) (hv : Poly v) : Poly (fun a => eqN (u a) (v a)) := by
  unfold eqN
  refine Poly.comp Poly.bool_and (Poly.pair (Poly.nat_eq_comp (len_c hu) (len_c hv)) ?_)
  exact Poly.comp Poly.list_empty (Poly.list_filter (f := fun (_ : α) (p : ℕ × ℕ) => !decide (p.1 = p.2)) (by fun_prop)
    (Poly.comp Poly.list_zip (Poly.pair hu hv)))

theorem cfgIt_c {L k : α → ℕ} (hL : Poly L) (hk : Poly k) : Poly (fun a => cfgIt (L a) (k a)) :=
  Poly.comp (f := fun x : ℕ × ℕ => cfgIt x.1 x.2) cfgIt_poly (Poly.pair hL hk)

theorem sI_c {L k : α → ℕ} (hL : Poly L) (hk : Poly k) : Poly (fun a => sI (L a) (k a)) := by
  unfold sI; exact Poly.comp srt_poly (cfgIt_c hL hk)

theorem tern_c {L : α → ℕ} (hL : Poly L) : Poly (fun a => tern (L a)) := Poly.comp tern_poly hL

theorem evalR_c {c : α → CR} {x : α → List Bool} (hc : Poly c) (hx : Poly x) : Poly (fun a => evalR (c a) (x a)) :=
  Poly.comp (f := fun a : CR × List Bool => evalR a.1 a.2) evalR_poly (Poly.pair hc hx)

theorem lookC_c {v0 : α → List Bool} {c : α → List (List Bool × ℕ)} {i : α → ℕ} (hv : Poly v0) (hc : Poly c)
    (hi : Poly i) : Poly (fun a => lookC (v0 a) (c a) (i a)) := by
  unfold lookC
  have hf : Poly (fun a => (c a).filter (fun p => decide (p.2 = i a))) :=
    Poly.list_filter (f := fun a (p : List Bool × ℕ) => decide (p.2 = i a)) (by fun_prop) hc
  have hm : Poly (fun a => ((c a).filter (fun p => decide (p.2 = i a))).map Prod.fst) :=
    Poly.list_map (f := fun (_ : α) (p : List Bool × ℕ) => p.1) (by fun_prop) hf
  -- `head?.getD d` with a varying default
  have e : (fun a => (((c a).filter (fun p => decide (p.2 = i a))).map Prod.fst).head?.getD (v0 a)) =
      fun a => if (((c a).filter (fun p => decide (p.2 = i a))).map Prod.fst).isEmpty then v0 a
        else (((c a).filter (fun p => decide (p.2 = i a))).map Prod.fst).head?.getD [] := by
    funext a; cases ((c a).filter (fun p => decide (p.2 = i a))).map Prod.fst <;> simp
  rw [e]
  exact Poly.ite (Poly.comp Poly.list_empty hm) hv (Poly.list_head_comp [] hm)

/-- The verifier of a parsed instance: `V(v, i) = 1` with `i` written in `|v0|` bits. -/
def acc1 (o : List Bool) : Bool := decide (o.length = 1) && o.head?.getD false
def vF (ir : IR) (v : List Bool) (i : ℕ) : Bool := acc1 (evalR ir.2.2.1 (v ++ bitsBE ir.2.2.2.2.length i))

theorem acc1_iff (o : List Bool) : acc1 o = true ↔ o = [true] := by
  unfold acc1
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    match o, h1 with
    | [b], _ => simp at h2; simp [h2]
  · rintro rfl; rfl

theorem vF_c {ir : α → IR} {v : α → List Bool} {i : α → ℕ} (hir : Poly ir) (hv : Poly v) (hi : Poly i) :
    Poly (fun a => vF (ir a) (v a) (i a)) := by
  unfold vF acc1
  have ho : Poly (fun a => evalR (ir a).2.2.1 (v a ++ bitsBE (ir a).2.2.2.2.length (i a))) :=
    evalR_c (by fun_prop) (app_c hv (bitsBE1_c (by fun_prop) hi))
  exact Poly.comp Poly.bool_and (Poly.pair (Poly.nat_eq_comp (len_c ho) (const_c 1)) (Poly.list_head_comp false ho))

end B


/-! ### The maps of a parsed instance -/

def sF (ir : IR) : List Bool → List Bool := evalR ir.2.1
def succP (a : IR × V) : V := succC (sF a.1) (vF a.1) a.1.2.2.2.2 a.1.2.2.2.1 a.2
def predP (a : IR × V) : V := predC (sF a.1) (vF a.1) a.1.2.2.2.2 a.1.2.2.2.1 a.2
def meterP (a : IR × V) : ℕ := meterC (vF a.1) a.1.2.2.2.1 a.2

section Q
variable {α : Type} [Coding α] [Inhabited α]

theorem allV_c {ir : α → IR} {c : α → List (List Bool × ℕ)} (hir : Poly ir) (hc : Poly c) :
    Poly (fun a => allV (vF (ir a)) (c a)) := by
  unfold allV
  refine Poly.comp Poly.list_empty (Poly.list_filter (f := fun a (p : List Bool × ℕ) => !vF (ir a) p.1 p.2) ?_ hc)
  exact Poly.comp Poly.bool_not (vF_c (Poly.comp hir Poly.fst) (by fun_prop) (by fun_prop))

theorem validC_c {ir : α → IR} {y : α → V} (hir : Poly ir) (hy : Poly y) :
    Poly (fun a => validC (vF (ir a)) (ir a).2.2.2.1 (y a)) := by
  unfold validC
  have hL : Poly (fun a => (ir a).2.2.2.1) := by fun_prop
  have hk : Poly (fun a => (y a).1) := by fun_prop
  refine Poly.comp Poly.bool_and (Poly.pair (Poly.comp Poly.bool_and (Poly.pair ?_ ?_)) (allV_c hir (by fun_prop)))
  · exact Poly.nat_le_comp hk (add_c (tern_c hL) (const_c 1))
  · exact eqN_c (Poly.list_map (f := fun (_ : α) (p : List Bool × ℕ) => p.2) (by fun_prop) (by fun_prop)) (sI_c hL hk)

theorem transC_c {ir : α → IR} {A B : α → List ℕ} {c : α → List (List Bool × ℕ)} (hir : Poly ir) (hA : Poly A)
    (hB : Poly B) (hc : Poly c) :
    Poly (fun a => transC (sF (ir a)) (ir a).2.2.2.2 (A a) (B a) (c a)) := by
  unfold transC sF
  refine Poly.list_map (f := fun a (i : ℕ) => (if memB i (A a) then lookC (ir a).2.2.2.2 (c a) i
    else evalR (ir a).2.1 (lookC (ir a).2.2.2.2 (c a) (i - 1)), i)) ?_ hB
  have hv : Poly (fun p : α × ℕ => (ir p.1).2.2.2.2) := by fun_prop
  have hc' : Poly (fun p : α × ℕ => c p.1) := Poly.comp hc Poly.fst
  refine Poly.pair (Poly.ite (memB_c Poly.snd (Poly.comp hA Poly.fst)) (lookC_c hv hc' Poly.snd) ?_) Poly.snd
  exact evalR_c (by fun_prop) (lookC_c hv hc' (by fun_prop))

end Q

attribute [local irreducible] sI validC transC

theorem succP_poly : Poly succP := by
  unfold succP succC
  have hv := validC_c (Poly.fst (α := IR) (β := V)) Poly.snd
  have ht := transC_c (ir := fun a : IR × V => a.1) (A := fun a : IR × V => cfgIt a.1.2.2.2.1 a.2.1)
    (B := fun a : IR × V => sI a.1.2.2.2.1 (a.2.1 + 1)) (c := fun a : IR × V => a.2.2) Poly.fst
    (cfgIt_c (by fun_prop) (by fun_prop)) (sI_c (by fun_prop) (by fun_prop)) (by fun_prop)
  exact Poly.ite (Poly.comp Poly.bool_and (Poly.pair hv (Poly.nat_lt_comp (by fun_prop)
    (add_c (tern_c (by fun_prop)) (const_c 1))))) (Poly.pair (by fun_prop) ht) Poly.snd

theorem predP_poly : Poly predP := by
  unfold predP predC
  have hv := validC_c (Poly.fst (α := IR) (β := V)) Poly.snd
  have ht := transC_c (ir := fun a : IR × V => a.1) (A := fun a : IR × V => cfgIt a.1.2.2.2.1 a.2.1)
    (B := fun a : IR × V => sI a.1.2.2.2.1 (a.2.1 - 1)) (c := fun a : IR × V => a.2.2) Poly.fst
    (cfgIt_c (by fun_prop) (by fun_prop)) (sI_c (by fun_prop) (by fun_prop)) (by fun_prop)
  exact Poly.ite (Poly.comp Poly.bool_and (Poly.pair hv (Poly.nat_lt_comp (const_c 0) (by fun_prop))))
    (Poly.pair (by fun_prop) ht) Poly.snd

theorem meterP_poly : Poly meterP := by
  unfold meterP meterC
  exact Poly.ite (validC_c (Poly.fst (α := IR) (β := V)) Poly.snd) (by fun_prop) (const_c 0)

end PPADSIS.SubexpSIS.Line

end


/-! ## Part: Solutions.Sim_step -/
section

/-! # Clocked simulation of a `FinTM2` machine: the encoded step -/

namespace PPADSIS.SubexpSIS.Sim
open Turing CircuitLowerBound.Tab Classical PPADSIS.SubexpSIS.GC PPADSIS.SubexpSIS.Line

/-- Length-prefixed list. -/
def lp (l : List ℕ) : List ℕ := l.length :: l

theorem flat_lp_inj : ∀ (A B : List (List ℕ)), A.length = B.length → A.flatMap lp = B.flatMap lp → A = B
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: A, b :: B, h, he => by
    simp only [List.flatMap_cons, lp, List.cons_append, List.cons.injEq] at he
    obtain ⟨hl, he⟩ := he
    have := List.append_inj he hl
    rw [this.1, flat_lp_inj A B (by simpa using h) this.2]

theorem pref_ofFn {α : Type} : ∀ (D : ℕ) (l : List α), pref (List.ofFn fun j : Fin D => l[j.val]?) = l.take D
  | 0, l => by simp [pref]
  | D + 1, [] => by simp [List.ofFn_succ, pref]
  | D + 1, a :: l => by
    rw [List.ofFn_succ]
    simp only [Fin.val_zero, List.getElem?_cons_zero, Fin.val_succ, List.getElem?_cons_succ, pref, List.take_succ_cons]
    rw [pref_ofFn D l]

variable (N : TM2ComputableAux Bool Bool)

noncomputable def KL : List N.tm.K := Finset.univ.toList
noncomputable def SL (k : N.tm.K) : List (N.tm.Γ k) := (Finset.univ : Finset (Sym N k)).toList.map Subtype.val
noncomputable def HL : List (Option N.tm.Λ × N.tm.σ) := Finset.univ.toList

/-- The index of a symbol. -/
noncomputable def ix (k : N.tm.K) (a : N.tm.Γ k) : ℕ := (SL N k).idxOf a

/-- **The encoding of a configuration**: head index and the stacks as symbol indices. -/
noncomputable def encC (c : N.tm.Cfg) : ℕ × List (List ℕ) :=
  ((HL N).idxOf (c.l, c.var), (KL N).map (fun k => (c.stk k).map (ix N k)))

/-- The key of an encoded configuration: head index and length-prefixed tops. -/
def keyOf (D : ℕ) (E : ℕ × List (List ℕ)) : ℕ × List ℕ := (E.1, (E.2.map (List.take D)).flatMap lp)

/-- Cases with allowed symbols. -/
abbrev GCase : Type := Option N.tm.Λ × N.tm.σ × (∀ k : N.tm.K, Fin (dep N) → Option (Sym N k))

noncomputable instance : Fintype (GCase N) := inferInstance

def toCase (γ : GCase N) : Case N := (γ.1, γ.2.1, fun k j => (γ.2.2 k j).map Subtype.val)

noncomputable def keyCase (γ : GCase N) : ℕ × List ℕ :=
  ((HL N).idxOf (γ.1, γ.2.1),
    ((KL N).map (fun k => (pref (List.ofFn ((toCase N γ).2.2 k))).map (ix N k))).flatMap lp)

noncomputable def valCase (γ : GCase N) : ℕ × List (List ℕ) := encC N (nxt N (toCase N γ))

/-- **The transition table.** -/
noncomputable def tbl : List ((ℕ × List ℕ) × (ℕ × List (List ℕ))) :=
  (Finset.univ : Finset (GCase N)).toList.map (fun γ => (keyCase N γ, valCase N γ))

def look (T : List ((ℕ × List ℕ) × (ℕ × List (List ℕ)))) (key : ℕ × List ℕ) : List (ℕ × List (List ℕ)) :=
  (T.filter (fun e => decide (e.1.1 = key.1) && eqN e.1.2 key.2)).map Prod.snd

/-- **One encoded step.** -/
def stepT (T : List ((ℕ × List ℕ) × (ℕ × List (List ℕ)))) (D : ℕ) (E : ℕ × List (List ℕ)) :
    ℕ × List (List ℕ) :=
  if (look T (keyOf D E)).isEmpty then E
  else (((look T (keyOf D E)).head?.getD E).1,
    (((look T (keyOf D E)).head?.getD E).2.zip E.2).map (fun p => p.1 ++ p.2.drop D))

noncomputable def stepE : ℕ × List (List ℕ) → ℕ × List (List ℕ) := stepT (tbl N) (dep N)

/-! ### Correctness of one step -/

theorem HL_mem (x : Option N.tm.Λ × N.tm.σ) : x ∈ HL N := by simp [HL]
theorem KL_mem (k : N.tm.K) : k ∈ KL N := by simp [KL]
theorem HL_nodup : (HL N).Nodup := Finset.nodup_toList _

theorem SL_mem (k : N.tm.K) (a : N.tm.Γ k) (h : (⟨k, a⟩ : Σ k, N.tm.Γ k) ∈ Allowed N) : a ∈ SL N k := by
  exact List.mem_map.2 ⟨⟨a, h⟩, Finset.mem_toList.2 (@Finset.mem_univ (Sym N k) inferInstance ⟨a, h⟩), rfl⟩

theorem SL_nodup (k : N.tm.K) : (SL N k).Nodup :=
  (Finset.nodup_toList _).map Subtype.val_injective

theorem idx_inj {α : Type} [BEq α] [LawfulBEq α] (l : List α) (x y : α) (hx : x ∈ l) (hy : y ∈ l)
    (h : l.idxOf x = l.idxOf y) : x = y := by
  have := congrArg (fun i => l[i]?) h
  simp only [List.getElem?_idxOf hx, List.getElem?_idxOf hy, Option.some.injEq] at this
  exact this

theorem ix_inj (k : N.tm.K) : ∀ (l l' : List (N.tm.Γ k)), (∀ a ∈ l, a ∈ SL N k) → (∀ a ∈ l', a ∈ SL N k) →
    l.map (ix N k) = l'.map (ix N k) → l = l' := by
  intro l
  induction l with
  | nil => intro l' _ _ he; cases l' <;> simp_all
  | cons a l ih =>
    intro l' h h' he
    cases l' with
    | nil => simp at he
    | cons b l' =>
      simp only [List.map_cons, List.cons.injEq] at he
      obtain ⟨hab, he⟩ := he
      have ha := h a (by simp); have hb := h' b (by simp)
      have : a = b := idx_inj _ _ _ ha hb hab
      rw [this, ih l' (fun x hx => h x (by simp [hx])) (fun x hx => h' x (by simp [hx])) he]

theorem prefSub (k : N.tm.K) : ∀ (L : List (Option (Sym N k))) (a : N.tm.Γ k),
    a ∈ pref (L.map (Option.map (fun s : Sym N k => s.val))) → (⟨k, a⟩ : Σ k, N.tm.Γ k) ∈ Allowed N
  | [], a, h => by simp [pref] at h
  | none :: L, a, h => by simp [pref] at h
  | some s :: L, a, h => by
    simp only [List.map_cons, Option.map_some, pref, List.mem_cons] at h
    rcases h with rfl | h
    · exact s.2
    · exact prefSub k L a h

/-- The good case of a good configuration. -/
noncomputable def gcOf (c : N.tm.Cfg) (hc : Good N c) : GCase N :=
  (c.l, c.var, fun k j => ((c.stk k)[j.val]?).pmap (fun a ha => ⟨a, ha⟩)
    (fun a ha => hc k a (List.mem_of_getElem? ha)))

theorem toCase_gcOf (c : N.tm.Cfg) (hc : Good N c) : toCase N (gcOf N c hc) = caseOf N c := by
  have key : ∀ {α : Type} {P : α → Prop} (o : Option α) (H : ∀ a ∈ o, P a),
      Option.map Subtype.val (Option.pmap (fun a ha => (⟨a, ha⟩ : Subtype P)) o H) = o := by
    intro α P o H; cases o <;> rfl
  simp only [toCase, gcOf, caseOf]
  congr 2
  funext k j
  exact key _ _

theorem nxt_congr (γ γ' : GCase N) (h : keyCase N γ = keyCase N γ') : nxt N (toCase N γ) = nxt N (toCase N γ') := by
  simp only [keyCase, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hh := idx_inj _ _ _ (HL_mem N _) (HL_mem N _) h1
  simp only [Prod.mk.injEq] at hh
  have hS := flat_lp_inj _ _ (by simp) h2
  have hk : ∀ k, pref (List.ofFn ((toCase N γ).2.2 k)) = pref (List.ofFn ((toCase N γ').2.2 k)) := by
    intro k
    have := congrArg (fun L => L[(KL N).idxOf k]?) hS
    simp only [List.getElem?_map, List.getElem?_idxOf (KL_mem N k), Option.map_some, Option.some.injEq] at this
    have hmem : ∀ (γ : GCase N), ∀ a ∈ pref (List.ofFn ((toCase N γ).2.2 k)), a ∈ SL N k := by
      intro γ a ha
      have e : List.ofFn ((toCase N γ).2.2 k) =
          (List.ofFn (γ.2.2 k)).map (Option.map (fun s : Sym N k => s.val)) := by
        rw [List.map_ofFn]; rfl
      rw [e] at ha
      exact SL_mem N k a (prefSub N k _ a ha)
    exact ix_inj N k _ _ (hmem γ) (hmem γ') this
  simp only [nxt, toCase] at hk ⊢
  rw [hh.1, hh.2]
  have hk' : (fun k => pref (List.ofFn fun j => (γ.2.2 k j).map Subtype.val)) =
      (fun k => pref (List.ofFn fun j => (γ'.2.2 k j).map Subtype.val)) := funext hk
  rw [hk']


theorem keyOf_encC (c : N.tm.Cfg) (hc : Good N c) : keyOf (dep N) (encC N c) = keyCase N (gcOf N c hc) := by
  simp only [keyOf, encC, keyCase]
  rw [toCase_gcOf]
  simp only [gcOf]
  congr 1
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  have : (caseOf N c).2.2 k = fun j : Fin (dep N) => (c.stk k)[j.val]? := rfl
  simp only [Function.comp, this]
  rw [pref_ofFn, List.map_take]

theorem look_tbl (c : N.tm.Cfg) (hc : Good N c) :
    look (tbl N) (keyOf (dep N) (encC N c)) ≠ [] ∧
    ∀ v ∈ look (tbl N) (keyOf (dep N) (encC N c)), v = encC N (nxt N (caseOf N c)) := by
  rw [keyOf_encC N c hc]
  constructor
  · intro h
    have hm : (keyCase N (gcOf N c hc), valCase N (gcOf N c hc)) ∈ tbl N :=
      List.mem_map.2 ⟨gcOf N c hc, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩
    have : valCase N (gcOf N c hc) ∈ look (tbl N) (keyCase N (gcOf N c hc)) := by
      unfold look
      exact List.mem_map.2 ⟨_, List.mem_filter.2 ⟨hm, by simp [(eqN_iff _ _).2 rfl]⟩, rfl⟩
    rw [h] at this; simp at this
  · intro v hv
    unfold look at hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hv
    obtain ⟨he1, he2⟩ := List.mem_filter.1 he
    obtain ⟨γ, -, rfl⟩ := List.mem_map.1 he1
    simp only [Bool.and_eq_true, decide_eq_true_eq, eqN_iff] at he2
    have hk : keyCase N γ = keyCase N (gcOf N c hc) := Prod.ext he2.1 he2.2
    show valCase N γ = _
    unfold valCase
    rw [nxt_congr N γ _ hk, toCase_gcOf]

/-- **The encoded step agrees with the machine step** on configurations with allowed symbols. -/
theorem stepE_encC (c : N.tm.Cfg) (hc : Good N c) : stepE N (encC N c) = encC N (stay N c) := by
  obtain ⟨hne, hv⟩ := look_tbl N c hc
  unfold stepE stepT
  rw [if_neg (by simpa using hne)]
  have hhead : (look (tbl N) (keyOf (dep N) (encC N c))).head?.getD (encC N c) = encC N (nxt N (caseOf N c)) := by
    obtain ⟨v, l, hl⟩ := List.exists_cons_of_ne_nil hne
    rw [hl]; exact hv v (by rw [hl]; simp)
  rw [hhead, stay_eq]
  simp only [encC]
  congr 1
  rw [List.zip_map', List.map_map]
  · apply List.map_congr_left; intro k _; simp [List.map_drop]

end PPADSIS.SubexpSIS.Sim

end


/-! ## Part: Solutions.Sim_poly -/
section

/-! # Clocked simulation of a `FinTM2` machine is polynomial time -/

namespace PPADSIS.SubexpSIS.Sim
open Turing CircuitLowerBound.Tab Classical PPADSIS.SubexpSIS.GC PPADSIS.SubexpSIS.Line
open OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPADSIS.SubexpSIS.Compile PPADSIS.SubexpSIS.Parse

/-! ### Code lengths -/

theorem encL_len {α : Type} [Coding α] : ∀ l : List α,
    (enc l).length = (l.map (fun a => 2 * (enc a).length + 1)).sum
  | [] => rfl
  | a :: l => by
    show (encodeList enc (a :: l)).length = _
    simp only [encodeList, List.length_append, quote_length, List.map_cons, List.sum_cons]
    rw [show encodeList enc l = enc l from rfl, encL_len l]

theorem encP_len {α β : Type} [Coding α] [Coding β] (x : α × β) :
    (enc x).length = 2 * (enc x.1).length + 1 + (enc x.2).length := encodePair_length _ _ _

theorem encL_append {α : Type} [Coding α] (l l' : List α) : (enc (l ++ l')).length = (enc l).length + (enc l').length := by
  rw [encL_len, encL_len, encL_len, List.map_append, List.sum_append]

theorem encL_drop {α : Type} [Coding α] (l : List α) (D : ℕ) : (enc (l.drop D)).length ≤ (enc l).length := by
  conv_rhs => rw [← List.take_append_drop D l]
  rw [encL_append]; omega

theorem zip_sum_le {α β : Type} (f : α → ℕ) (g : β → ℕ) : ∀ (A : List α) (B : List β),
    ((A.zip B).map (fun p => f p.1 + g p.2)).sum ≤ (A.map f).sum + (B.map g).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: A, b :: B => by
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
    have := zip_sum_le f g A B; omega

/-! ### The generic encoded step -/

abbrev Tbl : Type := List ((ℕ × List ℕ) × (ℕ × List (List ℕ)))

/-- A bound on the codes of the table's values. -/
def tblC (T : Tbl) : ℕ := (T.map (fun e => 2 * (enc e.2).length + 2)).sum

theorem look_mem (T : Tbl) (key : ℕ × List ℕ) : ∀ v ∈ look T key, ∃ e ∈ T, e.2 = v := by
  intro v hv
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hv
  exact ⟨e, (List.mem_filter.1 he).1, rfl⟩

theorem le_tblC (T : Tbl) (e) (he : e ∈ T) : 2 * (enc e.2).length + 2 ≤ tblC T := by
  unfold tblC
  exact List.le_sum_of_mem (List.mem_map.2 ⟨e, he, rfl⟩)

theorem stepT_grow (T : Tbl) (D : ℕ) (E : ℕ × List (List ℕ)) :
    (enc (stepT T D E)).length ≤ (enc E).length + tblC T := by
  unfold stepT
  split_ifs with h
  · omega
  · obtain ⟨v, l, hl⟩ := List.exists_cons_of_ne_nil (by simpa using h)
    have hhead : (look T (keyOf D E)).head?.getD E = v := by rw [hl]; rfl
    rw [hhead]
    obtain ⟨e, he, hev⟩ := look_mem T _ v (by rw [hl]; simp)
    have hC := le_tblC T e he
    rw [hev] at hC
    rw [encP_len, encP_len]
    dsimp only
    rw [encL_len (List.map _ _), encL_len E.2, List.map_map]
    rw [encP_len] at hC
    have h1 : ((v.2.zip E.2).map ((fun a => 2 * (enc a).length + 1) ∘ fun p => p.1 ++ p.2.drop D)).sum ≤
        ((v.2.zip E.2).map (fun p => (2 * (enc p.1).length) + (2 * (enc p.2).length + 1))).sum := by
      apply List.sum_le_sum; intro p _
      simp only [Function.comp, encL_append]
      have := encL_drop p.2 D; omega
    have h2 := zip_sum_le (fun a : List ℕ => 2 * (enc a).length) (fun a : List ℕ => 2 * (enc a).length + 1) v.2 E.2
    have h3 : (v.2.map (fun a : List ℕ => 2 * (enc a).length)).sum ≤ (enc v.2).length := by
      rw [encL_len]
      apply List.sum_le_sum; intro a _; omega
    omega


/-! ### Polynomial time of the encoded step -/

section P
variable {α : Type} [Coding α] [Inhabited α]

theorem lp_c {l : α → List ℕ} (hl : Poly l) : Poly (fun x => lp (l x)) := by
  unfold lp; exact cons_c (len_c hl) hl

theorem keyOf_c (D : ℕ) {E : α → ℕ × List (List ℕ)} (hE : Poly E) : Poly (fun x => keyOf D (E x)) := by
  unfold keyOf
  refine Poly.pair (Poly.comp Poly.fst hE) ?_
  refine Poly.list_flatMap (f := fun (_ : α) (l : List ℕ) => lp l) (lp_c Poly.snd) ?_
  exact Poly.list_map (f := fun (_ : α) (l : List ℕ) => l.take D)
    (take_c Poly.snd (const_c D)) (Poly.comp Poly.snd hE)

theorem look_c (T : Tbl) {key : α → ℕ × List ℕ} (hk : Poly key) : Poly (fun x => look T (key x)) := by
  unfold look
  refine Poly.list_map (f := fun (_ : α) (e : (ℕ × List ℕ) × (ℕ × List (List ℕ))) => e.2)
    (Poly.comp Poly.snd Poly.snd) ?_
  refine Poly.list_filter (f := fun x (e : (ℕ × List ℕ) × (ℕ × List (List ℕ))) =>
    decide (e.1.1 = (key x).1) && eqN e.1.2 (key x).2) ?_ (const_c T)
  refine Poly.comp (f := fun p : Bool × Bool => p.1 && p.2) (by fun_prop) (Poly.pair ?_ ?_)
  · exact Poly.nat_eq_comp (Poly.comp Poly.fst (Poly.comp Poly.fst Poly.snd))
      (Poly.comp Poly.fst (Poly.comp hk Poly.fst))
  · exact eqN_c (Poly.comp Poly.snd (Poly.comp Poly.fst Poly.snd)) (Poly.comp Poly.snd (Poly.comp hk Poly.fst))

end P

theorem stepT_eq (T : Tbl) (D : ℕ) : stepT T D = fun E =>
    if (look T (keyOf D E)).isEmpty then E
    else (((look T (keyOf D E)).head?.getD (0, [])).1,
      (((look T (keyOf D E)).head?.getD (0, [])).2.zip E.2).map (fun p => p.1 ++ p.2.drop D)) := by
  funext E
  unfold stepT
  split_ifs with h
  · rfl
  · obtain ⟨v, l, hl⟩ := List.exists_cons_of_ne_nil (by simpa using h)
    rw [hl]; rfl

theorem stepT_poly (T : Tbl) (D : ℕ) : Poly (stepT T D) := by
  rw [stepT_eq]
  have hl : Poly (fun E : ℕ × List (List ℕ) => look T (keyOf D E)) := look_c T (keyOf_c D Poly.identity)
  have hh : Poly (fun E : ℕ × List (List ℕ) => (look T (keyOf D E)).head?.getD (0, [])) := Poly.list_head_comp _ hl
  refine Poly.ite (Poly.comp Poly.list_empty hl) Poly.identity (Poly.pair (Poly.comp Poly.fst hh) ?_)
  refine Poly.list_map (f := fun (_ : ℕ × List (List ℕ)) (p : List ℕ × List ℕ) => p.1 ++ p.2.drop D)
    (app_c (Poly.comp Poly.fst Poly.snd) (drop_c (Poly.comp Poly.snd Poly.snd) (const_c D))) ?_
  exact Poly.comp Poly.list_zip (Poly.pair (Poly.comp Poly.snd hh) Poly.snd)


/-! ### The simulator -/

variable (N : TM2ComputableAux Bool Bool)

theorem stepE_grow (E : ℕ × List (List ℕ)) : (enc (stepE N E)).length ≤ (enc E).length + tblC (tbl N) :=
  stepT_grow _ _ E

theorem stepE_poly : Poly (stepE N) := stepT_poly _ _

noncomputable def cIn (b : Bool) : ℕ := ix N N.tm.k₀ (N.inputAlphabet.symm b)

/-- The encoded initial configuration. -/
noncomputable def initE (w : List Bool) : ℕ × List (List ℕ) :=
  ((HL N).idxOf (some N.tm.main, N.tm.initialState),
    (List.range (KL N).length).map (fun i => if i = (KL N).idxOf N.tm.k₀ then
      w.map (fun b => if b then cIn N true else cIn N false) else []))

noncomputable def OB : List Bool := (SL N N.tm.k₁).map N.outputAlphabet

/-- Reading the output stack. -/
noncomputable def decOut (E : ℕ × List (List ℕ)) : List Bool :=
  ((E.2)[(KL N).idxOf N.tm.k₁]?.getD []).map (fun j => (OB N)[j]?.getD false)

/-- **The clocked simulator**: run the machine for `|u|` steps on `w` and read the output stack. -/
noncomputable def sim (x : List Unit × List Bool) : List Bool :=
  decOut N (x.1.foldl (fun g _ => stepE N g) (initE N x.2))

theorem KL_nodup : (KL N).Nodup := Finset.nodup_toList _

theorem initE_eq (w : List Bool) : initE N w = encC N (initList N.tm (w.map N.inputAlphabet.invFun)) := by
  unfold initE encC
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  have hlt : i < (KL N).length := by simpa using h2
  have hmem0 : (KL N).idxOf N.tm.k₀ < (KL N).length := List.idxOf_lt_length_of_mem (KL_mem N _)
  have hinit0 : (initList N.tm (w.map N.inputAlphabet.invFun)).stk N.tm.k₀ = w.map N.inputAlphabet.invFun := by
    simp [initList]
  by_cases hi : i = (KL N).idxOf N.tm.k₀
  · rw [if_pos hi]
    have hk : (KL N)[i] = N.tm.k₀ := by simp only [hi]; exact List.getElem_idxOf hmem0
    rw [hk, hinit0, List.map_map]
    apply List.map_congr_left; intro b _
    cases b <;> rfl
  · rw [if_neg hi]
    have hk : (KL N)[i] ≠ N.tm.k₀ := by
      intro hk; apply hi
      have : (KL N)[(KL N).idxOf N.tm.k₀] = (KL N)[i] := by rw [List.getElem_idxOf hmem0, hk]
      exact ((List.Nodup.getElem_inj_iff (KL_nodup N)).1 this).symm
    simp [initList, hk]

theorem fold_stepE : ∀ (u : List Unit) (E : ℕ × List (List ℕ)),
    u.foldl (fun g _ => stepE N g) E = (stepE N)^[u.length] E
  | [], _ => rfl
  | _ :: u, E => by
    rw [List.foldl_cons, fold_stepE u, List.length_cons, Function.iterate_succ_apply]

theorem iter_enc : ∀ (n : ℕ) (c : N.tm.Cfg), Good N c → (stepE N)^[n] (encC N c) = encC N ((stay N)^[n] c)
  | 0, _, _ => rfl
  | n + 1, c, hc => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, stepE_encC N c hc,
      iter_enc n _ (stay_good N c hc)]

theorem decOut_halt (s : List (N.tm.Γ N.tm.k₁)) (hg : Good N (haltList N.tm s)) :
    decOut N (encC N (haltList N.tm s)) = s.map N.outputAlphabet := by
  unfold decOut encC
  simp only
  rw [List.getElem?_map, List.getElem?_idxOf (KL_mem N _)]
  simp only [Option.map_some, Option.getD_some]
  have hs : (haltList N.tm s).stk N.tm.k₁ = s := by simp [haltList]
  rw [hs, List.map_map]
  apply List.map_congr_left
  intro a ha
  have hmem : a ∈ SL N N.tm.k₁ := SL_mem N _ a (hg N.tm.k₁ a (by rw [hs]; exact ha))
  simp only [Function.comp, ix, OB, List.getElem?_map, List.getElem?_idxOf hmem, Option.map_some,
    Option.getD_some]

theorem sim_eq (u : List Unit) (w y : List Bool) (T : ℕ)
    (h : TM2OutputsInTime N.tm (w.map N.inputAlphabet.invFun) (some (y.map N.outputAlphabet.invFun)) T)
    (hT : T ≤ u.length) : sim N (u, w) = y := by
  have h0 := iter_of_evalsTo (N := N) h rfl
  unfold sim
  simp only
  rw [fold_stepE, initE_eq, iter_enc _ _ _ (init_good N _)]
  have : (stay N)^[u.length] (initList N.tm (w.map N.inputAlphabet.invFun)) =
      haltList N.tm (y.map N.outputAlphabet.invFun) := by
    rw [show u.length = (u.length - T) + T by omega, Function.iterate_add_apply, h0, GC.iter_halted _ rfl]
  rw [this, decOut_halt]
  · rw [List.map_map]; simp
  · rw [← this]; exact iter_good N _ (init_good N _) _

/-- **The clocked simulator is polynomial time.** -/
theorem sim_poly : Poly (sim N) := by
  unfold sim
  have hfold : Poly (fun x : List Unit × List Bool => x.1.foldl (fun g _ => stepE N g) (initE N x.2)) := by
    refine FptBridge.poly_foldl_grow (op := fun (_ : List Unit × List Bool) g (_ : Unit) => stepE N g)
      (Poly.comp (stepE_poly N) (Poly.comp Poly.fst Poly.snd)) Poly.fst ?_ (tblC (tbl N)) 0 ?_
    · unfold initE
      refine Poly.pair (const_c _) ?_
      refine Poly.list_map (f := fun (x : List Unit × List Bool) (i : ℕ) => if i = (KL N).idxOf N.tm.k₀ then
        x.2.map (fun b => if b then cIn N true else cIn N false) else []) ?_ (const_c _)
      refine Poly.ite_prop (Poly.nat_eq_comp Poly.snd (const_c _)) ?_ (const_c _)
      exact Poly.list_map (f := fun (_ : (List Unit × List Bool) × ℕ) (b : Bool) => if b then cIn N true else cIn N false)
        (Poly.ite Poly.snd (const_c _) (const_c _)) (Poly.comp Poly.snd Poly.fst)
    · intro a g b
      have := stepE_grow N g
      have hb : (enc b).length = 0 := rfl
      simp only [hb, Polynomial.eval_zero]; omega
  unfold decOut
  refine Poly.list_map (f := fun (_ : List Unit × List Bool) (j : ℕ) => (OB N)[j]?.getD false)
    (Poly.list_getD_comp false (const_c _) Poly.snd) ?_
  exact Poly.list_getD_comp [] (Poly.comp Poly.snd hfold) (const_c _)

end PPADSIS.SubexpSIS.Sim

end


/-! ## Part: Solutions.Sim_bridge -/
section

/-! # From Mathlib polynomial time to `Automatic.Poly` -/

namespace PPADSIS.SubexpSIS.Sim
open Turing OAI.MetricKMedian.Binary OAI.MetricKMedian.Binary.Automatic PPADSIS.SubexpSIS.Compile

/-- **Mathlib polynomial-time functions are `Automatic.Poly`.** -/
theorem poly_of_ptc {f : List Bool → List Bool} (h : QAlgorithms.Complexity.PolyTimeComputable f) : Poly f := by
  obtain ⟨M⟩ := h
  have e : f = fun w => sim M.toTM2ComputableAux (List.replicate (M.time.eval (id w).length) (), w) := by
    funext w
    exact (sim_eq M.toTM2ComputableAux _ w (f w) _ (M.outputsFun w) (by simp)).symm
  rw [e]
  exact Poly.comp (sim_poly M.toTM2ComputableAux) (Poly.pair (rep_peval_c M.time Poly.identity) Poly.identity)

theorem poly_of_polyTimeOn {ι : Type} {code out : ι → List Bool} (h : PPSLattice.PolyTimeOn code out) :
    ∃ g : List Bool → List Bool, Poly g ∧ ∀ a, g (code a) = out a := by
  obtain ⟨M, hM, he⟩ := h
  exact ⟨M, poly_of_ptc hM, he⟩

/-- A probabilistic polynomial-time algorithm is `Automatic.Poly` on `encStr (code a) ++ coins`. -/
theorem poly_of_ppt {ι : Type} {code : ι → List Bool} (A : PPADSIS.SubexpSIS.CoinAlg code) (h : A.IsPPT) :
    ∃ g : List Bool → List Bool, Poly g ∧ ∀ a c, c.length = A.numCoins a → g (PPADSIS.SubexpSIS.encStr (code a) ++ c) = A.run a c := by
  obtain ⟨M, hM, he⟩ := h
  exact ⟨M, poly_of_ptc hM, he⟩

/-- A time-bounded computation is the clocked simulation of one machine. -/
theorem sim_of_timeBounded {ι : Type} {code out : ι → List Bool} {T : ι → ℕ}
    (h : PPADSIS.SubexpSIS.TimeBoundedOn code out T) :
    ∃ N : TM2ComputableAux Bool Bool, ∀ a (u : List Unit), T a ≤ u.length → sim N (u, code a) = out a := by
  obtain ⟨M, hM⟩ := h
  exact ⟨M, fun a u hu => sim_eq M u (code a) (out a) (T a) (hM a).some hu⟩

end PPADSIS.SubexpSIS.Sim

end


/-! ## Part: Solutions.Side2_sol -/
section


end

open OAI.MetricKMedian.Binary.Automatic in
theorem solution {f : List Bool → List Bool}
    (h : QAlgorithms.Complexity.PolyTimeComputable f) : Poly f :=
  PPADSIS.SubexpSIS.Sim.poly_of_ptc h

