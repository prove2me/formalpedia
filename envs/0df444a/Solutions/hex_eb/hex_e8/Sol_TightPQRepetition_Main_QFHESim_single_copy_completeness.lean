-- Prove2me | solution 1 for TightPQRepetition.Main.QFHESim.single_copy_completeness
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T16:59:48.945941+00:00
-- url     : https://prove2.me/submissions/4dbd40b8-0895-4192-948d-dd3c64fbbecf

import Mathlib
import Definitions.hex_dd.hex_87.Def_TightPQRepetition_Main_Preprocess
import Definitions.hex_98.hex_5e.Def_TightPQRepetition_Main_Complexity
import Definitions.hex_60.hex_a1.Def_TightPQRepetition_Main_Quantum
import Definitions.hex_98.hex_5e.Def_TightPQRepetition_Main_Encryption

section
set_option autoImplicit false

namespace TightPQRepetition.Main.Dev.Prob

open QAlgorithms Matrix TightPQRepetition.Main

lemma embedOp_mul_eq {k n : ℕ} (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  classical
  ext y z
  simp only [embedOp, Matrix.mul_apply, Matrix.of_apply]
  by_cases hyz : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos hyz]
    let f : Qubits k → Qubits n := fun u a =>
      if h : ∃ b, w b = a then u h.choose else y a
    have hfw : ∀ u, f u ∘ w = u := by
      intro u; funext b
      have h : ∃ b', w b' = w b := ⟨b, rfl⟩
      have : h.choose = b := w.injective h.choose_spec
      simp [f, h, this]
    have hfo : ∀ u a, a ∉ Set.range w → f u a = y a := by
      intro u a ha
      have : ¬ ∃ b, w b = a := fun h => ha h
      simp [f, this]
    have hinj : Function.Injective f := fun u v h => by
      rw [← hfw u, ← hfw v, h]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
    · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      have h1 : ∀ a : Fin n, a ∉ Set.range w → y a = f u a := fun a ha => (hfo u a ha).symm
      have h2 : ∀ a : Fin n, a ∉ Set.range w → f u a = z a := fun a ha => by
        rw [hfo u a ha]; exact hyz a ha
      rw [if_pos h1, if_pos h2, hfw]
    · intro x _ hx
      by_cases h1 : ∀ a : Fin n, a ∉ Set.range w → y a = x a
      · exfalso; apply hx
        refine Finset.mem_image.2 ⟨x ∘ w, Finset.mem_univ _, ?_⟩
        funext a
        by_cases ha : ∃ b, w b = a
        · simp only [f, dif_pos ha, Function.comp_apply, ha.choose_spec]
        · rw [hfo _ a ha]; exact h1 a ha
      · rw [if_neg h1, zero_mul]
  · rw [if_neg hyz]
    symm
    refine Finset.sum_eq_zero (fun x _ => ?_)
    split_ifs with h1 h2
    · exact absurd (fun a ha => (h1 a ha).trans (h2 a ha)) hyz
    all_goals simp

lemma embedOp_star {k n : ℕ} (A : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    star (embedOp A w) = embedOp (star A) w := by
  classical
  ext y z
  simp only [embedOp, Matrix.star_apply, Matrix.of_apply]
  have : (∀ a : Fin n, a ∉ Set.range w → z a = y a) ↔ (∀ a : Fin n, a ∉ Set.range w → y a = z a) :=
    ⟨fun h a ha => (h a ha).symm, fun h a ha => (h a ha).symm⟩
  by_cases h : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos h, if_pos (this.2 h)]
  · rw [if_neg h, if_neg (mt this.1 h), star_zero]

lemma embedOp_unitary {k n : ℕ} {A : Matrix (Qubits k) (Qubits k) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp A w ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hA ⊢
  rw [embedOp_star, ← embedOp_mul_eq, hA, embedOp_one]

lemma circuit_unitary {n : ℕ} (c : QCircuit n) :
    c.unitary ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  unfold Circuit.unitary
  refine list_prod_mem (fun x hx => ?_)
  rw [List.mem_reverse, List.mem_map] at hx
  obtain ⟨g, _, rfl⟩ := hx
  exact embedOp_unitary g.mem.2 g.wires

lemma loadX_unitary {n : ℕ} (w : List (Fin n)) (x : Bits) :
    loadX w x ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext y z
  simp only [Matrix.mul_apply, Matrix.star_apply, loadX, Matrix.of_apply]
  let m := flipMask w x
  have hx : ∀ y z : Qubits n, (y = fun a => xor (z a) (m a)) ↔ (y = fun a => xor (z a) (m a)) :=
    fun _ _ => Iff.rfl
  rw [Finset.sum_eq_single (fun a => xor (y a) (m a))]
  · rw [if_pos rfl]
    have : ((fun a => xor (y a) (m a)) = fun a => xor (z a) (m a)) ↔ y = z := by
      constructor
      · intro h; funext a
        have := congrFun h a
        simpa using this
      · rintro rfl; rfl
    by_cases h : y = z
    · subst h; simp [m]
    · rw [if_neg (mt this.1 h)]; simp [h]
  · intro b _ hb
    have : ¬ b = fun a => xor (y a) (flipMask w x a) := hb
    rw [if_neg this]; simp
  · simp

lemma outcomeList_snoc (S : Strategy) {m : ℕ} (f : S.Outcomes (m + 1)) :
    S.outcomeList f = S.outcomeList (m := m) (fun j => f j.castSucc) ++ [toBits (f (Fin.last m))] := by
  unfold Strategy.outcomeList
  rw [List.ofFn_succ']
  simp [List.concat_eq_append]

lemma run_append (S : Strategy) (query : ℕ → List Bits → Bits) (u : Bits) (cs : List Bits)
    (c : Bits) : S.run query u (cs ++ [c]) = S.runStep query u (S.run query u cs) c := by
  simp [Strategy.run, List.foldl_append]

lemma run_hist_length (S : Strategy) (query : ℕ → List Bits → Bits) (u : Bits) (cs : List Bits) :
    (S.run query u cs).hist.length = cs.length := by
  induction cs using List.reverseRecOn with
  | nil => rfl
  | append_singleton l c ih => rw [run_append]; simp [Strategy.runStep, ih]

lemma avgCoins_add (c : ℕ) (g h : Bits → ℝ) :
    avgCoins c (fun r => g r + h r) = avgCoins c g + avgCoins c h := by
  unfold avgCoins
  rw [Finset.sum_add_distrib, mul_add]

end TightPQRepetition.Main.Dev.Prob
end

section
set_option autoImplicit false

/-! A small circuit-building library for `ComputedBySize`: netlists (`Net`), finite-state
transducers (`transducer_computedBySize`) and composition (`computedBySize_comp`). -/

namespace TightPQRepetition.Main.Dev.Circ

open TightPQRepetition.Main MIPRE.SAT

/-! ## Semantics of gate lists -/

/-- The values of all gates of a gate list. -/
def vals (x : ℕ → Bool) (gs : List Gate) : List Bool :=
  gs.foldl (fun v g => v ++ [g.eval x v]) []

theorem vals_nil (x : ℕ → Bool) : vals x [] = [] := rfl

theorem vals_snoc (x : ℕ → Bool) (gs : List Gate) (g : Gate) :
    vals x (gs ++ [g]) = vals x gs ++ [g.eval x (vals x gs)] := by
  simp [vals, List.foldl_append]

theorem length_vals (x : ℕ → Bool) (gs : List Gate) : (vals x gs).length = gs.length := by
  induction gs using List.reverseRecOn with
  | nil => rfl
  | append_singleton gs g ih => simp [vals_snoc, ih]

theorem vals_take_eq (C : MIPRE.SAT.Circuit) (x : ℕ → Bool) :
    ∀ k, k ≤ C.gates.length →
      vals x (C.gates.take k) = List.ofFn (fun i : Fin k => C.valueAt x i) := by
  intro k
  induction k with
  | zero => intro _; simp [vals_nil]
  | succ k ih =>
    intro hk
    have hk' : k < C.gates.length := hk
    rw [List.take_succ_eq_append_getElem hk', vals_snoc, ih hk'.le, List.ofFn_succ_last]
    congr 1
    congr 1
    simp only [Fin.val_last]
    rw [MIPRE.SAT.Circuit.valueAt.eq_def C x k]
    show _ = (C.gates.getD k (Gate.const false)).eval x (List.ofFn fun j : Fin k => C.valueAt x j)
    rw [List.getD_eq_getElem _ _ hk']

theorem getD_vals_eq_valueAt (C : MIPRE.SAT.Circuit) (x : ℕ → Bool) (k : ℕ)
    (hk : k < C.gates.length) : (vals x C.gates).getD k false = C.valueAt x k := by
  have h := vals_take_eq C x C.gates.length le_rfl
  rw [List.take_length] at h
  rw [h, List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

/-- Relocate a gate by `off` positions and replace its input gates by `σ`. -/
def reloc (off : ℕ) (σ : ℕ → Gate) : Gate → Gate
  | .input i => σ i
  | .const b => .const b
  | .and u v => .and (u + off) (v + off)
  | .or u v => .or (u + off) (v + off)
  | .not u => .not (u + off)

theorem getD_append_add (a b : List Bool) (u : ℕ) :
    (a ++ b).getD (u + a.length) false = b.getD u false := by
  rw [List.getD_append_right _ _ _ _ (Nat.le_add_left _ _), Nat.add_sub_cancel]

theorem vals_link (x y : ℕ → Bool) (p gs : List Gate) (σ : ℕ → Gate)
    (hσ : ∀ i ext, (σ i).eval x (vals x p ++ ext) = y i) :
    vals x (p ++ gs.map (reloc p.length σ)) = vals x p ++ vals y gs := by
  induction gs using List.reverseRecOn with
  | nil => simp [vals_nil]
  | append_singleton gs g ih =>
    rw [List.map_append, List.map_singleton, ← List.append_assoc, vals_snoc, ih, vals_snoc,
      List.append_assoc]
    congr 3
    have hl : p.length = (vals x p).length := (length_vals x p).symm
    cases g with
    | input i => exact hσ i _
    | const b => rfl
    | and u v => simp only [reloc, Gate.eval]; rw [hl, getD_append_add, getD_append_add]
    | or u v => simp only [reloc, Gate.eval]; rw [hl, getD_append_add, getD_append_add]
    | not u => simp only [reloc, Gate.eval]; rw [hl, getD_append_add]

/-! ## Netlists -/

/-- `F` (from input bits to a list of output bits) is computed by a netlist of at most `s` gates. -/
def Net (F : (ℕ → Bool) → List Bool) (s : ℕ) : Prop :=
  ∃ (gs : List Gate) (ps : List ℕ), gs.length ≤ s ∧ (∀ p ∈ ps, p < gs.length) ∧
    ∀ x, F x = ps.map (fun p => (vals x gs).getD p false)

theorem Net.mono {F : (ℕ → Bool) → List Bool} {s t : ℕ} (h : Net F s) (hst : s ≤ t) : Net F t := by
  obtain ⟨gs, ps, h1, h2, h3⟩ := h
  exact ⟨gs, ps, h1.trans hst, h2, h3⟩

theorem Net.congr {F G : (ℕ → Bool) → List Bool} {s : ℕ} (h : Net F s) (e : ∀ x, G x = F x) :
    Net G s := by
  have : G = F := funext e
  rwa [this]

theorem Net.nil : Net (fun _ => []) 0 := ⟨[], [], le_rfl, by simp, by simp⟩

theorem Net.const (b : Bool) : Net (fun _ => [b]) 1 :=
  ⟨[.const b], [0], le_rfl, by simp, fun x => by simp [vals, Gate.eval]⟩

theorem Net.input (i : ℕ) : Net (fun x => [x i]) 1 :=
  ⟨[.input i], [0], le_rfl, by simp, fun x => by simp [vals, Gate.eval]⟩

theorem Net.append {F G : (ℕ → Bool) → List Bool} {s t : ℕ} (hF : Net F s) (hG : Net G t) :
    Net (fun x => F x ++ G x) (s + t) := by
  obtain ⟨gs, ps, h1, h2, h3⟩ := hF
  obtain ⟨hs, qs, k1, k2, k3⟩ := hG
  refine ⟨gs ++ hs.map (reloc gs.length .input), ps ++ qs.map (· + gs.length), ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_map]; omega
  · intro p hp
    simp only [List.length_append, List.length_map]
    rcases List.mem_append.1 hp with hp | hp
    · have := h2 p hp; omega
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      have := k2 q hq; omega
  · intro x
    have e := vals_link x x gs hs .input (fun i ext => rfl)
    simp only [e, List.map_append, List.map_map, h3 x, k3 x]
    congr 1
    · refine List.map_congr_left fun p hp => ?_
      rw [List.getD_append _ _ _ _ (by rw [length_vals]; exact h2 p hp)]
    · refine List.map_congr_left fun p _ => ?_
      have hl : gs.length = (vals x gs).length := (length_vals x gs).symm
      simp only [Function.comp]
      rw [hl, getD_append_add]

/-- Composition: feed the outputs of `F` to the inputs of `G` (missing inputs read `false`). -/
theorem Net.comp {F G : (ℕ → Bool) → List Bool} {s t : ℕ} (hF : Net F s) (hG : Net G t) :
    Net (fun x => G (fun i => (F x).getD i false)) (s + t) := by
  obtain ⟨gs, ps, h1, h2, h3⟩ := hF
  obtain ⟨hs, qs, k1, k2, k3⟩ := hG
  let σ : ℕ → Gate := fun i =>
    if h : i < ps.length then .or ps[i] ps[i] else .const false
  refine ⟨gs ++ hs.map (reloc gs.length σ), qs.map (· + gs.length), ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_map]; omega
  · intro p hp
    simp only [List.length_append, List.length_map]
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    have := k2 q hq; omega
  · intro x
    have e := vals_link x (fun i => (F x).getD i false) gs hs σ (fun i ext => by
      simp only [σ]
      by_cases h : i < ps.length
      · rw [dif_pos h]
        have hlt : ps[i] < (vals x gs).length := by
          rw [length_vals]; exact h2 _ (List.getElem_mem h)
        simp only [Gate.eval, Bool.or_self]
        rw [List.getD_append _ _ _ _ hlt, h3 x]
        simp [List.getD_eq_getElem?_getD, h]
      · rw [dif_neg h, h3 x, List.getD_eq_default _ _ (by simpa using h)]
        rfl)
    simp only [e, List.map_map, k3]
    refine List.map_congr_left fun p _ => ?_
    have hl : gs.length = (vals x gs).length := (length_vals x gs).symm
    simp only [Function.comp]
    rw [hl, getD_append_add]

theorem Net.get {F : (ℕ → Bool) → List Bool} {s : ℕ} (hF : Net F s) (i : ℕ) :
    Net (fun x => [(F x).getD i false]) (s + 1) :=
  Net.comp hF (Net.input i)

theorem Net.not {a : (ℕ → Bool) → Bool} {s : ℕ} (h : Net (fun x => [a x]) s) :
    Net (fun x => [!(a x)]) (s + 2) := by
  have g : Net (fun x => [!(x 0)]) 2 :=
    ⟨[.input 0, .not 0], [1], le_rfl, by simp, fun x => by simp [vals, Gate.eval]⟩
  exact Net.comp h g

theorem Net.and {a b : (ℕ → Bool) → Bool} {s t : ℕ} (ha : Net (fun x => [a x]) s)
    (hb : Net (fun x => [b x]) t) : Net (fun x => [a x && b x]) (s + t + 3) := by
  have g : Net (fun x => [x 0 && x 1]) 3 :=
    ⟨[.input 0, .input 1, .and 0 1], [2], le_rfl, by simp, fun x => by simp [vals, Gate.eval]⟩
  exact Net.comp (Net.append ha hb) g

theorem Net.or {a b : (ℕ → Bool) → Bool} {s t : ℕ} (ha : Net (fun x => [a x]) s)
    (hb : Net (fun x => [b x]) t) : Net (fun x => [a x || b x]) (s + t + 3) := by
  have g : Net (fun x => [x 0 || x 1]) 3 :=
    ⟨[.input 0, .input 1, .or 0 1], [2], le_rfl, by simp, fun x => by simp [vals, Gate.eval]⟩
  exact Net.comp (Net.append ha hb) g

theorem Net.flatMap {α : Type} (l : List α) (F : α → (ℕ → Bool) → List Bool) (s : ℕ)
    (h : ∀ a ∈ l, Net (F a) s) : Net (fun x => l.flatMap (fun a => F a x)) (l.length * s) := by
  induction l with
  | nil => simpa using Net.nil
  | cons a l ih =>
    have := Net.append (h a (by simp)) (ih fun b hb => h b (by simp [hb]))
    refine (this.congr fun x => by simp).mono ?_
    simp [Nat.add_mul, Nat.add_comm]

theorem Net.ofFn {k : ℕ} (f : Fin k → (ℕ → Bool) → Bool) (s : ℕ)
    (h : ∀ i, Net (fun x => [f i x]) s) : Net (fun x => List.ofFn (fun i => f i x)) (k * s) := by
  have := Net.flatMap (List.finRange k) (fun i x => [f i x]) s (fun i _ => h i)
  rw [List.length_finRange] at this
  refine this.congr fun x => ?_
  simp [List.ofFn_eq_map, List.map_eq_flatMap]

theorem Net.circuit (C : MIPRE.SAT.Circuit) : Net (fun x => [C.eval x]) (C.size + 1) := by
  by_cases h : C.gates = []
  · refine ((Net.const false).congr fun x => ?_).mono (by omega)
    simp [MIPRE.SAT.Circuit.eval, h]
  · have hl : C.gates.length - 1 < C.gates.length := by
      have := List.length_pos_iff.2 h; omega
    refine ⟨C.gates, [C.gates.length - 1], by simp [MIPRE.SAT.Circuit.size],
      by simpa using hl, fun x => ?_⟩
    simp only [List.map_cons, List.map_nil, MIPRE.SAT.Circuit.eval, if_neg h,
      getD_vals_eq_valueAt C x _ hl]

/-! ## `Net` and `ComputedBySize` -/

/-- The input assignment of a bit string. -/
def inp (x : Bits) : ℕ → Bool := fun i => x.getD i false

theorem computedBySize_mono {f : Bits → Bits} {n s t : ℕ} (h : ComputedBySize f n s)
    (hst : s ≤ t) : ComputedBySize f n t := by
  obtain ⟨L, C, h1, h2, h3⟩ := h
  exact ⟨L, C, h1.trans hst, h2.trans hst, h3⟩

theorem computedBySize_of_net {f : Bits → Bits} {n L t : ℕ} {F : (ℕ → Bool) → List Bool}
    (hF : Net F t)
    (h : ∀ x : Bits, x.length = n → (packOne (f x)).length ≤ L ∧
      ∀ i < L, (packOne (f x)).getD i false = (F (inp x)).getD i false) :
    ComputedBySize f n (L * (t + 2) + L) := by
  have key : ∀ i : Fin L, ∃ C : MIPRE.SAT.Circuit, C.size ≤ t + 2 ∧
      ∀ y, C.eval y = (F y).getD i false := by
    intro i
    obtain ⟨gs, ps, h1, h2, h3⟩ := Net.get hF i
    have hlen := congrArg List.length (h3 (fun _ => false))
    simp only [List.length_singleton, List.length_map] at hlen
    obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hlen.symm
    have hp : p < gs.length := h2 p (by simp)
    refine ⟨⟨n, gs ++ [.or p p]⟩, by simp [MIPRE.SAT.Circuit.size]; omega, fun y => ?_⟩
    have hlt : gs.length < (gs ++ [Gate.or p p]).length := by simp
    have hy := h3 y
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hy
    have hne : gs ++ [Gate.or p p] ≠ [] := by simp
    simp only [MIPRE.SAT.Circuit.eval, if_neg hne]
    have e : (gs ++ [Gate.or p p]).length - 1 = gs.length := by simp
    rw [e, ← getD_vals_eq_valueAt (⟨n, gs ++ [Gate.or p p]⟩ : MIPRE.SAT.Circuit) y gs.length hlt]
    show (vals y (gs ++ [Gate.or p p])).getD gs.length false = _
    rw [vals_snoc, List.getD_append_right _ _ _ _ (by rw [length_vals]), length_vals]
    simp only [Nat.sub_self, List.getD_cons_zero, Gate.eval, Bool.or_self]
    exact hy.symm
  choose C hC hCe using key
  refine ⟨L, C, by omega, ?_, fun x hx => ⟨(h x hx).1, fun i => ?_⟩⟩
  · calc ∑ i, (C i).size ≤ ∑ _i : Fin L, (t + 2) := Finset.sum_le_sum fun i _ => hC i
      _ = L * (t + 2) := by simp
      _ ≤ _ := by omega
  · rw [(h x hx).2 i i.2]
    exact (hCe i (inp x)).symm

theorem net_of_computedBySize {f : Bits → Bits} {n s : ℕ} (h : ComputedBySize f n s) :
    ∃ F : (ℕ → Bool) → List Bool, Net F (s * (s + 1)) ∧
      ∀ x : Bits, x.length = n → (packOne (f x)).length ≤ s ∧
        ∀ i, (F (inp x)).getD i false = (packOne (f x)).getD i false := by
  obtain ⟨L, C, h1, h2, h3⟩ := h
  have hsize : ∀ i, (C i).size ≤ s := fun i =>
    (Finset.single_le_sum (f := fun i => (C i).size) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans h2
  refine ⟨fun y => List.ofFn (fun i => (C i).eval y), ?_, fun x hx => ?_⟩
  · refine (Net.ofFn (fun i y => (C i).eval y) (s + 1) fun i => ?_).mono
      (Nat.mul_le_mul_right _ h1)
    exact (Net.circuit (C i)).mono (by have := hsize i; omega)
  · obtain ⟨hl, hb⟩ := h3 x hx
    refine ⟨hl.trans h1, fun i => ?_⟩
    by_cases hi : i < L
    · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
      exact (hb ⟨i, hi⟩).symm
    · rw [List.getD_eq_default _ _ (by simpa using hi),
        List.getD_eq_default _ _ (by omega)]

/-! ## The `packOne` encoding -/

/-- `packOne` without its terminator. -/
def pairs (w : Bits) : Bits := w.flatMap (fun b => [true, b])

theorem packOne_eq (w : Bits) : packOne w = pairs w ++ [false] := rfl

theorem length_pairs (w : Bits) : (pairs w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [pairs] at ih ⊢; omega

theorem length_packOne (w : Bits) : (packOne w).length = 2 * w.length + 1 := by
  simp [packOne_eq, length_pairs]

theorem getD_packOne (w : Bits) (k : ℕ) : (packOne w).getD k false = (pairs w).getD k false := by
  rw [packOne_eq]
  by_cases h : k < (pairs w).length
  · rw [List.getD_append _ _ _ _ h]
  · have h' : (pairs w).length ≤ k := Nat.le_of_not_lt h
    rw [List.getD_append_right _ _ _ _ h', List.getD_eq_default _ _ h']
    cases k - (pairs w).length <;> simp

theorem getD_packOne_even (w : Bits) (i : ℕ) :
    (packOne w).getD (2 * i) false = decide (i < w.length) := by
  rw [getD_packOne]
  induction w generalizing i with
  | nil => simp [pairs]
  | cons b w ih =>
    cases i with
    | zero => simp [pairs]
    | succ i =>
      have : 2 * (i + 1) = 2 * i + 1 + 1 := by omega
      rw [this]
      simpa [pairs] using ih i

theorem getD_packOne_odd (w : Bits) (i : ℕ) :
    (packOne w).getD (2 * i + 1) false = w.getD i false := by
  rw [getD_packOne]
  induction w generalizing i with
  | nil => simp [pairs]
  | cons b w ih =>
    cases i with
    | zero => simp [pairs]
    | succ i =>
      have : 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 := by omega
      rw [this]
      simpa [pairs] using ih i

/-! ## Composition -/

/-! ## Finite-state transducers -/

section Machine

variable {N M : ℕ} (δ : Fin N → Bool → Fin N) (E : Fin N → Bool → Fin M → Bool) (q0 : Fin N)

end Machine

section Transducer

variable {σ : Type} (δ : σ → Bool → σ) (out : σ → Bool → Bits)

end Transducer

/-! ## Polynomial bounds -/

theorem polyBound_const (c : ℕ) : PolyBound (fun _ => c) := ⟨Polynomial.C c, fun _ => by simp⟩

theorem polyBound_id : PolyBound (fun n => n) := ⟨Polynomial.X, fun _ => by simp⟩

theorem polyBound_add {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n + g n) := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P + Q, fun n => by simpa using add_le_add (hP n) (hQ n)⟩

theorem polyBound_mul {f g : ℕ → ℕ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun n => f n * g n) := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P * Q, fun n => by simpa using Nat.mul_le_mul (hP n) (hQ n)⟩

theorem polyBound_pow {f : ℕ → ℕ} (hf : PolyBound f) (k : ℕ) : PolyBound (fun n => f n ^ k) := by
  obtain ⟨P, hP⟩ := hf
  exact ⟨P ^ k, fun n => by simpa using Nat.pow_le_pow_left (hP n) k⟩

theorem eval_mono (P : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : P.eval a ≤ P.eval b := by
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

end TightPQRepetition.Main.Dev.Circ
end

section
set_option autoImplicit false

/-! Reversible simulation of netlists by circuits over `smallGates`, and precomposition of a
quantum distinguisher with a polynomial-size classical map (`exists_precompose`). -/

namespace TightPQRepetition.Main.Dev.Rev

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ

/-! ## The action of embedded operators on vectors -/

lemma embedOp_mulVec {k n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n)
    (v : Qubits n → ℂ) (y : Qubits n) :
    (embedOp M w *ᵥ v) y = ∑ u : Qubits k, M (y ∘ w) u * v (Function.extend w u y) := by
  classical
  have hfw : ∀ u : Qubits k, Function.extend w u y ∘ w = u := fun u =>
    funext fun b => w.injective.extend_apply u y b
  have hfo : ∀ (u : Qubits k) a, a ∉ Set.range w → Function.extend w u y a = y a :=
    fun u a ha => Function.extend_apply' u y a ha
  have hinj : Function.Injective (fun u : Qubits k => Function.extend w u y) := fun u u' h => by
    rw [← hfw u, ← hfw u']; exact congrArg (fun f => f ∘ w) h
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.image fun u : Qubits k => Function.extend w u y))]
  · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h1 : ∀ a : Fin n, a ∉ Set.range w → y a = Function.extend w u y a :=
      fun a ha => (hfo u a ha).symm
    simp only [embedOp, Matrix.of_apply]
    rw [if_pos h1, hfw]
  · intro z _ hz
    simp only [embedOp, Matrix.of_apply]
    rw [if_neg, zero_mul]
    intro h1
    apply hz
    refine Finset.mem_image.2 ⟨z ∘ w, Finset.mem_univ _, ?_⟩
    funext a
    by_cases ha : a ∈ Set.range w
    · obtain ⟨b, rfl⟩ := ha
      exact w.injective.extend_apply _ _ _
    · rw [hfo _ a ha]; exact h1 a ha

/-- The permutation matrix of a map. -/
def permMat {ι : Type*} [DecidableEq ι] (f : ι → ι) : Matrix ι ι ℂ :=
  Matrix.of fun y z => if y = f z then 1 else 0

lemma permMat_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ι)
    (hf : Function.Involutive f) : permMat f ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext y z
  simp only [Matrix.mul_apply, Matrix.star_apply, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (f y)]
  · by_cases h : y = z
    · subst h; simp
    · rw [if_pos rfl, if_neg (fun e => h (hf.injective e)), Matrix.one_apply_ne h]
      simp
  · intro b _ hb
    rw [if_neg hb]; simp
  · simp

lemma permMat_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ι)
    (hf : Function.Involutive f) (v : ι → ℂ) (y : ι) : (permMat f *ᵥ v) y = v (f y) := by
  simp only [Matrix.mulVec, dotProduct, permMat, Matrix.of_apply]
  rw [Finset.sum_eq_single (f y)]
  · rw [if_pos (hf y).symm, one_mul]
  · intro b _ hb
    rw [if_neg, zero_mul]
    intro h
    exact hb (by rw [h, hf])
  · simp

lemma embed_perm {k n : ℕ} (f : Qubits k → Qubits k) (hf : Function.Involutive f)
    (w : Fin k ↪ Fin n) (v : Qubits n → ℂ) (y : Qubits n) :
    (embedOp (permMat f) w *ᵥ v) y = v (Function.extend w (f (y ∘ w)) y) := by
  rw [embedOp_mulVec, Finset.sum_eq_single (f (y ∘ w))]
  · simp only [permMat, Matrix.of_apply]
    rw [if_pos (hf (y ∘ w)).symm, one_mul]
  · intro b _ hb
    simp only [permMat, Matrix.of_apply]
    rw [if_neg, zero_mul]
    intro h
    exact hb (by rw [h, hf])
  · simp

lemma embed_diag {k n : ℕ} (d : Qubits k → ℂ) (w : Fin k ↪ Fin n) (v : Qubits n → ℂ)
    (y : Qubits n) : (embedOp (Matrix.diagonal d) w *ᵥ v) y = d (y ∘ w) * v y := by
  rw [embedOp_mulVec, Finset.sum_eq_single (y ∘ w)]
  · rw [Matrix.diagonal_apply_eq]
    congr 2
    funext a
    by_cases ha : a ∈ Set.range w
    · obtain ⟨b, rfl⟩ := ha
      exact w.injective.extend_apply _ _ _
    · exact Function.extend_apply' _ _ _ ha
  · intro b _ hb
    rw [Matrix.diagonal_apply_ne _ (Ne.symm hb), zero_mul]
  · simp

/-! ## Wires -/

def wire1 {n : ℕ} (t : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => t, fun a b _ => Subsingleton.elim a b⟩

def wire2 {n : ℕ} (c t : Fin n) (h : c ≠ t) : Fin 2 ↪ Fin n :=
  ⟨![c, t], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩

lemma extend_wire1 {n : ℕ} (t : Fin n) (u : Qubits 1) (y : Qubits n) :
    Function.extend (wire1 t) u y = Function.update y t (u 0) := by
  funext a
  by_cases ha : a = t
  · subst ha
    rw [Function.update_self]
    exact (wire1 a).injective.extend_apply u y 0
  · rw [Function.update_of_ne ha]
    exact Function.extend_apply' _ _ _ (fun ⟨_, h⟩ => ha h.symm)

lemma extend_wire2 {n : ℕ} (c t : Fin n) (h : c ≠ t) (u : Qubits 2) (y : Qubits n) :
    Function.extend (wire2 c t h) u y = Function.update (Function.update y c (u 0)) t (u 1) := by
  funext a
  by_cases ht : a = t
  · subst ht
    rw [Function.update_self]
    exact (wire2 c a h).injective.extend_apply u y 1
  · rw [Function.update_of_ne ht]
    by_cases hc : a = c
    · subst hc
      rw [Function.update_self]
      exact (wire2 a t h).injective.extend_apply u y 0
    · rw [Function.update_of_ne hc]
      refine Function.extend_apply' _ _ _ (fun ⟨i, hi⟩ => ?_)
      fin_cases i
      · exact hc hi.symm
      · exact ht hi.symm

/-! ## Gates -/

@[simp] lemma wire1_apply {n : ℕ} (t : Fin n) (i : Fin 1) : wire1 t i = t := rfl

@[simp] lemma wire2_zero {n : ℕ} (c t : Fin n) (h : c ≠ t) : wire2 c t h 0 = c := rfl

@[simp] lemma wire2_one {n : ℕ} (c t : Fin n) (h : c ≠ t) : wire2 c t h 1 = t := rfl

def notBits (y : Qubits 1) : Qubits 1 := fun i => !y i

def cxBits (y : Qubits 2) : Qubits 2 := ![y 0, xor (y 1) (y 0)]

lemma notBits_inv : Function.Involutive notBits := fun y => by
  funext i; simp [notBits]

lemma cxBits_inv : Function.Involutive cxBits := fun y => by
  funext i
  fin_cases i <;> simp [cxBits]

def xG : Gate := ⟨1, permMat notBits⟩

def cxG : Gate := ⟨2, permMat cxBits⟩

noncomputable def hG : Gate := Gate.ofMatrix1 QAlgorithms.hadamard

def csDiag (s : ℂ) (y : Qubits 2) : ℂ := if y 0 && y 1 then s else 1

def csG (s : ℂ) : Gate := ⟨2, Matrix.diagonal (csDiag s)⟩

lemma xG_mem : xG ∈ smallGates := ⟨by show 1 ≤ 2; omega, permMat_unitary _ notBits_inv⟩

lemma cxG_mem : cxG ∈ smallGates := ⟨le_rfl, permMat_unitary _ cxBits_inv⟩

lemma csG_mem (s : ℂ) (hs : star s * s = 1) : csG s ∈ smallGates := by
  refine ⟨le_rfl, ?_⟩
  show Matrix.diagonal (csDiag s) ∈ Matrix.unitaryGroup (Qubits 2) ℂ
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext y
  simp only [Pi.star_apply, csDiag]
  split_ifs
  · exact hs
  · simp

lemma hG_mem : hG ∈ smallGates := by
  refine ⟨by show 1 ≤ 2; omega, ?_⟩
  show QAlgorithms.hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0) ∈
    Matrix.unitaryGroup (Qubits 1) ℂ
  have hh : star QAlgorithms.hadamard = QAlgorithms.hadamard := by
    ext a b
    cases a <;> cases b <;> simp [QAlgorithms.hadamard, Complex.conj_ofReal]
  have e : (fun b : Qubits 1 => b 0) = (Equiv.funUnique (Fin 1) Bool) := rfl
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, e,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose, hh,
    hadamard_mul_self, Matrix.submatrix_one_equiv]

def xApp {n : ℕ} (t : Fin n) : GateApp smallGates n := ⟨xG, xG_mem, wire1 t⟩

def cxApp {n : ℕ} (c t : Fin n) (h : c ≠ t) : GateApp smallGates n := ⟨cxG, cxG_mem, wire2 c t h⟩

noncomputable def hApp {n : ℕ} (t : Fin n) : GateApp smallGates n := ⟨hG, hG_mem, wire1 t⟩

def csApp {n : ℕ} (s : ℂ) (hs : star s * s = 1) (c t : Fin n) (h : c ≠ t) :
    GateApp smallGates n := ⟨csG s, csG_mem s hs, wire2 c t h⟩

/-! ## Circuit actions -/

/-- The circuit `c` acts on state vectors by `v ↦ v ∘ f`. -/
def Acts {n : ℕ} (c : QCircuit n) (f : Qubits n → Qubits n) : Prop :=
  ∀ v : Qubits n → ℂ, c.unitary *ᵥ v = fun y => v (f y)

/-- The circuit `c` maps the basis state `y` to the basis state `y'`. -/
def Maps {n : ℕ} (c : QCircuit n) (y y' : Qubits n) : Prop :=
  c.unitary *ᵥ Pi.single y 1 = Pi.single y' 1

lemma unitary_append {n : ℕ} (c d : QCircuit n) :
    Circuit.unitary (c ++ d) = Circuit.unitary d * Circuit.unitary c := by
  simp [Circuit.unitary]

lemma unitary_cons {n : ℕ} (g : GateApp smallGates n) (c : QCircuit n) :
    Circuit.unitary (g :: c) = Circuit.unitary c * embedOp g.gate.mat g.wires := by
  simp [Circuit.unitary]

lemma unitary_nil {n : ℕ} : Circuit.unitary ([] : QCircuit n) = 1 := rfl

lemma Maps.nil {n : ℕ} (y : Qubits n) : Maps ([] : QCircuit n) y y := by
  unfold Maps
  rw [unitary_nil, Matrix.one_mulVec]

lemma Maps.append {n : ℕ} {c d : QCircuit n} {y y' y'' : Qubits n} (h : Maps c y y')
    (k : Maps d y' y'') : Maps (c ++ d) y y'' := by
  unfold Maps at *
  rw [unitary_append, ← Matrix.mulVec_mulVec, h, k]

lemma Acts.maps {n : ℕ} {c : QCircuit n} {f : Qubits n → Qubits n} (h : Acts c f)
    (hf : Function.Involutive f) (y : Qubits n) : Maps c y (f y) := by
  unfold Maps
  rw [h]
  funext z
  simp only [Pi.single_apply]
  by_cases e : f z = y
  · rw [if_pos e, if_pos (by rw [← e, hf])]
  · rw [if_neg e, if_neg]
    rintro rfl
    exact e (hf y)

/-- `c` xors the value `h y` into the wire `t`. -/
def XorsInto {n : ℕ} (c : QCircuit n) (t : Fin n) (h : Qubits n → Bool) : Prop :=
  Acts c (fun y => Function.update y t (xor (y t) (h y)))

/-- `h` does not read the wire `t`. -/
def Ignores {n : ℕ} (h : Qubits n → Bool) (t : Fin n) : Prop :=
  ∀ y b, h (Function.update y t b) = h y

lemma XorsInto.maps {n : ℕ} {c : QCircuit n} {t : Fin n} {h : Qubits n → Bool}
    (hc : XorsInto c t h) (hi : Ignores h t) (y : Qubits n) :
    Maps c y (Function.update y t (xor (y t) (h y))) := by
  refine Acts.maps hc (fun z => ?_) y
  simp [hi z]

lemma XorsInto.nil {n : ℕ} (t : Fin n) : XorsInto ([] : QCircuit n) t (fun _ => false) := by
  intro v
  simp [unitary_nil]

lemma XorsInto.append {n : ℕ} {c d : QCircuit n} {t : Fin n} {h k : Qubits n → Bool}
    (hc : XorsInto c t h) (hd : XorsInto d t k) (hi : Ignores h t) :
    XorsInto (c ++ d) t (fun y => xor (h y) (k y)) := by
  intro v
  rw [unitary_append, ← Matrix.mulVec_mulVec, hc, hd]
  funext y
  simp only [Function.update_self, hi y, Function.update_idem]
  congr 2
  cases y t <;> cases h y <;> cases k y <;> rfl

lemma xApp_xors {n : ℕ} (t : Fin n) : XorsInto [xApp t] t (fun _ => true) := by
  intro v
  funext y
  rw [unitary_cons, unitary_nil, one_mul]
  show (embedOp (permMat notBits) (wire1 t) *ᵥ v) y = _
  rw [embed_perm _ notBits_inv, extend_wire1]
  simp [notBits]

lemma cxApp_xors {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    XorsInto [cxApp c t h] t (fun y => y c) := by
  intro v
  funext y
  rw [unitary_cons, unitary_nil, one_mul]
  show (embedOp (permMat cxBits) (wire2 c t h) *ᵥ v) y = _
  rw [embed_perm _ cxBits_inv, extend_wire2]
  have e0 : cxBits (y ∘ wire2 c t h) 0 = y c := by simp [cxBits]
  have e1 : cxBits (y ∘ wire2 c t h) 1 = xor (y t) (y c) := by simp [cxBits]
  rw [e0, e1, Function.update_eq_self]

lemma csApp_mulVec {n : ℕ} (s : ℂ) (hs : star s * s = 1) (c t : Fin n) (h : c ≠ t)
    (v : Qubits n → ℂ) (y : Qubits n) :
    (embedOp (csApp s hs c t h).gate.mat (csApp s hs c t h).wires *ᵥ v) y =
      (if y c && y t then s else 1) * v y := by
  show (embedOp (Matrix.diagonal (csDiag s)) (wire2 c t h) *ᵥ v) y = _
  rw [embed_diag]
  simp [csDiag]

lemma hApp_mulVec {n : ℕ} (t : Fin n) (v : Qubits n → ℂ) (y : Qubits n) :
    (embedOp (hApp t).gate.mat (hApp t).wires *ᵥ v) y =
      ∑ b : Bool, QAlgorithms.hadamard (y t) b * v (Function.update y t b) := by
  show (embedOp hG.mat (wire1 t) *ᵥ v) y = _
  refine (embedOp_mulVec (k := 1) _ _ _ _).trans ?_
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ (fun u => ?_)
  rw [extend_wire1]
  rfl

lemma cx_mulVec {n : ℕ} (c t : Fin n) (h : c ≠ t) (v : Qubits n → ℂ) (y : Qubits n) :
    (embedOp (cxApp c t h).gate.mat (cxApp c t h).wires *ᵥ v) y =
      v (Function.update y t (xor (y t) (y c))) := by
  have := congrFun (cxApp_xors c t h v) y
  rwa [unitary_cons, unitary_nil, one_mul] at this

lemma I_unit : star Complex.I * Complex.I = 1 := by simp

lemma negI_unit : star (-Complex.I) * (-Complex.I) = 1 := by simp

/-- Toffoli from Hadamards, controlled phases and CNOTs. -/
noncomputable def toffoli {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    QCircuit n :=
  [hApp t, csApp Complex.I I_unit b t hbt, cxApp a b hab,
    csApp (-Complex.I) negI_unit b t hbt, cxApp a b hab, csApp Complex.I I_unit a t hat, hApp t]

lemma toffoli_xors {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    XorsInto (toffoli a b t hab hat hbt) t (fun y => y a && y b) := by
  intro v
  simp only [toffoli, unitary_cons, unitary_nil, one_mul, ← Matrix.mulVec_mulVec]
  generalize hw : embedOp (hApp t).gate.mat (hApp t).wires *ᵥ v = w
  -- the middle part is the diagonal CCZ
  have mid : ∀ w : Qubits n → ℂ,
      embedOp (csApp Complex.I I_unit a t hat).gate.mat (csApp Complex.I I_unit a t hat).wires *ᵥ
        (embedOp (cxApp a b hab).gate.mat (cxApp a b hab).wires *ᵥ
          (embedOp (csApp (-Complex.I) negI_unit b t hbt).gate.mat
              (csApp (-Complex.I) negI_unit b t hbt).wires *ᵥ
            (embedOp (cxApp a b hab).gate.mat (cxApp a b hab).wires *ᵥ
              (embedOp (csApp Complex.I I_unit b t hbt).gate.mat
                (csApp Complex.I I_unit b t hbt).wires *ᵥ w)))) =
      fun y => (if y a && y b && y t then -1 else 1) * w y := by
    intro w
    funext y
    rw [csApp_mulVec, cx_mulVec, csApp_mulVec, cx_mulVec, csApp_mulVec]
    have hba : b ≠ a := hab.symm
    have htb : t ≠ b := hbt.symm
    have e : Function.update (Function.update y b (xor (y b) (y a))) b
        (xor ((Function.update y b (xor (y b) (y a))) b)
          ((Function.update y b (xor (y b) (y a))) a)) = y := by
      rw [Function.update_self, Function.update_of_ne hab, Function.update_idem]
      have : xor (xor (y b) (y a)) (y a) = y b := by cases y a <;> cases y b <;> rfl
      rw [this, Function.update_eq_self]
    rw [e, Function.update_self, Function.update_of_ne htb, ← mul_assoc, ← mul_assoc]
    congr 1
    cases y a <;> cases y b <;> cases y t <;> simp
  rw [mid w]
  funext y
  rw [hApp_mulVec]
  subst hw
  simp only [hApp_mulVec, Function.update_self, Function.update_idem,
    Function.update_of_ne hat, Function.update_of_ne hbt]
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have key : ∀ (p q r : Bool) (f : Bool → ℂ),
      ∑ c : Bool, QAlgorithms.hadamard r c * ((if p && q && c then (-1 : ℂ) else 1) *
        ∑ d : Bool, QAlgorithms.hadamard c d * f d) = f (xor r (p && q)) := by
    intro p q r f
    have h3 : ∀ z : ℂ, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * z) = 2⁻¹ * z :=
      fun z => by rw [← mul_assoc, h2]
    cases p <;> cases q <;> cases r <;>
      simp [Fintype.sum_bool, QAlgorithms.hadamard, mul_add, mul_left_comm, h3, h2] <;> ring
  exact key (y a) (y b) (y t) (fun d => v (Function.update y t d))

/-! ## Netlist simulation -/

/-- The value of an optional source wire. -/
def srcVal {n : ℕ} (s : Option (Fin n)) (y : Qubits n) : Bool :=
  match s with
  | none => false
  | some a => y a

lemma srcVal_ignores {n : ℕ} (s : Option (Fin n)) (t : Fin n) (hs : s ≠ some t) :
    Ignores (srcVal s) t := by
  intro y b
  cases s with
  | none => rfl
  | some a =>
    have : a ≠ t := fun e => hs (by rw [e])
    simp [srcVal, Function.update_of_ne this]

lemma exists_copy {n : ℕ} (s : Option (Fin n)) (t : Fin n) (hs : s ≠ some t) :
    ∃ c : QCircuit n, c.length ≤ 1 ∧ XorsInto c t (srcVal s) := by
  cases s with
  | none => exact ⟨[], by simp, XorsInto.nil t⟩
  | some a =>
    have : a ≠ t := fun e => hs (by rw [e])
    exact ⟨[cxApp a t this], by simp, cxApp_xors a t this⟩

lemma exists_and {n : ℕ} (s s' : Option (Fin n)) (t : Fin n) (hs : s ≠ some t)
    (hs' : s' ≠ some t) :
    ∃ c : QCircuit n, c.length ≤ 7 ∧ XorsInto c t (fun y => srcVal s y && srcVal s' y) := by
  cases s with
  | none => exact ⟨[], by simp, by simpa [srcVal] using XorsInto.nil t⟩
  | some a =>
    cases s' with
    | none => exact ⟨[], by simp, by simpa [srcVal] using XorsInto.nil t⟩
    | some b =>
      have ha : a ≠ t := fun e => hs (by rw [e])
      have hb : b ≠ t := fun e => hs' (by rw [e])
      by_cases hab : a = b
      · subst hab
        exact ⟨[cxApp a t ha], by simp, by simpa [srcVal] using cxApp_xors a t ha⟩
      · exact ⟨toffoli a b t hab ha hb, by simp [toffoli], toffoli_xors a b t hab ha hb⟩

/-- One gate of a netlist, written into the wire `t`. `ref u` is the wire holding the value of the
earlier gate `u`, and `iw` the input wires. -/
lemma exists_gate {n nx : ℕ} (iw : Fin nx → Fin n) (ref : ℕ → Option (Fin n)) (t : Fin n)
    (hi : ∀ i, iw i ≠ t) (hr : ∀ u, ref u ≠ some t) (g : MIPRE.SAT.Gate) :
    ∃ (c : QCircuit n) (h : Qubits n → Bool), c.length ≤ 9 ∧ XorsInto c t h ∧ Ignores h t ∧
      ∀ (y : Qubits n) (x : ℕ → Bool) (vs : List Bool),
        (∀ i, x i = if hh : i < nx then y (iw ⟨i, hh⟩) else false) →
        (∀ u, vs.getD u false = srcVal (ref u) y) → h y = g.eval x vs := by
  cases g with
  | input i =>
    have hs : (if hh : i < nx then some (iw ⟨i, hh⟩) else none) ≠ some t := by
      split_ifs
      · simpa using hi _
      · simp
    obtain ⟨c, hc, hx⟩ := exists_copy _ t hs
    refine ⟨c, _, by omega, hx, srcVal_ignores _ t hs, fun y x vs hxx _ => ?_⟩
    simp only [MIPRE.SAT.Gate.eval, hxx]
    split_ifs <;> rfl
  | const b =>
    cases b
    · exact ⟨[], fun _ => false, by simp, XorsInto.nil t, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
    · exact ⟨[xApp t], fun _ => true, by simp, xApp_xors t, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  | and u v =>
    obtain ⟨c, hc, hx⟩ := exists_and _ _ t (hr u) (hr v)
    refine ⟨c, _, by omega, hx, fun y b => ?_, fun y x vs _ hv => ?_⟩
    · simp only [srcVal_ignores _ t (hr u) y b, srcVal_ignores _ t (hr v) y b]
    · simp only [MIPRE.SAT.Gate.eval, hv]
  | or u v =>
    obtain ⟨c, hc, hx⟩ := exists_and _ _ t (hr u) (hr v)
    obtain ⟨c1, hc1, hx1⟩ := exists_copy _ t (hr u)
    obtain ⟨c2, hc2, hx2⟩ := exists_copy _ t (hr v)
    have i1 := srcVal_ignores _ t (hr u)
    have i2 := srcVal_ignores _ t (hr v)
    have ia : Ignores (fun y => srcVal (ref u) y && srcVal (ref v) y) t := fun y b => by
      simp only [i1 y b, i2 y b]
    have iac : Ignores (fun y => xor (srcVal (ref u) y && srcVal (ref v) y) (srcVal (ref u) y)) t :=
      fun y b => by simp only [i1 y b, i2 y b]
    refine ⟨(c ++ c1) ++ c2, _, by simp only [List.length_append]; omega,
      (hx.append hx1 ia).append hx2 iac, fun y b => by simp only [i1 y b, i2 y b],
      fun y x vs _ hv => ?_⟩
    simp only [MIPRE.SAT.Gate.eval, hv]
    cases srcVal (ref u) y <;> cases srcVal (ref v) y <;> rfl
  | not u =>
    obtain ⟨c1, hc1, hx1⟩ := exists_copy _ t (hr u)
    have i1 := srcVal_ignores _ t (hr u)
    refine ⟨[xApp t] ++ c1, _, by simp only [List.length_append, List.length_singleton]; omega,
      (xApp_xors t).append hx1 (fun _ _ => rfl), fun y b => by simp only [i1 y b],
      fun y x vs _ hv => ?_⟩
    simp only [MIPRE.SAT.Gate.eval, hv]
    cases srcVal (ref u) y <;> rfl

/-- The input assignment read off the input wires. -/
def inpOf {n nx : ℕ} (iw : Fin nx → Fin n) (y : Qubits n) : ℕ → Bool :=
  fun i => if h : i < nx then y (iw ⟨i, h⟩) else false

/-- **Reversible netlist simulation.** A gate list is simulated by a circuit over `smallGates` of
size `≤ 9 · length`, writing the value of gate `k` into the fresh ancilla `aw k`. -/
theorem exists_sim {n nx : ℕ} (iw : Fin nx → Fin n) (gs : List MIPRE.SAT.Gate)
    (aw : Fin gs.length → Fin n) (haw : Function.Injective aw) (hd : ∀ i k, iw i ≠ aw k) :
    ∃ c : QCircuit n, c.length ≤ 9 * gs.length ∧
      ∀ y : Qubits n, (∀ k, y (aw k) = false) →
        ∃ y' : Qubits n, Maps c y y' ∧ (∀ a, (∀ k, aw k ≠ a) → y' a = y a) ∧
          ∀ k : Fin gs.length, y' (aw k) = (vals (inpOf iw y) gs).getD k false := by
  have main : ∀ m, m ≤ gs.length → ∃ c : QCircuit n, c.length ≤ 9 * m ∧
      ∀ y : Qubits n, (∀ k, y (aw k) = false) →
        ∃ y' : Qubits n, Maps c y y' ∧
          (∀ a, (∀ k : Fin gs.length, k.val < m → aw k ≠ a) → y' a = y a) ∧
          ∀ k : Fin gs.length, k.val < m →
            y' (aw k) = (vals (inpOf iw y) (gs.take m)).getD k false := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨[], by simp, fun y _ => ⟨y, Maps.nil y, fun _ _ => rfl, fun k hk => by omega⟩⟩
    | succ m ih =>
      intro hm
      have hml : m < gs.length := hm
      obtain ⟨c, hc, hcm⟩ := ih (by omega)
      let t := aw ⟨m, hml⟩
      let ref : ℕ → Option (Fin n) := fun u =>
        if h : u < m then some (aw ⟨u, by omega⟩) else none
      have hr : ∀ u, ref u ≠ some t := by
        intro u
        simp only [ref]
        split_ifs with h
        · intro e
          have := haw (Option.some.inj e)
          simp only [Fin.mk.injEq] at this
          omega
        · simp
      obtain ⟨d, h, hd9, hx, hig, hev⟩ := exists_gate iw ref t (fun i => hd i _) hr gs[m]
      refine ⟨c ++ d, by simp only [List.length_append]; omega, fun y hy => ?_⟩
      obtain ⟨y1, h1, h2, h3⟩ := hcm y hy
      refine ⟨_, h1.append (hx.maps hig y1), ?_, ?_⟩
      · intro a ha
        have hat : a ≠ t := fun e => ha ⟨m, hml⟩ (by simp) e.symm
        rw [Function.update_of_ne hat]
        exact h2 a (fun k hk => ha k (by omega))
      · have hlen : (vals (inpOf iw y) (gs.take m)).length = m := by
          rw [length_vals, List.length_take]; omega
        have htk : vals (inpOf iw y) (gs.take (m + 1)) =
            vals (inpOf iw y) (gs.take m) ++
              [gs[m].eval (inpOf iw y) (vals (inpOf iw y) (gs.take m))] := by
          rw [List.take_succ_eq_append_getElem hml, vals_snoc]
        have hy1t : y1 t = false := by
          rw [h2 t (fun k hk e => by
            have := haw e
            rw [this] at hk
            simp at hk)]
          exact hy _
        have hval : h y1 = gs[m].eval (inpOf iw y) (vals (inpOf iw y) (gs.take m)) := by
          refine hev y1 _ _ (fun i => ?_) (fun u => ?_)
          · simp only [inpOf]
            split_ifs with hi
            · exact (h2 _ (fun k _ => (hd _ k).symm)).symm
            · rfl
          · simp only [ref]
            split_ifs with hu
            · exact (h3 ⟨u, by omega⟩ hu).symm
            · rw [List.getD_eq_default _ _ (by omega)]; rfl
        intro k hk
        rw [htk]
        by_cases hkm : k.val < m
        · have hkt : aw k ≠ t := fun e => by
            have := haw e
            rw [this] at hkm
            simp at hkm
          rw [Function.update_of_ne hkt, h3 k hkm, List.getD_append _ _ _ _ (by omega)]
        · have hke : k = ⟨m, hml⟩ := Fin.ext (by simp only; omega)
          subst hke
          rw [List.getD_append_right _ _ _ _ (by simp only [hlen]; exact le_rfl)]
          simp only [hlen, Nat.sub_self, List.getD_cons_zero]
          rw [show aw ⟨m, hml⟩ = t from rfl, Function.update_self, hy1t, hval]
          simp
  obtain ⟨c, hc, h⟩ := main gs.length le_rfl
  refine ⟨c, hc, fun y hy => ?_⟩
  obtain ⟨y', h1, h2, h3⟩ := h y hy
  refine ⟨y', h1, fun a ha => h2 a (fun k _ => ha k), fun k => ?_⟩
  rw [h3 k k.2, List.take_length]

/-! ## Copying classical values into wires -/

lemma flipMask_iff {n : ℕ} (w : List (Fin n)) (x : Bits) (a : Fin n) :
    flipMask w x a = true ↔ ∃ i : ℕ, w[i]? = some a ∧ x[i]? = some true := by
  unfold flipMask
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨p, b⟩, hp, h⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hp
    exact ⟨i, (List.getElem?_zip_eq_some.1 hi)⟩
  · rintro ⟨i, h1, h2⟩
    refine ⟨(a, true), List.mem_iff_getElem?.2 ⟨i, ?_⟩, by simp⟩
    exact List.getElem?_zip_eq_some.2 ⟨h1, h2⟩

lemma flipMask_notMem {n : ℕ} (w : List (Fin n)) (x : Bits) (a : Fin n) (h : a ∉ w) :
    flipMask w x a = false := by
  rw [Bool.eq_false_iff, Ne, flipMask_iff]
  rintro ⟨i, h1, _⟩
  exact h (List.mem_of_getElem? h1)

lemma flipMask_cons {n : ℕ} (t : Fin n) (w : List (Fin n)) (v : Bool) (x : Bits) (a : Fin n) :
    flipMask (t :: w) (v :: x) a = (decide (t = a) && v || flipMask w x a) := by
  simp [flipMask]

/-- XOR the values of the sources `s` (a constant or a wire) into the distinct wires `w`. -/
theorem exists_xorLoad {n : ℕ} (w : List (Fin n)) (s : List (Bool ⊕ Fin n)) (hw : w.Nodup)
    (hs : ∀ a, Sum.inr a ∈ s → a ∉ w) :
    ∃ c : QCircuit n, c.length ≤ w.length ∧
      ∀ y : Qubits n,
        Maps c y (fun a => xor (y a) (flipMask w (s.map (Sum.elim id y)) a)) := by
  induction w generalizing s with
  | nil =>
    refine ⟨[], by simp, fun y => ?_⟩
    have : (fun a => xor (y a) (flipMask [] (s.map (Sum.elim id y)) a)) = y := by
      funext a; simp [flipMask]
    rw [this]; exact Maps.nil y
  | cons t w ih =>
    cases s with
    | nil =>
      refine ⟨[], by simp, fun y => ?_⟩
      have : (fun a => xor (y a) (flipMask (t :: w) (([] : List (Bool ⊕ Fin n)).map
          (Sum.elim id y)) a)) = y := by
        funext a; simp [flipMask]
      rw [this]; exact Maps.nil y
    | cons v s =>
      have ht : t ∉ w := (List.nodup_cons.1 hw).1
      obtain ⟨c, hc, hcm⟩ := ih s (List.nodup_cons.1 hw).2
        (fun a ha h => hs a (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ h))
      have gate : ∃ (d : QCircuit n) (h : Qubits n → Bool), d.length ≤ 1 ∧ XorsInto d t h ∧
          Ignores h t ∧ ∀ y, h y = Sum.elim id y v := by
        cases v with
        | inl b =>
          cases b
          · exact ⟨[], fun _ => false, by simp, XorsInto.nil t, fun _ _ => rfl, fun _ => rfl⟩
          · exact ⟨[xApp t], fun _ => true, by simp, xApp_xors t, fun _ _ => rfl, fun _ => rfl⟩
        | inr a =>
          have hat : a ≠ t := fun e => hs a (by simp) (by simp [e])
          exact ⟨[cxApp a t hat], fun y => y a, by simp, cxApp_xors a t hat,
            fun y b => by simp [Function.update_of_ne hat], fun _ => rfl⟩
      obtain ⟨d, h, hd, hx, hig, hv⟩ := gate
      refine ⟨d ++ c, by simp only [List.length_append, List.length_cons]; omega, fun y => ?_⟩
      have h1 := hx.maps hig y
      set y1 := Function.update y t (xor (y t) (h y)) with hy1
      have hsrc : s.map (Sum.elim id y1) = s.map (Sum.elim id y) := by
        refine List.map_congr_left fun q hq => ?_
        cases q with
        | inl b => rfl
        | inr a =>
          have : a ≠ t := fun e => hs a (List.mem_cons_of_mem _ hq) (by simp [e])
          simp [hy1, Function.update_of_ne this]
      have h2 := hcm y1
      rw [hsrc] at h2
      have e : (fun a => xor (y a) (flipMask (t :: w) ((v :: s).map (Sum.elim id y)) a)) =
          (fun a => xor (y1 a) (flipMask w (s.map (Sum.elim id y)) a)) := by
        funext a
        rw [List.map_cons, flipMask_cons, ← hv y]
        by_cases hat : a = t
        · subst hat
          rw [flipMask_notMem w _ a ht]
          simp [hy1]
        · simp [hy1, Function.update_of_ne hat, Ne.symm hat]
      rw [e]
      exact h1.append h2

/-! ## Running a circuit on a sub-register -/

/-- The vector on the big register that is `φ` on the wires `e` and the basis state `base`
elsewhere. -/
def lift {k n : ℕ} (e : Fin k ↪ Fin n) (base : Qubits n) (φ : Qubits k → ℂ) : Qubits n → ℂ :=
  fun y => if ∀ a, a ∉ Set.range e → y a = base a then φ (y ∘ e) else 0

lemma lift_extend {k n : ℕ} (e : Fin k ↪ Fin n) (base : Qubits n) (φ : Qubits k → ℂ)
    (z : Qubits k) : lift e base φ (Function.extend e z base) = φ z := by
  unfold lift
  have h : ∀ a, a ∉ Set.range e → Function.extend e z base a = base a :=
    fun a ha => Function.extend_apply' _ _ _ ha
  rw [if_pos h]
  congr 1
  funext b
  exact e.injective.extend_apply _ _ _

lemma eq_extend {k n : ℕ} (e : Fin k ↪ Fin n) (base y : Qubits n)
    (h : ∀ a, a ∉ Set.range e → y a = base a) : Function.extend e (y ∘ e) base = y := by
  funext a
  by_cases ha : a ∈ Set.range e
  · obtain ⟨b, rfl⟩ := ha
    exact e.injective.extend_apply _ _ _
  · rw [Function.extend_apply' _ _ _ ha, h a ha]

/-- A gate placed on the wires `e` of a bigger register. -/
def shiftGate {k n : ℕ} (e : Fin k ↪ Fin n) (g : GateApp smallGates k) : GateApp smallGates n :=
  ⟨g.gate, g.mem, g.wires.trans e⟩

lemma norm_lift {k n : ℕ} (e : Fin k ↪ Fin n) (base : Qubits n) (φ : Qubits k → ℂ) :
    ‖(WithLp.toLp 2 (lift e base φ) : EuclideanSpace ℂ (Qubits n))‖ =
      ‖(WithLp.toLp 2 φ : EuclideanSpace ℂ (Qubits k))‖ := by
  classical
  have key : ∑ y, ‖lift e base φ y‖ ^ 2 = ∑ z, ‖φ z‖ ^ 2 := by
    have hinj : Function.Injective (fun z : Qubits k => Function.extend e z base) := by
      intro a b h
      funext i
      have := congrFun h (e i)
      simpa [e.injective.extend_apply] using this
    rw [← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.image fun z : Qubits k => Function.extend e z base)),
      Finset.sum_image (fun a _ b _ h => hinj h)]
    · simp only [lift_extend]
    · intro y _ hy
      have : ¬ ∀ a, a ∉ Set.range e → y a = base a := fun h =>
        hy (Finset.mem_image.2 ⟨y ∘ e, Finset.mem_univ _, eq_extend e base y h⟩)
      have h0 : lift e base φ y = 0 := if_neg this
      rw [h0]; simp
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  exact congrArg Real.sqrt key

/-! ## Precomposition of a distinguisher -/

lemma loadX_mulVec {n : ℕ} (w : List (Fin n)) (x : Bits) (v : Qubits n → ℂ) (y : Qubits n) :
    (loadX w x *ᵥ v) y = v (fun a => xor (y a) (flipMask w x a)) := by
  have hf : Function.Involutive (fun z : Qubits n => fun a => xor (z a) (flipMask w x a)) := by
    intro z; funext a; simp
  exact permMat_mulVec _ hf v y

/-! ## Wirings: strings whose bits are constants or bits of a netlist output -/

theorem net_rewire {F : (ℕ → Bool) → List Bool} {s : ℕ} (hF : Net F s) (l : List (Bool ⊕ ℕ)) :
    Net (fun x => l.map (Sum.elim id (fun i => (F x).getD i false))) (s + 2) := by
  obtain ⟨gs, ps, h1, h2, h3⟩ := hF
  have hv : ∀ x : ℕ → Bool, vals x (gs ++ [.const false, .const true]) =
      vals x gs ++ [false, true] := by
    intro x
    have e : gs ++ [MIPRE.SAT.Gate.const false, .const true] =
        (gs ++ [.const false]) ++ [.const true] := by simp
    rw [e, vals_snoc, vals_snoc]
    simp [MIPRE.SAT.Gate.eval]
  have hz : ∀ x : ℕ → Bool, (vals x gs ++ [false, true]).getD gs.length false = false := by
    intro x
    rw [List.getD_append_right _ _ _ _ (by rw [length_vals]), length_vals, Nat.sub_self]
    rfl
  have ho : ∀ x : ℕ → Bool, (vals x gs ++ [false, true]).getD (gs.length + 1) false = true := by
    intro x
    rw [List.getD_append_right _ _ _ _ (by rw [length_vals]; omega), length_vals,
      Nat.add_sub_cancel_left]
    rfl
  refine ⟨gs ++ [.const false, .const true],
    l.map (Sum.elim (fun b => if b then gs.length + 1 else gs.length)
      (fun i => ps.getD i gs.length)), by simp; omega, ?_, fun x => ?_⟩
  · intro p hp
    obtain ⟨q, _, rfl⟩ := List.mem_map.1 hp
    simp only [List.length_append, List.length_cons, List.length_nil]
    cases q with
    | inl b => cases b <;> simp
    | inr i =>
      simp only [Sum.elim_inr]
      by_cases hi : i < ps.length
      · rw [List.getD_eq_getElem _ _ hi]
        have := h2 _ (List.getElem_mem hi)
        omega
      · rw [List.getD_eq_default _ _ (by omega)]; omega
  · rw [List.map_map]
    refine List.map_congr_left fun q _ => ?_
    simp only [Function.comp, hv]
    cases q with
    | inl b =>
      cases b
      · exact (hz x).symm
      · exact (ho x).symm
    | inr i =>
      simp only [Sum.elim_inr, h3 x]
      by_cases hi : i < ps.length
      · have hlt : ps[i] < (vals x gs).length := by
          rw [length_vals]; exact h2 _ (List.getElem_mem hi)
        rw [List.getD_eq_getElem ps _ hi, List.getD_append _ _ _ _ hlt,
          List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]
      · rw [List.getD_eq_default ps _ (by omega), hz,
          List.getD_eq_default _ _ (by simpa using hi)]

/-- The first `n` input bits. -/
theorem net_inputs (n : ℕ) : Net (fun x => List.ofFn (fun i : Fin n => x i)) n :=
  (Net.ofFn (fun (i : Fin n) x => x i) 1 (fun i => Net.input i)).mono (by omega)

/-- Every bit of `f a` is a constant or a fixed bit of `V a`, uniformly in `a`. -/
def Wired {α : Type} (V : α → ℕ → Bool) (f : α → Bits) : Prop :=
  ∃ l : List (Bool ⊕ ℕ), ∀ a, f a = l.map (Sum.elim id (V a))

lemma Wired.const {α : Type} (V : α → ℕ → Bool) (s : Bits) : Wired V (fun _ => s) :=
  ⟨s.map Sum.inl, fun a => by simp⟩

lemma Wired.append {α : Type} {V : α → ℕ → Bool} {f g : α → Bits} (hf : Wired V f)
    (hg : Wired V g) : Wired V (fun a => f a ++ g a) := by
  obtain ⟨l, hl⟩ := hf
  obtain ⟨l', hl'⟩ := hg
  exact ⟨l ++ l', fun a => by simp [hl a, hl' a]⟩

lemma Wired.vars {α : Type} {V : α → ℕ → Bool} {f : α → Bits} (L : ℕ) (idx : Fin L → ℕ)
    (h : ∀ a, f a = List.ofFn (fun i => V a (idx i))) : Wired V f :=
  ⟨List.ofFn fun i => Sum.inr (idx i), fun a => by
    rw [h a, List.map_ofFn]; rfl⟩

lemma Wired.packOne {α : Type} {V : α → ℕ → Bool} {f : α → Bits} (hf : Wired V f) :
    Wired V (fun a => TightPQRepetition.Main.packOne (f a)) := by
  obtain ⟨l, hl⟩ := hf
  refine ⟨l.flatMap (fun q => [Sum.inl true, q]) ++ [Sum.inl false], fun a => ?_⟩
  simp [TightPQRepetition.Main.packOne, hl a, List.map_flatMap, List.flatMap_map]

lemma Wired.pack {α ι : Type} {V : α → ℕ → Bool} (l : List ι) (f : ι → α → Bits)
    (hf : ∀ i ∈ l, Wired V (f i)) :
    Wired V (fun a => TightPQRepetition.Main.pack (l.map fun i => f i a)) := by
  induction l with
  | nil => exact Wired.const V []
  | cons i l ih =>
    have h := (hf i (by simp)).packOne.append (ih fun j hj => hf j (by simp [hj]))
    have e : (fun a => TightPQRepetition.Main.pack ((i :: l).map fun i => f i a)) =
        fun a => TightPQRepetition.Main.packOne (f i a) ++
          TightPQRepetition.Main.pack (l.map fun i => f i a) := by
      funext a; simp [TightPQRepetition.Main.pack]
    rw [e]; exact h

end TightPQRepetition.Main.Dev.Rev
end

section
set_option autoImplicit false

/-! Lemma 3.5, quantum single copy: registers, partial traces, Kraus maps, trace norm. -/

namespace TightPQRepetition.Main.Dev.L35Q

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Prob
  TightPQRepetition.Main.Dev.Rev
open scoped Kronecker ComplexOrder

/-! ## Splitting a register -/

/-- The wires outside `r`. -/
abbrev Compl {k N : ℕ} (r : Fin k ↪ Fin N) := {a : Fin N // a ∉ Set.range r}

noncomputable instance {k N : ℕ} (r : Fin k ↪ Fin N) : Fintype (Compl r) := Fintype.ofFinite _

noncomputable instance {k N : ℕ} (r : Fin k ↪ Fin N) : DecidableEq (Compl r) := Classical.decEq _

noncomputable def glue {k N : ℕ} (r : Fin k ↪ Fin N) (y : Qubits k) (g : Compl r → Bool) :
    Qubits N :=
  fun a => by
    classical
    exact if h : a ∈ Set.range r then y h.choose else g ⟨a, h⟩

lemma glue_on {k N : ℕ} (r : Fin k ↪ Fin N) (y : Qubits k) (g : Compl r → Bool) (i : Fin k) :
    glue r y g (r i) = y i := by
  have h : r i ∈ Set.range r := ⟨i, rfl⟩
  unfold glue
  rw [dif_pos h]
  exact congrArg y (r.injective h.choose_spec)

lemma glue_off {k N : ℕ} (r : Fin k ↪ Fin N) (y : Qubits k) (g : Compl r → Bool) (a : Fin N)
    (h : a ∉ Set.range r) : glue r y g a = g ⟨a, h⟩ := by
  unfold glue
  rw [dif_neg h]

lemma glue_comp {k N : ℕ} (r : Fin k ↪ Fin N) (y : Qubits k) (g : Compl r → Bool) :
    glue r y g ∘ r = y := funext fun i => glue_on r y g i

lemma glue_self {k N : ℕ} (r : Fin k ↪ Fin N) (v : Qubits N) :
    glue r (v ∘ r) (fun a => v a.1) = v := by
  funext a
  by_cases h : a ∈ Set.range r
  · obtain ⟨i, rfl⟩ := h
    rw [glue_on]; rfl
  · rw [glue_off _ _ _ _ h]

noncomputable def splitEquiv {k N : ℕ} (r : Fin k ↪ Fin N) :
    Qubits k × (Compl r → Bool) ≃ Qubits N where
  toFun p := glue r p.1 p.2
  invFun v := (v ∘ r, fun a => v a.1)
  left_inv p := by
    refine Prod.ext (glue_comp _ _ _) (funext fun a => ?_)
    exact glue_off _ _ _ _ a.2
  right_inv v := glue_self r v

lemma sum_split {k N : ℕ} {β : Type*} [AddCommMonoid β] (r : Fin k ↪ Fin N) (F : Qubits N → β) :
    ∑ v, F v = ∑ y : Qubits k, ∑ g : Compl r → Bool, F (glue r y g) := by
  rw [← Equiv.sum_comp (splitEquiv r), Fintype.sum_prod_type]
  rfl

lemma sum_glue {k N : ℕ} {β : Type*} [AddCommMonoid β] (r : Fin k ↪ Fin N) (y : Qubits k)
    (F : Qubits N → β) :
    ∑ g : Compl r → Bool, F (glue r y g) = ∑ v : Qubits N, if v ∘ r = y then F v else 0 := by
  rw [sum_split r]
  simp only [glue_comp]
  rw [Finset.sum_eq_single y]
  · simp
  · intro b _ hb; simp [hb]
  · simp

lemma sum_glue_trans {k w N : ℕ} {β : Type*} [AddCommMonoid β] (p : Fin k ↪ Fin w)
    (s : Fin w ↪ Fin N) (y : Qubits k) (F : Qubits N → β) :
    ∑ g : Compl (p.trans s) → Bool, F (glue (p.trans s) y g) =
      ∑ e : Compl p → Bool, ∑ f : Compl s → Bool, F (glue s (glue p y e) f) := by
  rw [sum_glue, sum_split s, Finset.sum_comm,
    Finset.sum_comm (s := (Finset.univ : Finset (Compl p → Bool)))]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [sum_glue p y (fun u => F (glue s u f))]
  refine Finset.sum_congr rfl fun u _ => ?_
  have : glue s u f ∘ (p.trans s) = u ∘ p := by
    funext i
    exact glue_on s u f (p i)
  rw [this]

lemma extend_glue {w N : ℕ} (s : Fin w ↪ Fin N) (u u' : Qubits w) (f : Compl s → Bool) :
    Function.extend s u' (glue s u f) = glue s u' f := by
  funext a
  by_cases h : a ∈ Set.range s
  · obtain ⟨i, rfl⟩ := h
    rw [s.injective.extend_apply, glue_on]
  · rw [Function.extend_apply' _ _ _ h, glue_off _ _ _ _ h, glue_off _ _ _ _ h]

lemma ext_emb {k N : ℕ} (e : Fin k ↪ Fin N) (y : Qubits k) (v : Qubits N) (i : Fin k) :
    Function.extend (⇑e) y v (e i) = y i := e.injective.extend_apply y v i

lemma ext_not {k N : ℕ} (e : Fin k ↪ Fin N) (y : Qubits k) (v : Qubits N) (a : Fin N)
    (h : ∀ i, e i ≠ a) : Function.extend (⇑e) y v a = v a :=
  Function.extend_apply' y v a (fun ⟨i, hi⟩ => h i hi)

/-! ## Partial trace of `|ψ⟩⟨χ|` -/

noncomputable def red {k N : ℕ} (r : Fin k ↪ Fin N) (ψ χ : Qubits N → ℂ) :
    Matrix (Qubits k) (Qubits k) ℂ :=
  Matrix.of fun y y' => ∑ g : Compl r → Bool, ψ (glue r y g) * star (χ (glue r y' g))

lemma red_apply_sum {k N : ℕ} (r : Fin k ↪ Fin N) (ψ χ : Qubits N → ℂ) (y y' : Qubits k) :
    red r ψ χ y y' = ∑ g : Compl r → Bool, ψ (glue r y g) * star (χ (glue r y' g)) := rfl

lemma red_posSemidef {k N : ℕ} (r : Fin k ↪ Fin N) (ψ : Qubits N → ℂ) :
    (red r ψ ψ).PosSemidef := by
  have : red r ψ ψ = (Matrix.of fun y g => ψ (glue r y g)) *
      (Matrix.of fun y g => ψ (glue r y g))ᴴ := by
    ext y y'
    simp [red, Matrix.mul_apply]
  rw [this]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- The squared norm of a vector. -/
noncomputable def nsq {N : ℕ} (ψ : Qubits N → ℂ) : ℝ := ∑ v, ‖ψ v‖ ^ 2

lemma norm_sq_eq_nsq {N : ℕ} (ψ : EuclideanSpace ℂ (Qubits N)) :
    ‖ψ‖ ^ 2 = nsq (WithLp.ofLp ψ) := by
  rw [EuclideanSpace.norm_sq_eq]
  rfl

lemma red_trace {k N : ℕ} (r : Fin k ↪ Fin N) (ψ : Qubits N → ℂ) :
    (red r ψ ψ).trace = (nsq ψ : ℂ) := by
  have : (nsq ψ : ℂ) = ∑ v, ψ v * star (ψ v) := by
    unfold nsq
    push_cast
    refine Finset.sum_congr rfl fun v _ => ?_
    exact (Complex.mul_conj' (ψ v)).symm
  rw [this, sum_split r]
  rfl

/-! ## The main lemma: a quantum algorithm run on a sub-register -/

/-- The value of a non-quantum-input wire at the start of `A`. -/
noncomputable def padV {cl a b : ℕ} (A : QAlg cl a b) (x : Qubits cl) (i : Fin A.w) : Bool := by
  classical
  exact if h : ∃ t : Fin cl, A.inW (Fin.castAdd a t) = i then x h.choose else false

/-- The initial basis state of `A`. -/
noncomputable def initV {cl a b : ℕ} (A : QAlg cl a b) (x : Qubits cl) (z : Qubits a) :
    Qubits A.w := by
  classical
  exact fun i => if h : ∃ j, A.inW j = i then Fin.append x z h.choose else false

lemma initV_inW {cl a b : ℕ} (A : QAlg cl a b) (x : Qubits cl) (z : Qubits a) (j : Fin (cl + a)) :
    initV A x z (A.inW j) = Fin.append x z j := by
  have h : ∃ j', A.inW j' = A.inW j := ⟨j, rfl⟩
  unfold initV
  rw [dif_pos h, A.inW.injective h.choose_spec]

lemma initV_other {cl a b : ℕ} (A : QAlg cl a b) (x : Qubits cl) (z : Qubits a) (i : Fin A.w)
    (h : ∀ t : Fin a, A.inW (Fin.natAdd cl t) ≠ i) : initV A x z i = padV A x i := by
  by_cases h1 : ∃ j, A.inW j = i
  · obtain ⟨j, rfl⟩ := h1
    rw [initV_inW]
    unfold padV
    induction j using Fin.addCases with
    | left t =>
      have h2 : ∃ t' : Fin cl, A.inW (Fin.castAdd a t') = A.inW (Fin.castAdd a t) := ⟨t, rfl⟩
      rw [dif_pos h2, Fin.append_left]
      have := Fin.castAdd_injective _ _ (A.inW.injective h2.choose_spec)
      rw [this]
    | right t => exact absurd rfl (h t)
  · have h2 : ¬ ∃ t' : Fin cl, A.inW (Fin.castAdd a t') = i := fun ⟨t, ht⟩ => h1 ⟨_, ht⟩
    unfold initV padV
    rw [dif_neg h1, dif_neg h2]

lemma initV_eq_of {cl a b : ℕ} (A : QAlg cl a b) (x : Qubits cl) (u : Qubits A.w)
    (h : ∀ i, (∀ t : Fin a, A.inW (Fin.natAdd cl t) ≠ i) → u i = padV A x i) :
    u = initV A x (fun t => u (A.inW (Fin.natAdd cl t))) := by
  funext i
  by_cases h1 : ∃ t : Fin a, A.inW (Fin.natAdd cl t) = i
  · obtain ⟨t, rfl⟩ := h1
    rw [initV_inW, Fin.append_right]
  · have h2 := fun t => (not_exists.1 h1 t)
    rw [h i h2, initV_other A x _ i h2]

lemma initV_injective {cl a b : ℕ} (A : QAlg cl a b) (x : Qubits cl) :
    Function.Injective (initV A x) := fun z z' h => by
  funext t
  have := congrFun h (A.inW (Fin.natAdd cl t))
  simpa [initV_inW] using this

lemma channel_op {cl a b : ℕ} (A : QAlg cl a b) (x : Qubits cl) (e : Compl A.outW → Bool)
    (y : Qubits b) (z : Qubits a) :
    (A.channel x).op e y z = A.circ.unitary (glue A.outW y e) (initV A x z) := by
  classical
  show (∑ v : Qubits A.w, _) = _
  rw [Finset.sum_eq_single (glue A.outW y e)]
  · rw [if_pos]
    · rfl
    · exact ⟨fun i => glue_on _ _ _ _, fun i => glue_off _ _ _ _ i.2⟩
  · intro v _ hv
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply hv
    funext i
    by_cases h : i ∈ Set.range A.outW
    · obtain ⟨j, rfl⟩ := h
      rw [glue_on]; exact h1 j
    · rw [glue_off _ _ _ _ h]; exact h2 ⟨i, h⟩
  · simp

/-- The Kraus operators of `A` in canonical form. -/
noncomputable def kop {cl a b : ℕ} (A : QAlg cl a b) (x : Qubits cl) (e : Compl A.outW → Bool) :
    Matrix (Qubits b) (Qubits a) ℂ :=
  Matrix.of fun y z => A.circ.unitary (glue A.outW y e) (initV A x z)

lemma channel_apply {cl a b : ℕ} (A : QAlg cl a b) (x : Qubits cl)
    (ρ : Matrix (Qubits a) (Qubits a) ℂ) :
    (A.channel x).apply ρ = ∑ e : Compl A.outW → Bool, kop A x e * ρ * (kop A x e)ᴴ := by
  have key : ∀ e : Compl A.outW → Bool, (A.channel x).op e = kop A x e := fun e => by
    ext y z
    exact channel_op A x e y z
  unfold Kraus.apply
  refine Finset.sum_congr (by ext e; simp; exact Finset.mem_univ (α := Compl A.outW → Bool) e) fun e _ => ?_
  show (A.channel x).op e * ρ * ((A.channel x).op e)ᴴ = _
  rw [key e]

lemma kop_complete {cl a b : ℕ} (A : QAlg cl a b) (x : Qubits cl) :
    ∑ e : Compl A.outW → Bool, (kop A x e)ᴴ * kop A x e = 1 := by
  ext z z'
  have hU : (A.circ.unitary)ᴴ * A.circ.unitary = 1 :=
    Matrix.mem_unitaryGroup_iff'.1 (circuit_unitary A.circ)
  have h := congrFun (congrFun hU (initV A x z)) (initV A x z')
  rw [Matrix.mul_apply] at h
  rw [sum_split A.outW, Finset.sum_comm] at h
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, kop, Matrix.of_apply]
  simp only [Matrix.conjTranspose_apply] at h
  rw [h, Matrix.one_apply, Matrix.one_apply]
  exact if_congr (initV_injective A x).eq_iff rfl rfl

/-- The circuit of `A` placed on the wires `s`. -/
noncomputable def onWires {k N : ℕ} (c : QCircuit k) (s : Fin k ↪ Fin N) : QCircuit N :=
  c.map (shiftGate s)

lemma onWires_mulVec {k N : ℕ} (c : QCircuit k) (s : Fin k ↪ Fin N) (ψ : Qubits N → ℂ)
    (v : Qubits N) :
    ((onWires c s).unitary *ᵥ ψ) v =
      (c.unitary *ᵥ fun u => ψ (Function.extend s u v)) (v ∘ s) := by
  have hc : ∀ (u : Qubits k) (y : Qubits N), Function.extend s u y ∘ s = u := fun u y =>
    funext fun i => s.injective.extend_apply u y i
  have hext : ∀ (u u' : Qubits k) (y : Qubits N),
      Function.extend s u' (Function.extend s u y) = Function.extend s u' y := by
    intro u u' y
    funext a
    by_cases h : a ∈ Set.range s
    · obtain ⟨i, rfl⟩ := h
      rw [s.injective.extend_apply, s.injective.extend_apply]
    · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h,
        Function.extend_apply' _ _ _ h]
  induction c generalizing ψ v with
  | nil =>
    have e : Function.extend s (v ∘ s) v = v := by
      funext a
      by_cases h : a ∈ Set.range s
      · obtain ⟨i, rfl⟩ := h
        rw [s.injective.extend_apply]; rfl
      · rw [Function.extend_apply' _ _ _ h]
    simp [onWires, unitary_nil, e]
  | cons g c ih =>
    have gate : ∀ (φ : Qubits N → ℂ) (y : Qubits N),
        (embedOp (shiftGate s g).gate.mat (shiftGate s g).wires *ᵥ φ) y =
          (embedOp g.gate.mat g.wires *ᵥ fun u => φ (Function.extend s u y)) (y ∘ s) := by
      intro φ y
      have h := embedOp_mulVec g.gate.mat (g.wires.trans s) φ y
      refine h.trans ?_
      rw [embedOp_mulVec]
      refine Finset.sum_congr rfl fun t _ => ?_
      refine congrArg₂ (· * ·) rfl (congrArg φ ?_)
      funext a
      by_cases ha : a ∈ Set.range s
      · obtain ⟨i, rfl⟩ := ha
        refine Eq.trans ?_ (ext_emb s (Function.extend (⇑g.wires) t (y ∘ s)) y i).symm
        by_cases hi : i ∈ Set.range g.wires
        · obtain ⟨j, rfl⟩ := hi
          rw [ext_emb g.wires]
          exact ext_emb (g.wires.trans s) t y j
        · rw [ext_not g.wires _ _ _ (fun j hj => hi ⟨j, hj⟩)]
          exact (ext_not (g.wires.trans s) t y (s i) (fun j hj => hi ⟨j, s.injective hj⟩)).trans rfl
      · rw [ext_not s _ _ _ (fun j hj => ha ⟨j, hj⟩)]
        exact ext_not (g.wires.trans s) t y a (fun j hj => ha ⟨g.wires j, hj⟩)
    have e : onWires (g :: c) s = shiftGate s g :: onWires c s := rfl
    rw [e, unitary_cons, unitary_cons, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih]
    congr 2
    funext u
    rw [gate, hc]
    simp only [hext]

lemma onWires_glue {k N : ℕ} (c : QCircuit k) (s : Fin k ↪ Fin N) (ψ : Qubits N → ℂ)
    (u : Qubits k) (f : Compl s → Bool) :
    ((onWires c s).unitary *ᵥ ψ) (glue s u f) =
      ∑ u' : Qubits k, c.unitary u u' * ψ (glue s u' f) := by
  rw [onWires_mulVec, glue_comp]
  simp only [extend_glue]
  rfl

theorem red_run {cl a b N : ℕ} (A : QAlg cl a b) (x : Qubits cl) (s : Fin A.w ↪ Fin N)
    (r : Fin a ↪ Fin N) (hr : ∀ i, r i = s (A.inW (Fin.natAdd cl i)))
    (o : Fin b ↪ Fin N) (ho : ∀ i, o i = s (A.outW i)) (ψ χ : Qubits N → ℂ)
    (hψ : ∀ v, ψ v ≠ 0 → ∀ i, (∀ t : Fin a, A.inW (Fin.natAdd cl t) ≠ i) → v (s i) = padV A x i)
    (hχ : ∀ v, χ v ≠ 0 → ∀ i, (∀ t : Fin a, A.inW (Fin.natAdd cl t) ≠ i) → v (s i) = padV A x i) :
    red o ((onWires A.circ s).unitary *ᵥ ψ) ((onWires A.circ s).unitary *ᵥ χ) =
      (A.channel x).apply (red r ψ χ) := by
  classical
  let qin : Fin a ↪ Fin A.w := ⟨fun i => A.inW (Fin.natAdd cl i),
    fun i j h => Fin.natAdd_injective _ _ (A.inW.injective h)⟩
  have er : r = qin.trans s := by
    ext i
    exact congrArg Fin.val (hr i)
  have eo : o = A.outW.trans s := by
    ext i
    exact congrArg Fin.val (ho i)
  have collapse : ∀ (φ : Qubits N → ℂ),
      (∀ v, φ v ≠ 0 → ∀ i, (∀ t : Fin a, A.inW (Fin.natAdd cl t) ≠ i) → v (s i) = padV A x i) →
      ∀ (u : Qubits A.w) (f : Compl s → Bool),
        ((onWires A.circ s).unitary *ᵥ φ) (glue s u f) =
          ∑ z : Qubits a, A.circ.unitary u (initV A x z) * φ (glue s (initV A x z) f) := by
    intro φ hφ u f
    rw [onWires_glue]
    symm
    rw [← Finset.sum_image (s := Finset.univ) (g := initV A x)
      (f := fun u' => A.circ.unitary u u' * φ (glue s u' f))
      (fun _ _ _ _ h => initV_injective A x h)]
    refine Finset.sum_subset (Finset.subset_univ _) fun u' _ hu' => ?_
    by_contra h
    have hφ' : φ (glue s u' f) ≠ 0 := right_ne_zero_of_mul h
    apply hu'
    refine Finset.mem_image.2 ⟨fun t => u' (A.inW (Fin.natAdd cl t)), Finset.mem_univ _, ?_⟩
    refine (initV_eq_of A x u' fun i hi => ?_).symm
    have := hφ _ hφ' i hi
    rwa [glue_on] at this
  have hred : ∀ z z' : Qubits a, red r ψ χ z z' =
      ∑ f : Compl s → Bool, ψ (glue s (initV A x z) f) * star (χ (glue s (initV A x z') f)) := by
    intro z z'
    subst er
    rw [red_apply_sum]
    -- rewrite the sum over the complement of `qin.trans s`
    have key : ∀ g : Compl (qin.trans s) → Bool,
        ψ (glue (qin.trans s) z g) * star (χ (glue (qin.trans s) z' g)) =
          (fun v => ψ v * star (χ (Function.extend (qin.trans s) z' v)))
            (glue (qin.trans s) z g) := by
      intro g
      simp only [extend_glue]
    simp only [key]
    rw [sum_glue_trans qin s z
      (fun v => ψ v * star (χ (Function.extend (qin.trans s) z' v)))]
    have ext2 : ∀ (e : Compl qin → Bool) (f : Compl s → Bool),
        Function.extend (qin.trans s) z' (glue s (glue qin z e) f) =
          glue s (glue qin z' e) f := by
      intro e f
      funext v
      by_cases h : v ∈ Set.range s
      · obtain ⟨i, rfl⟩ := h
        rw [glue_on]
        by_cases hi : i ∈ Set.range qin
        · obtain ⟨t, rfl⟩ := hi
          rw [glue_on]
          exact ext_emb (qin.trans s) _ _ t
        · rw [ext_not (qin.trans s) _ _ _ (fun t ht => hi ⟨t, s.injective ht⟩), glue_on,
            glue_off _ _ _ _ hi, glue_off _ _ _ _ hi]
      · rw [ext_not (qin.trans s) _ _ _ (fun t ht => h ⟨qin t, ht⟩), glue_off _ _ _ _ h,
          glue_off _ _ _ _ h]
    simp only [ext2]
    let e0 : Compl qin → Bool := fun i => padV A x i.1
    have he0 : ∀ z : Qubits a, glue qin z e0 = initV A x z := by
      intro z
      funext i
      by_cases hi : i ∈ Set.range qin
      · obtain ⟨t, rfl⟩ := hi
        rw [glue_on]
        exact ((initV_inW A x z (Fin.natAdd cl t)).trans (Fin.append_right _ _ _)).symm
      · rw [glue_off _ _ _ _ hi, initV_other A x z i (fun t ht => hi ⟨t, ht⟩)]
    rw [Finset.sum_eq_single e0]
    · simp only [he0]
    · intro e _ he
      refine Finset.sum_eq_zero fun f _ => ?_
      by_contra h
      have hψ' := left_ne_zero_of_mul h
      apply he
      funext ⟨i, hi⟩
      have := hψ _ hψ' i (fun t ht => hi ⟨t, ht⟩)
      rwa [glue_on, glue_off _ _ _ _ hi] at this
    · simp
  ext y y'
  rw [channel_apply, red_apply_sum]
  subst eo
  have key : ∀ g : Compl (A.outW.trans s) → Bool,
      ((onWires A.circ s).unitary *ᵥ ψ) (glue (A.outW.trans s) y g) *
          star (((onWires A.circ s).unitary *ᵥ χ) (glue (A.outW.trans s) y' g)) =
        (fun v => ((onWires A.circ s).unitary *ᵥ ψ) v *
          star (((onWires A.circ s).unitary *ᵥ χ) (Function.extend (A.outW.trans s) y' v)))
            (glue (A.outW.trans s) y g) := by
    intro g
    simp only [extend_glue]
  simp only [key]
  rw [sum_glue_trans A.outW s y (fun v => ((onWires A.circ s).unitary *ᵥ ψ) v *
    star (((onWires A.circ s).unitary *ᵥ χ) (Function.extend (A.outW.trans s) y' v)))]
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  have ext3 : ∀ f : Compl s → Bool,
      Function.extend (A.outW.trans s) y' (glue s (glue A.outW y e) f) =
        glue s (glue A.outW y' e) f := by
    intro f
    funext v
    by_cases h : v ∈ Set.range s
    · obtain ⟨i, rfl⟩ := h
      rw [glue_on]
      by_cases hi : i ∈ Set.range A.outW
      · obtain ⟨t, rfl⟩ := hi
        rw [glue_on]
        exact ext_emb (A.outW.trans s) _ _ t
      · rw [ext_not (A.outW.trans s) _ _ _ (fun t ht => hi ⟨t, s.injective ht⟩), glue_on,
          glue_off _ _ _ _ hi, glue_off _ _ _ _ hi]
    · rw [ext_not (A.outW.trans s) _ _ _ (fun t ht => h ⟨A.outW t, ht⟩), glue_off _ _ _ _ h,
        glue_off _ _ _ _ h]
  simp only [ext3, collapse ψ hψ, collapse χ hχ]
  have rhs : (kop A x e * red r ψ χ * (kop A x e)ᴴ) y y' =
      ∑ z' : Qubits a, ∑ z : Qubits a, ∑ f : Compl s → Bool,
        (A.circ.unitary (glue A.outW y e) (initV A x z) * ψ (glue s (initV A x z) f)) *
          star (A.circ.unitary (glue A.outW y' e) (initV A x z') * χ (glue s (initV A x z') f)) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z' _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hred, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [kop, Matrix.of_apply, Matrix.conjTranspose_apply, star_mul']
    ring
  rw [rhs]
  simp only [star_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z' _ => Finset.sum_comm

end TightPQRepetition.Main.Dev.L35Q
end

section
set_option autoImplicit false

/-! Lemma 3.5, quantum single copy: tensor products, measured blocks, trace norm. -/

namespace TightPQRepetition.Main.Dev.L35Q

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Prob
  TightPQRepetition.Main.Dev.Rev
open scoped Kronecker ComplexOrder MatrixOrder

/-! ## Tensor products of matrices on qubit registers -/

def e0 : Qubits 0 := fun i => i.elim0

lemma eq_e0 (x : Qubits 0) : x = e0 := funext fun i => i.elim0

lemma fst_append {a b : ℕ} (u : Qubits a) (v : Qubits b) : fstBits (Fin.append u v) = u :=
  funext fun i => Fin.append_left u v i

lemma snd_append {a b : ℕ} (u : Qubits a) (v : Qubits b) : sndBits (Fin.append u v) = v :=
  funext fun i => Fin.append_right u v i

lemma append_fst_snd {a b : ℕ} (x : Qubits (a + b)) : Fin.append (fstBits x) (sndBits x) = x :=
  Fin.append_castAdd_natAdd

lemma sum_append {a b : ℕ} {β : Type*} [AddCommMonoid β] (F : Qubits (a + b) → β) :
    ∑ x, F x = ∑ u : Qubits a, ∑ v : Qubits b, F (Fin.append u v) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv a b) _ _ fun p => rfl).symm

lemma append_inj_iff {a b : ℕ} (u u' : Qubits a) (v v' : Qubits b) :
    Fin.append u v = Fin.append u' v' ↔ u = u' ∧ v = v' := by
  constructor
  · intro h
    exact ⟨by rw [← fst_append u v, h, fst_append], by rw [← snd_append u v, h, snd_append]⟩
  · rintro ⟨rfl, rfl⟩
    rfl

def tm {a a' b b' : ℕ} (A : Matrix (Qubits a') (Qubits a) ℂ) (B : Matrix (Qubits b') (Qubits b) ℂ) :
    Matrix (Qubits (a' + b')) (Qubits (a + b)) ℂ :=
  Matrix.of fun y z => A (fstBits y) (fstBits z) * B (sndBits y) (sndBits z)

lemma tm_append {a a' b b' : ℕ} (A : Matrix (Qubits a') (Qubits a) ℂ)
    (B : Matrix (Qubits b') (Qubits b) ℂ) (u : Qubits a') (v : Qubits b') (u' : Qubits a)
    (v' : Qubits b) : tm A B (Fin.append u v) (Fin.append u' v') = A u u' * B v v' := by
  simp [tm, fst_append, snd_append]

lemma tm_mul {a a' a'' b b' b'' : ℕ} (A : Matrix (Qubits a'') (Qubits a') ℂ)
    (B : Matrix (Qubits b'') (Qubits b') ℂ) (C : Matrix (Qubits a') (Qubits a) ℂ)
    (D : Matrix (Qubits b') (Qubits b) ℂ) : tm A B * tm C D = tm (A * C) (B * D) := by
  ext y z
  rw [Matrix.mul_apply, sum_append]
  simp only [tm, Matrix.of_apply, fst_append, snd_append, Matrix.mul_apply, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring

lemma tm_conj {a a' b b' : ℕ} (A : Matrix (Qubits a') (Qubits a) ℂ)
    (B : Matrix (Qubits b') (Qubits b) ℂ) : (tm A B)ᴴ = tm Aᴴ Bᴴ := by
  ext y z
  simp [tm, Matrix.conjTranspose_apply]

lemma tm_one {a b : ℕ} : tm (1 : Matrix (Qubits a) (Qubits a) ℂ) (1 : Matrix (Qubits b) (Qubits b) ℂ)
    = 1 := by
  ext y z
  obtain ⟨u, v, rfl⟩ : ∃ u v, y = Fin.append u v := ⟨_, _, (append_fst_snd y).symm⟩
  obtain ⟨u', v', rfl⟩ : ∃ u v, z = Fin.append u v := ⟨_, _, (append_fst_snd z).symm⟩
  rw [tm_append]
  simp only [Matrix.one_apply, append_inj_iff]
  by_cases h : u = u' <;> by_cases h' : v = v' <;> simp [h, h']

lemma tm_sum_left {ι : Type*} {a a' b b' : ℕ} (s : Finset ι)
    (A : ι → Matrix (Qubits a') (Qubits a) ℂ) (B : Matrix (Qubits b') (Qubits b) ℂ) :
    tm (∑ i ∈ s, A i) B = ∑ i ∈ s, tm (A i) B := by
  ext y z
  simp [tm, Matrix.sum_apply, Finset.sum_mul]

lemma tm_sum_right {ι : Type*} {a a' b b' : ℕ} (s : Finset ι)
    (A : Matrix (Qubits a') (Qubits a) ℂ) (B : ι → Matrix (Qubits b') (Qubits b) ℂ) :
    tm A (∑ i ∈ s, B i) = ∑ i ∈ s, tm A (B i) := by
  ext y z
  simp [tm, Matrix.sum_apply, Finset.mul_sum]

lemma tm_smul_right {a a' b b' : ℕ} (c : ℂ) (A : Matrix (Qubits a') (Qubits a) ℂ)
    (B : Matrix (Qubits b') (Qubits b) ℂ) : tm A (c • B) = c • tm A B := by
  ext y z
  simp [tm, mul_left_comm]

lemma tm_trace {a b : ℕ} (A : Matrix (Qubits a) (Qubits a) ℂ) (B : Matrix (Qubits b) (Qubits b) ℂ) :
    (tm A B).trace = A.trace * B.trace := by
  unfold Matrix.trace
  rw [sum_append, Finset.sum_mul_sum]
  simp [Matrix.diag, tm_append]

lemma tm_posSemidef {a b : ℕ} {A : Matrix (Qubits a) (Qubits a) ℂ}
    {B : Matrix (Qubits b) (Qubits b) ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (tm A B).PosSemidef := by
  have e : tm A B = (A ⊗ₖ B).submatrix (fun y => (fstBits y, sndBits y))
      (fun y => (fstBits y, sndBits y)) := by
    ext y z
    rfl
  rw [e]
  exact (hA.kronecker hB).submatrix _

lemma basis_apply {α : Type} [DecidableEq α] (x y z : α) :
    basisDensity x y z = if x = y ∧ x = z then 1 else 0 := by
  simp [basisDensity, Matrix.single_apply]

lemma tm_basis {a b : ℕ} (u : Qubits a) (v : Qubits b) :
    tm (basisDensity u) (basisDensity v) = basisDensity (Fin.append u v) := by
  ext y z
  obtain ⟨y1, y2, rfl⟩ : ∃ u v, y = Fin.append u v := ⟨_, _, (append_fst_snd y).symm⟩
  obtain ⟨z1, z2, rfl⟩ : ∃ u v, z = Fin.append u v := ⟨_, _, (append_fst_snd z).symm⟩
  rw [tm_append]
  simp only [basis_apply, append_inj_iff]
  by_cases h1 : u = y1 <;> by_cases h2 : u = z1 <;> by_cases h3 : v = y2 <;>
    by_cases h4 : v = z2 <;> simp [h1, h2, h3, h4] <;> split_ifs <;> simp_all

lemma basis_e0 : basisDensity e0 = (1 : Matrix (Qubits 0) (Qubits 0) ℂ) := by
  ext y z
  rw [eq_e0 y, eq_e0 z, basis_apply]
  simp

lemma basis_posSemidef {a : ℕ} (u : Qubits a) : (basisDensity u).PosSemidef := by
  have : basisDensity u = Matrix.diagonal (fun y => if y = u then (1 : ℂ) else 0) := by
    ext y z
    rw [basis_apply, Matrix.diagonal_apply]
    by_cases h : y = z
    · subst h
      by_cases h' : y = u
      · simp [h']
      · simp [h', Ne.symm h']
    · rw [if_neg h, if_neg]
      rintro ⟨h1, h2⟩
      exact h (h1.symm.trans h2)
  rw [this]
  refine Matrix.PosSemidef.diagonal fun y => ?_
  show (0 : ℂ) ≤ if y = u then (1 : ℂ) else 0
  split_ifs <;> simp

lemma basis_trace {a : ℕ} (u : Qubits a) : (basisDensity u).trace = 1 := by
  unfold basisDensity
  rw [Matrix.trace_single_eq_same]

/-! ## Kraus maps -/

lemma apply_sum {α β ι : Type} [Fintype α] [Fintype β] (K : Kraus α β) (s : Finset ι)
    (ρ : ι → Matrix α α ℂ) : K.apply (∑ i ∈ s, ρ i) = ∑ i ∈ s, K.apply (ρ i) := by
  unfold Kraus.apply
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_sum, Matrix.sum_mul]

lemma apply_smul {α β : Type} [Fintype α] [Fintype β] (K : Kraus α β) (c : ℂ)
    (ρ : Matrix α α ℂ) : K.apply (c • ρ) = c • K.apply ρ := by
  unfold Kraus.apply
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mul_smul, Matrix.smul_mul]

lemma apply_posSemidef {α β : Type} [Fintype α] [Fintype β] (K : Kraus α β)
    {ρ : Matrix α α ℂ} (h : ρ.PosSemidef) : (K.apply ρ).PosSemidef := by
  unfold Kraus.apply
  exact Matrix.posSemidef_sum _ fun k _ => h.mul_mul_conjTranspose_same _

lemma comp_apply {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (K₂ : Kraus β γ)
    (K₁ : Kraus α β) (ρ : Matrix α α ℂ) : (K₂.comp K₁).apply ρ = K₂.apply (K₁.apply ρ) := by
  unfold Kraus.apply Kraus.comp
  refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]

lemma par_apply {a b c d : ℕ} (K₁ : Kraus (Qubits a) (Qubits b)) (K₂ : Kraus (Qubits c) (Qubits d))
    (X : Matrix (Qubits a) (Qubits a) ℂ) (Y : Matrix (Qubits c) (Qubits c) ℂ) :
    (Kraus.par K₁ K₂).apply (tm X Y) = tm (K₁.apply X) (K₂.apply Y) := by
  unfold Kraus.apply
  rw [tm_sum_left]
  simp only [tm_sum_right]
  refine (Fintype.sum_prod_type _).trans
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  show tm (K₁.op i) (K₂.op j) * tm X Y * (tm (K₁.op i) (K₂.op j))ᴴ = _
  rw [tm_conj, tm_mul, tm_mul]

lemma unit_apply (X : Matrix (Qubits 0) (Qubits 0) ℂ) : Kraus.unit.apply X = X := by
  unfold Kraus.apply Kraus.unit
  simp

lemma channel_trace {cl a b : ℕ} (A : QAlg cl a b) (x : Qubits cl)
    (ρ : Matrix (Qubits a) (Qubits a) ℂ) : ((A.channel x).apply ρ).trace = ρ.trace := by
  rw [channel_apply, Matrix.trace_sum]
  have : ∀ e : Compl A.outW → Bool, (kop A x e * ρ * (kop A x e)ᴴ).trace =
      ((kop A x e)ᴴ * kop A x e * ρ).trace := fun e => by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
  simp only [this]
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, kop_complete, Matrix.one_mul]

/-! ## Measuring the second register -/

def mid {a b : ℕ} (y : Qubits (a + (b + 0))) : Qubits b := fstBits (sndBits y)

def jn {a b : ℕ} (u : Qubits a) (c : Qubits b) : Qubits (a + (b + 0)) :=
  Fin.append u (Fin.append c e0)

lemma jn_eta {a b : ℕ} (y : Qubits (a + (b + 0))) : jn (fstBits y) (mid y) = y := by
  unfold jn mid
  conv_rhs => rw [← append_fst_snd y, ← append_fst_snd (sndBits y)]
  rw [eq_e0 (sndBits (sndBits y))]

lemma fst_jn {a b : ℕ} (u : Qubits a) (c : Qubits b) : fstBits (jn u c) = u := fst_append _ _

lemma mid_jn {a b : ℕ} (u : Qubits a) (c : Qubits b) : mid (jn u c) = c := by
  unfold mid jn
  rw [snd_append, fst_append]

def blk {a b : ℕ} (X : Matrix (Qubits (a + (b + 0))) (Qubits (a + (b + 0))) ℂ) (c : Qubits b) :
    Matrix (Qubits a) (Qubits a) ℂ :=
  Matrix.of fun y y' => X (jn y c) (jn y' c)

lemma measure_apply (a b : ℕ) (X : Matrix (Qubits (a + (b + 0))) (Qubits (a + (b + 0))) ℂ)
    (y y' : Qubits (a + (b + 0))) :
    (Kraus.measureSecond a b).apply X y y' = if mid y = mid y' then X y y' else 0 := by
  let d : Qubits b → Qubits (a + (b + 0)) → ℂ := fun z w => if mid w = z then 1 else 0
  have hop : ∀ z : Qubits b,
      tm (1 : Matrix (Qubits a) (Qubits a) ℂ)
        (tm (Matrix.of fun y x => if y = z ∧ x = z then (1 : ℂ) else 0)
          (1 : Matrix (Qubits 0) (Qubits 0) ℂ)) = Matrix.diagonal (d z) := by
    intro z
    ext u v
    obtain ⟨u1, u2, rfl⟩ : ∃ s c, u = jn (a := a) (b := b) s c := ⟨_, _, (jn_eta u).symm⟩
    obtain ⟨v1, v2, rfl⟩ : ∃ s c, v = jn (a := a) (b := b) s c := ⟨_, _, (jn_eta v).symm⟩
    simp only [Matrix.diagonal_apply, d, mid_jn]
    unfold jn
    rw [tm_append, tm_append]
    simp only [Matrix.one_apply, Matrix.of_apply, append_inj_iff, if_true, and_true]
    by_cases h1 : u1 = v1 <;> by_cases h2 : u2 = z <;> by_cases h3 : v2 = z <;>
      simp [h1, h2, h3] <;> (try (intro h; exact h3 h.symm))
  have : (Kraus.measureSecond a b).apply X =
      ∑ z : Qubits b, Matrix.diagonal (d z) * X * (Matrix.diagonal (d z))ᴴ := by
    unfold Kraus.apply
    refine Fintype.sum_equiv ((Equiv.punitProd _).trans (Equiv.prodPUnit _)) _ _ fun p => ?_
    obtain ⟨⟨⟩, z, ⟨⟩⟩ := p
    show _ = Matrix.diagonal (d z) * X * (Matrix.diagonal (d z))ᴴ
    rw [← hop z]
    rfl
  rw [this, Matrix.sum_apply]
  have : ∀ z : Qubits b, (Matrix.diagonal (d z) * X * (Matrix.diagonal (d z))ᴴ) y y' =
      if mid y = z then (if mid y' = z then X y y' else 0) else 0 := by
    intro z
    rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [d, Pi.star_apply]
    split_ifs <;> simp
  simp only [this]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  exact if_congr eq_comm rfl rfl

lemma measure_eq_sum (a b : ℕ) (X : Matrix (Qubits (a + (b + 0))) (Qubits (a + (b + 0))) ℂ) :
    (Kraus.measureSecond a b).apply X =
      ∑ c : Qubits b, tm (blk X c) (tm (basisDensity c) (1 : Matrix (Qubits 0) (Qubits 0) ℂ)) := by
  ext y y'
  rw [measure_apply, Matrix.sum_apply]
  obtain ⟨u1, u2, rfl⟩ : ∃ s c, y = jn (a := a) (b := b) s c := ⟨_, _, (jn_eta y).symm⟩
  obtain ⟨v1, v2, rfl⟩ : ∃ s c, y' = jn (a := a) (b := b) s c := ⟨_, _, (jn_eta y').symm⟩
  simp only [mid_jn]
  have : ∀ c : Qubits b, tm (blk X c) (tm (basisDensity c) (1 : Matrix (Qubits 0) (Qubits 0) ℂ))
      (jn u1 u2) (jn v1 v2) = if c = u2 then (if c = v2 then X (jn u1 c) (jn v1 c) else 0) else 0 := by
    intro c
    unfold jn
    rw [tm_append, tm_append]
    simp only [blk, Matrix.of_apply, basis_apply, Matrix.one_apply, if_true, mul_one, jn]
    by_cases h1 : c = u2 <;> by_cases h2 : c = v2 <;> simp [h1, h2]
  simp only [this]
  rw [Finset.sum_ite_eq' , if_pos (Finset.mem_univ _)]
  by_cases h : u2 = v2
  · subst h; simp
  · rw [if_neg h, if_neg h]

/-! ## Observables -/

/-- `0 ≤ O ≤ 1`. -/
def Obs {α : Type} [DecidableEq α] (O : Matrix α α ℂ) : Prop := O.PosSemidef ∧ (1 - O).PosSemidef

noncomputable def bigO {a b : ℕ} (W : Qubits b → Matrix (Qubits a) (Qubits a) ℂ) :
    Matrix (Qubits (a + (b + 0))) (Qubits (a + (b + 0))) ℂ :=
  ∑ c : Qubits b, tm (W c) (tm (basisDensity c) (1 : Matrix (Qubits 0) (Qubits 0) ℂ))

lemma sum_basis (b : ℕ) : ∑ c : Qubits b, basisDensity c = (1 : Matrix (Qubits b) (Qubits b) ℂ) := by
  ext y z
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp only [basis_apply]
  by_cases h : y = z
  · subst h; simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun c _ => if_neg ?_
    rintro ⟨h1, h2⟩
    exact h (h1.symm.trans h2)

lemma bigO_obs {a b : ℕ} (W : Qubits b → Matrix (Qubits a) (Qubits a) ℂ) (hW : ∀ c, Obs (W c)) :
    Obs (bigO W) := by
  have h1 : (1 : Matrix (Qubits 0) (Qubits 0) ℂ).PosSemidef := Matrix.PosSemidef.one
  refine ⟨Matrix.posSemidef_sum _ fun c _ =>
    tm_posSemidef (hW c).1 (tm_posSemidef (basis_posSemidef c) h1), ?_⟩
  have e : 1 - bigO W = bigO (fun c => 1 - W c) := by
    have one : (1 : Matrix (Qubits (a + (b + 0))) (Qubits (a + (b + 0))) ℂ) =
        bigO (fun _ : Qubits b => 1) := by
      unfold bigO
      rw [← tm_sum_right, ← tm_sum_left, sum_basis, tm_one, tm_one]
    rw [one]
    unfold bigO
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    ext y z
    simp only [tm, Matrix.sub_apply, Matrix.of_apply]
    ring
  rw [e]
  exact Matrix.posSemidef_sum _ fun c _ =>
    tm_posSemidef (hW c).2 (tm_posSemidef (basis_posSemidef c) h1)

lemma trace_bigO_tm {a b : ℕ} (W : Qubits b → Matrix (Qubits a) (Qubits a) ℂ)
    (A : Matrix (Qubits a) (Qubits a) ℂ) (c : Qubits b) :
    (bigO W * tm A (tm (basisDensity c) (1 : Matrix (Qubits 0) (Qubits 0) ℂ))).trace =
      (W c * A).trace := by
  unfold bigO
  rw [Matrix.sum_mul, Matrix.trace_sum]
  have : ∀ c' : Qubits b, (tm (W c') (tm (basisDensity c') (1 : Matrix (Qubits 0) (Qubits 0) ℂ)) *
      tm A (tm (basisDensity c) (1 : Matrix (Qubits 0) (Qubits 0) ℂ))).trace =
        if c' = c then (W c' * A).trace else 0 := by
    intro c'
    rw [tm_mul, tm_mul, tm_trace, tm_trace, Matrix.mul_one, Matrix.trace_one]
    have : (basisDensity c' * basisDensity c).trace = if c' = c then 1 else 0 := by
      unfold basisDensity
      by_cases h : c' = c
      · subst h
        rw [Matrix.single_mul_single_same, Matrix.trace_single_eq_same, if_pos rfl, one_mul]
      · rw [Matrix.single_mul_single_of_ne (h := h), Matrix.trace_zero, if_neg h]
    rw [this]
    split_ifs <;> simp
  simp only [this]
  rw [Finset.sum_ite_eq' , if_pos (Finset.mem_univ _)]

lemma trace_bigO_measure {a b : ℕ} (W : Qubits b → Matrix (Qubits a) (Qubits a) ℂ)
    (X : Matrix (Qubits (a + (b + 0))) (Qubits (a + (b + 0))) ℂ) :
    (bigO W * (Kraus.measureSecond a b).apply X).trace = ∑ c, (W c * blk X c).trace := by
  rw [measure_eq_sum, Matrix.mul_sum, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun c _ => trace_bigO_tm W _ c

/-! ## Trace norm -/

lemma abs_trace_le_traceNorm {α : Type} [Fintype α] [DecidableEq α] (O D : Matrix α α ℂ)
    (hO : Obs O) (hD : D.IsHermitian) : |(O * D).trace.re| ≤ WildeQIT.traceNorm D := by
  set U : Matrix α α ℂ := (hD.eigenvectorUnitary : Matrix α α ℂ) with hU
  set ev := hD.eigenvalues with hev
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hD.eigenvectorUnitary
  have conj : ∀ f : α → ℂ, (Matrix.diagonal f).trace = ∑ i, f i := fun f => Matrix.trace_diagonal f
  have hspec : D = U * Matrix.diagonal (fun i => (ev i : ℂ)) * star U := by
    conv_lhs => rw [hD.spectral_theorem]
    rfl
  have hnorm : WildeQIT.traceNorm D = ∑ i, |ev i| := by
    unfold WildeQIT.traceNorm
    have h1 : CFC.sqrt (Dᴴ * D) = CFC.abs D := rfl
    have hsa : IsSelfAdjoint D := hD
    rw [h1, CFC.abs_eq_cfc_norm D hsa, hD.cfc_eq]
    unfold Matrix.IsHermitian.cfc
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
      Matrix.one_mul, conj, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [hev, Real.norm_eq_abs]
  set O' := star U * O * U with hO'
  have htr : (O * D).trace = ∑ i, O' i i * (ev i : ℂ) := by
    conv_lhs => rw [hspec]
    have : (O * (U * Matrix.diagonal (fun i => (ev i : ℂ)) * star U)).trace =
        (O' * Matrix.diagonal (fun i => (ev i : ℂ))).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, hO']
      simp only [Matrix.mul_assoc]
    rw [this]
    unfold Matrix.trace
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.diag, Matrix.mul_diagonal]
  have h0 : O'.PosSemidef := by
    have := hO.1.conjTranspose_mul_mul_same U
    exact this
  have h1 : (1 - O').PosSemidef := by
    have := hO.2.conjTranspose_mul_mul_same U
    have e : Uᴴ * (1 - O) * U = 1 - O' := by
      rw [hO', Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      rw [← Matrix.star_eq_conjTranspose, hUU]
    rwa [e] at this
  have bnd : ∀ i, |(O' i i).re| ≤ 1 ∧ (O' i i).im = 0 := by
    intro i
    have a := h0.diag_nonneg (i := i)
    have b := h1.diag_nonneg (i := i)
    rw [Complex.nonneg_iff] at a b
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re] at b
    exact ⟨by rw [abs_of_nonneg a.1]; linarith [b.1], a.2.symm⟩
  rw [htr, hnorm, Complex.re_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (bnd i).1

lemma diamond_obs {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (Φ Ψ : Kraus α β) (ε : ℝ) (h : DiamondClose Φ Ψ ε) (ρ : Matrix α α ℂ) (hρ : ρ.PosSemidef)
    (O : Matrix β β ℂ) (hO : Obs O) :
    |(O * Φ.apply ρ).trace.re - (O * Ψ.apply ρ).trace.re| ≤ ε * ρ.trace.re := by
  have htr0 : (0 : ℂ) ≤ ρ.trace := hρ.trace_nonneg
  rw [Complex.nonneg_iff] at htr0
  by_cases hz : ρ.trace = 0
  · have : ρ = 0 := hρ.trace_eq_zero_iff.1 hz
    subst this
    simp [Kraus.apply]
  set t : ℝ := ρ.trace.re with ht
  have htC : ρ.trace = (t : ℂ) := by
    exact Complex.ext (by simp [ht]) (by simpa using htr0.2.symm)
  have htpos : 0 < t := by
    refine lt_of_le_of_ne htr0.1 fun e => hz ?_
    rw [htC, ← e]; simp
  set σ : Matrix α α ℂ := ((t⁻¹ : ℝ) : ℂ) • ρ with hσ
  have hσp : σ.PosSemidef := by
    refine hρ.smul ?_
    exact_mod_cast (inv_nonneg.2 htpos.le)
  have hσt : σ.trace = 1 := by
    rw [hσ, Matrix.trace_smul, htC, smul_eq_mul]
    push_cast
    exact inv_mul_cancel₀ (by exact_mod_cast htpos.ne')
  let I0 : Matrix (Qubits 0) (Qubits 0) ℂ := 1
  have hI : I0.trace = 1 := by simp [I0, Matrix.trace_one]
  have lift : ∀ K : Kraus α β,
      (∑ i, (K.op i ⊗ₖ I0) * (σ ⊗ₖ I0) * (K.op i ⊗ₖ I0)ᴴ) = (K.apply σ) ⊗ₖ I0 := by
    intro K
    have : ∀ i, (K.op i ⊗ₖ I0) * (σ ⊗ₖ I0) * (K.op i ⊗ₖ I0)ᴴ =
        (K.op i * σ * (K.op i)ᴴ) ⊗ₖ I0 := by
      intro i
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      simp [I0]
    simp only [this]
    unfold Kraus.apply
    ext p q
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]
  have h' := h 0 (σ ⊗ₖ I0) (hσp.kronecker Matrix.PosSemidef.one) (by
    rw [Matrix.trace_kronecker, hσt, hI, one_mul])
  rw [lift Φ, lift Ψ] at h'
  have hO' : Obs (O ⊗ₖ I0) := by
    refine ⟨hO.1.kronecker Matrix.PosSemidef.one, ?_⟩
    have e : 1 - O ⊗ₖ I0 = (1 - O) ⊗ₖ I0 := by
      ext p q
      simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, I0, Matrix.one_apply, Prod.ext_iff]
      by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [h1, h2]
    rw [e]
    exact hO.2.kronecker Matrix.PosSemidef.one
  have hH : ((Φ.apply σ) ⊗ₖ I0 - (Ψ.apply σ) ⊗ₖ I0).IsHermitian :=
    (((apply_posSemidef Φ hσp).kronecker Matrix.PosSemidef.one).isHermitian).sub
      (((apply_posSemidef Ψ hσp).kronecker Matrix.PosSemidef.one).isHermitian)
  have key := (abs_trace_le_traceNorm _ _ hO' hH).trans h'
  have e : ((O ⊗ₖ I0) * ((Φ.apply σ) ⊗ₖ I0 - (Ψ.apply σ) ⊗ₖ I0)).trace =
      (O * Φ.apply σ).trace - (O * Ψ.apply σ).trace := by
    rw [Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.trace_kronecker, Matrix.trace_kronecker]
    simp [I0, Matrix.trace_one]
  have e2 : ∀ K : Kraus α β, (O * K.apply σ).trace.re = t⁻¹ * (O * K.apply ρ).trace.re := by
    intro K
    rw [hσ, apply_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rw [e, Complex.sub_re, e2, e2, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 htpos)] at key
  rw [mul_comm ε]
  exact (inv_mul_le_iff₀ htpos).1 key

/-! ## Registers -/

lemma red_eq_sum {k N : ℕ} (r : Fin k ↪ Fin N) (ψ χ : Qubits N → ℂ) (y y' : Qubits k) :
    red r ψ χ y y' =
      ∑ v : Qubits N, if v ∘ r = y then ψ v * star (χ (Function.extend r y' v)) else 0 := by
  rw [red_apply_sum, ← sum_glue r y (fun v => ψ v * star (χ (Function.extend r y' v)))]
  simp only [extend_glue]

/-- The first part of a register. -/
def lft {a b N : ℕ} (r : Fin (a + b) ↪ Fin N) : Fin a ↪ Fin N :=
  (Fin.castAddEmb b).trans r

def rgt {a b N : ℕ} (r : Fin (a + b) ↪ Fin N) : Fin b ↪ Fin N :=
  (Fin.natAddEmb a).trans r

lemma comp_append_iff {a b N : ℕ} (r : Fin (a + b) ↪ Fin N) (v : Qubits N) (y1 : Qubits a)
    (y2 : Qubits b) : v ∘ r = Fin.append y1 y2 ↔ v ∘ lft r = y1 ∧ v ∘ rgt r = y2 := by
  have h1 : fstBits (v ∘ r) = v ∘ lft r := rfl
  have h2 : sndBits (v ∘ r) = v ∘ rgt r := rfl
  rw [← h1, ← h2]
  constructor
  · intro h
    rw [h]
    exact ⟨fst_append _ _, snd_append _ _⟩
  · rintro ⟨rfl, rfl⟩
    exact (append_fst_snd _).symm

lemma extend_append {a b N : ℕ} (r : Fin (a + b) ↪ Fin N) (v : Qubits N) (y1 : Qubits a)
    (y2 : Qubits b) (h : v ∘ rgt r = y2) :
    Function.extend r (Fin.append y1 y2) v = Function.extend (lft r) y1 v := by
  funext w
  by_cases hw : w ∈ Set.range r
  · obtain ⟨i, rfl⟩ := hw
    rw [ext_emb]
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact (ext_emb (lft r) y1 v i).symm
    | right i =>
      rw [Fin.append_right, ← h]
      refine (ext_not (lft r) y1 v _ (fun j hj => ?_)).symm
      have : j.val = a + i.val := congrArg Fin.val (r.injective hj)
      have := j.2
      omega
  · rw [ext_not r _ _ _ (fun j hj => hw ⟨j, hj⟩),
      ext_not (lft r) _ _ _ (fun j hj => hw ⟨_, hj⟩)]

lemma red_pinned {a b N : ℕ} (r : Fin (a + b) ↪ Fin N) (d : Qubits b) (ψ χ : Qubits N → ℂ)
    (hψ : ∀ v, ψ v ≠ 0 → v ∘ rgt r = d) (hχ : ∀ v, χ v ≠ 0 → v ∘ rgt r = d) :
    red r ψ χ = tm (red (lft r) ψ χ) (basisDensity d) := by
  ext y y'
  obtain ⟨y1, y2, rfl⟩ : ∃ u v, y = Fin.append u v := ⟨_, _, (append_fst_snd y).symm⟩
  obtain ⟨z1, z2, rfl⟩ : ∃ u v, y' = Fin.append u v := ⟨_, _, (append_fst_snd y').symm⟩
  rw [tm_append, red_eq_sum, red_eq_sum, basis_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : ψ v = 0
  · simp [hv]
  have hd := hψ v hv
  simp only [comp_append_iff, hd]
  by_cases h1 : v ∘ lft r = y1
  swap
  · rw [if_neg (fun h => h1 h.1), if_neg h1, zero_mul]
  rw [if_pos h1]
  by_cases h2 : d = y2
  swap
  · rw [if_neg (fun h => h2 h.2), if_neg (fun h : d = y2 ∧ d = z2 => h2 h.1), mul_zero]
  rw [if_pos ⟨h1, h2⟩]
  by_cases h3 : d = z2
  · rw [if_pos ⟨h2, h3⟩, mul_one, extend_append r v z1 z2 (hd.trans h3)]
  · rw [if_neg (fun h : d = y2 ∧ d = z2 => h3 h.2), mul_zero]
    have : χ (Function.extend r (Fin.append z1 z2) v) = 0 := by
      by_contra h
      apply h3
      rw [← hχ _ h]
      funext i
      exact (ext_emb r _ _ (Fin.natAdd a i)).trans (Fin.append_right _ _ _)
    rw [this, star_zero, mul_zero]

/-- The wires of the second of two output registers. -/
def ansW {a b N : ℕ} (r : Fin (a + (b + 0)) ↪ Fin N) : List (Fin N) :=
  List.ofFn (lft (rgt r))

lemma map_ofFn_eq {k N : ℕ} (f : Fin k → Fin N) (v : Qubits N) (c : Qubits k) :
    (List.ofFn f).map v = toBits c ↔ v ∘ f = c := by
  unfold toBits
  rw [List.map_ofFn, List.ofFn_inj]

lemma outcome_mulVec {k N : ℕ} (f : Fin k → Fin N) (c : Qubits k) (ψ : Qubits N → ℂ)
    (v : Qubits N) :
    (outcomeProj (List.ofFn f) (toBits c) *ᵥ ψ) v = if v ∘ f = c then ψ v else 0 := by
  unfold outcomeProj
  rw [Matrix.mulVec_diagonal]
  by_cases h : v ∘ f = c
  · rw [if_pos ((map_ofFn_eq f v c).2 h), if_pos h, one_mul]
  · rw [if_neg (fun e => h ((map_ofFn_eq f v c).1 e)), if_neg h, zero_mul]

lemma red_outcome {a b N : ℕ} (r : Fin (a + (b + 0)) ↪ Fin N) (c : Qubits b)
    (ψ χ : Qubits N → ℂ) :
    red (lft r) (outcomeProj (ansW r) (toBits c) *ᵥ ψ) (outcomeProj (ansW r) (toBits c) *ᵥ χ) =
      blk (red r ψ χ) c := by
  ext y y'
  show _ = red r ψ χ (jn y c) (jn y' c)
  rw [red_eq_sum, red_eq_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hiff : v ∘ r = jn y c ↔ v ∘ lft r = y ∧ v ∘ lft (rgt r) = c := by
    unfold jn
    rw [comp_append_iff, comp_append_iff]
    exact and_congr_right fun _ => and_iff_left (funext fun i => i.elim0)
  have hans : ∀ z : Qubits a, Function.extend (lft r) z v ∘ lft (rgt r) = v ∘ lft (rgt r) := by
    intro z
    funext i
    refine ext_not (lft r) z v _ (fun j hj => ?_)
    have : j.val = a + i.val := congrArg Fin.val (r.injective hj)
    have := j.2
    omega
  unfold ansW
  simp only [outcome_mulVec, hans]
  by_cases h2 : v ∘ lft (rgt r) = c
  swap
  · rw [if_neg (fun h => h2 (hiff.1 h).2)]
    simp [h2]
  by_cases h1 : v ∘ lft r = y
  swap
  · rw [if_neg (fun h => h1 (hiff.1 h).1), if_neg h1]
  rw [if_pos h1, if_pos (hiff.2 ⟨h1, h2⟩), if_pos h2, if_pos h2]
  have e : Function.extend r (jn y' c) v = Function.extend (lft r) y' v := by
    refine extend_append r v y' _ ?_
    rw [← append_fst_snd (v ∘ rgt r)]
    refine (append_inj_iff _ _ _ _).2 ⟨h2, (eq_e0 _).trans (eq_e0 _).symm⟩
  rw [e]

/-! ## Loading classical strings -/

/-- `ψ` is supported on basis states that agree with `d` on the wires in `S`. -/
def Pinned {N : ℕ} (S : Fin N → Prop) (d : Qubits N) (ψ : Qubits N → ℂ) : Prop :=
  ∀ v, ψ v ≠ 0 → ∀ a, S a → v a = d a

lemma Pinned.mono {N : ℕ} {S T : Fin N → Prop} {d d' : Qubits N} {ψ : Qubits N → ℂ}
    (h : Pinned S d ψ) (hT : ∀ a, T a → S a) (hd : ∀ a, T a → d a = d' a) : Pinned T d' ψ :=
  fun v hv a ha => (h v hv a (hT a ha)).trans (hd a ha)

lemma red_loadX {k N : ℕ} (r : Fin k ↪ Fin N) (w : List (Fin N)) (x : Bits)
    (hd : ∀ i, r i ∉ w) (ψ χ : Qubits N → ℂ) :
    red r (loadX w x *ᵥ ψ) (loadX w x *ᵥ χ) = red r ψ χ := by
  ext y y'
  rw [red_eq_sum, red_eq_sum]
  let fl : Qubits N → Qubits N := fun v a => xor (v a) (flipMask w x a)
  have hfl : Function.Involutive fl := fun v => funext fun a => by simp [fl]
  refine Fintype.sum_equiv hfl.toPerm _ _ fun v => ?_
  show _ = if fl v ∘ r = y then ψ (fl v) * star (χ (Function.extend r y' (fl v))) else 0
  have h1 : fl v ∘ r = v ∘ r := by
    funext i
    simp [fl, flipMask_notMem w x _ (hd i)]
  have h2 : (fun a => xor (Function.extend (⇑r) y' v a) (flipMask w x a)) =
      Function.extend r y' (fl v) := by
    funext a
    by_cases ha : a ∈ Set.range r
    · obtain ⟨i, rfl⟩ := ha
      rw [ext_emb, ext_emb, flipMask_notMem w x _ (hd i), Bool.xor_false]
    · rw [ext_not r _ _ _ (fun j hj => ha ⟨j, hj⟩), ext_not r _ _ _ (fun j hj => ha ⟨j, hj⟩)]
  rw [h1, loadX_mulVec, loadX_mulVec, h2]

lemma Pinned.loadX {N : ℕ} {S : Fin N → Prop} {d : Qubits N} {ψ : Qubits N → ℂ}
    (h : Pinned S d ψ) (w : List (Fin N)) (x : Bits) :
    Pinned S (fun a => xor (d a) (flipMask w x a)) (Main.loadX w x *ᵥ ψ) := by
  intro v hv a ha
  rw [loadX_mulVec] at hv
  have := h _ hv a ha
  show v a = xor (d a) (flipMask w x a)
  rw [← this]
  simp

lemma Pinned.onWires {k N : ℕ} {S : Fin N → Prop} {d : Qubits N} {ψ : Qubits N → ℂ}
    (h : Pinned S d ψ) (c : QCircuit k) (s : Fin k ↪ Fin N) (hS : ∀ a, S a → ∀ i, s i ≠ a) :
    Pinned S d ((L35Q.onWires c s).unitary *ᵥ ψ) := by
  intro v hv a ha
  rw [onWires_mulVec] at hv
  obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  have := h _ (right_ne_zero_of_mul hu) a ha
  rwa [ext_not s u v a (hS a ha)] at this

lemma Pinned.outcome {N : ℕ} {S : Fin N → Prop} {d : Qubits N} {ψ : Qubits N → ℂ}
    (h : Pinned S d ψ) (w : List (Fin N)) (c : Bits) :
    Pinned S d (outcomeProj w c *ᵥ ψ) := by
  intro v hv a ha
  unfold outcomeProj at hv
  rw [Matrix.mulVec_diagonal] at hv
  exact h v (right_ne_zero_of_mul hv) a ha

lemma nsq_unitary {N : ℕ} {U : Matrix (Qubits N) (Qubits N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Qubits N) ℂ) (ψ : Qubits N → ℂ) : nsq (U *ᵥ ψ) = nsq ψ := by
  have h := act_norm_of_mem_unitaryGroup hU (WithLp.toLp 2 ψ : EuclideanSpace ℂ (Qubits N))
  have := congrArg (fun t => t ^ 2) h
  simp only [norm_sq_eq_nsq] at this
  exact this

lemma nsq_outcome {k N : ℕ} (f : Fin k → Fin N) (ψ : Qubits N → ℂ) :
    ∑ c : Qubits k, nsq (outcomeProj (List.ofFn f) (toBits c) *ᵥ ψ) = nsq ψ := by
  unfold nsq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [outcome_mulVec, apply_ite (fun z : ℂ => ‖z‖ ^ 2), norm_zero]
  rw [Finset.sum_eq_single (v ∘ f)]
  · simp
  · intro c _ hc
    rw [if_neg (Ne.symm hc)]
    simp
  · simp

end TightPQRepetition.Main.Dev.L35Q
end

section
set_option autoImplicit false

/-! Lemma 3.5, quantum single copy: the algorithms (decoder followed by one prover round). -/

namespace TightPQRepetition.Main.Dev.L35Q

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Prob
  TightPQRepetition.Main.Dev.Rev TightPQRepetition.Main.Dev.Circ
open scoped Kronecker ComplexOrder MatrixOrder

/-! ## Placing the wires of an algorithm -/

/-- The wires `p j` go to `t j`, the others to fresh wires from `off` on. -/
noncomputable def place {k w : ℕ} (p : Fin k → Fin w) (t : Fin k → ℕ) (off : ℕ) (i : Fin w) : ℕ := by
  classical
  exact if h : ∃ j, p j = i then t h.choose else off + i.val

lemma place_on {k w : ℕ} (p : Fin k → Fin w) (hp : Function.Injective p) (t : Fin k → ℕ) (off : ℕ)
    (j : Fin k) : place p t off (p j) = t j := by
  have h : ∃ j', p j' = p j := ⟨j, rfl⟩
  unfold place
  rw [dif_pos h, hp h.choose_spec]

lemma place_off {k w : ℕ} (p : Fin k → Fin w) (t : Fin k → ℕ) (off : ℕ) (i : Fin w)
    (h : ∀ j, p j ≠ i) : place p t off i = off + i.val := by
  unfold place
  rw [dif_neg (not_exists.2 h)]

lemma place_lt {k w : ℕ} (p : Fin k → Fin w) (t : Fin k → ℕ) (off : ℕ) (ht : ∀ j, t j < off)
    (i : Fin w) : place p t off i < off + w := by
  classical
  by_cases h : ∃ j, p j = i
  · unfold place
    rw [dif_pos h]
    have := ht h.choose
    omega
  · rw [place_off p t off i (not_exists.1 h)]
    have := i.2
    omega

lemma place_injective {k w : ℕ} (p : Fin k → Fin w) (t : Fin k → ℕ)
    (off : ℕ) (ht : ∀ j, t j < off) (hinj : Function.Injective t) :
    Function.Injective (place p t off) := by
  classical
  intro a b hab
  by_cases ha : ∃ j, p j = a <;> by_cases hb : ∃ j, p j = b
  · unfold place at hab
    rw [dif_pos ha, dif_pos hb] at hab
    have := hinj hab
    rw [← ha.choose_spec, ← hb.choose_spec, this]
  · unfold place at hab
    rw [dif_pos ha, dif_neg hb] at hab
    have := ht ha.choose
    omega
  · unfold place at hab
    rw [dif_neg ha, dif_pos hb] at hab
    have := ht hb.choose
    omega
  · unfold place at hab
    rw [dif_neg ha, dif_neg hb] at hab
    exact Fin.ext (by omega)

/-- An embedding into `Fin N` from positions. -/
def mkE {k N : ℕ} (f : Fin k → ℕ) (hinj : Function.Injective f) (hlt : ∀ i, f i < N) :
    Fin k ↪ Fin N :=
  ⟨fun i => ⟨f i, hlt i⟩, fun _ _ h => hinj (Fin.val_eq_of_eq h)⟩

@[simp] lemma mkE_val {k N : ℕ} (f : Fin k → ℕ) (hinj : Function.Injective f)
    (hlt : ∀ i, f i < N) (i : Fin k) : (mkE f hinj hlt i).val = f i := rfl

/-! ## Basis vectors -/

lemma red_single {k N : ℕ} (r : Fin k ↪ Fin N) (u u' : Qubits N)
    (h : ∀ a, (∀ i, r i ≠ a) → u a = u' a) :
    red r (Pi.single u 1) (Pi.single u' 1) = Matrix.single (u ∘ r) (u' ∘ r) 1 := by
  ext y y'
  rw [red_eq_sum, Matrix.single_apply]
  rw [Finset.sum_eq_single u]
  rotate_left
  · intro v _ hv
    rw [Pi.single_eq_of_ne hv, zero_mul, ite_self]
  · simp
  rw [Pi.single_eq_same, one_mul]
  by_cases h1 : u ∘ r = y
  swap
  · rw [if_neg h1, if_neg (fun e => h1 e.1)]
  rw [if_pos h1]
  have : Function.extend r y' u = u' ↔ u' ∘ r = y' := by
    constructor
    · intro e
      rw [← e]
      exact funext fun i => ext_emb r y' u i
    · intro e
      funext a
      by_cases ha : a ∈ Set.range r
      · obtain ⟨i, rfl⟩ := ha
        rw [ext_emb, ← e]; rfl
      · rw [ext_not r _ _ _ (fun j hj => ha ⟨j, hj⟩)]
        exact h a (fun j hj => ha ⟨j, hj⟩)
  by_cases h2 : u' ∘ r = y'
  · rw [if_pos ⟨h1, h2⟩, this.2 h2, Pi.single_eq_same, star_one]
  · rw [if_neg (fun e => h2 e.2), Pi.single_eq_of_ne (fun e => h2 (this.1 e)), star_zero]

lemma tm_single_basis {a b : ℕ} (y y' : Qubits a) (p : Qubits b) :
    tm (Matrix.single y y' 1) (basisDensity p) =
      Matrix.single (Fin.append y p) (Fin.append y' p) 1 := by
  ext u v
  obtain ⟨u1, u2, rfl⟩ : ∃ s c, u = Fin.append s c := ⟨_, _, (append_fst_snd u).symm⟩
  obtain ⟨v1, v2, rfl⟩ : ∃ s c, v = Fin.append s c := ⟨_, _, (append_fst_snd v).symm⟩
  rw [tm_append, basis_apply, Matrix.single_apply, Matrix.single_apply]
  simp only [append_inj_iff]
  by_cases h1 : y = u1 <;> by_cases h2 : y' = v1 <;> by_cases h3 : p = u2 <;>
    by_cases h4 : p = v2 <;> simp [h1, h2, h3, h4] <;> split_ifs <;> simp_all

lemma tm_expand {a b : ℕ} (σ : Matrix (Qubits a) (Qubits a) ℂ)
    (B : Matrix (Qubits b) (Qubits b) ℂ) :
    tm σ B = ∑ y, ∑ y', σ y y' • tm (Matrix.single y y' 1) B := by
  ext u v
  simp only [Matrix.sum_apply, Matrix.smul_apply, tm, Matrix.of_apply, Matrix.single_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single (fstBits u)]
  · rw [Finset.sum_eq_single (fstBits v)]
    · simp
    · intro c _ hc
      simp [hc]
    · simp
  · intro c _ hc
    exact Finset.sum_eq_zero fun c' _ => by simp [hc]
  · simp

lemma single_expand {a : Type} [Fintype a] [DecidableEq a] (σ : Matrix a a ℂ) :
    σ = ∑ y, ∑ y', σ y y' • Matrix.single y y' (1 : ℂ) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single σ]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
  rw [Matrix.smul_single, smul_eq_mul, mul_one]

/-! ## Decoder followed by a step -/

section Comp

variable {sl L M qlen R o : ℕ} (A : QAlg sl L M) (B : QAlg 0 (M + qlen) o)
  (qpos : Fin qlen ↪ Fin R) (kpos : Fin sl ↪ Fin R) (hd : ∀ i j, qpos i ≠ kpos j)

def cw : ℕ := L + R + (A.w + B.w)

noncomputable def tA : Fin (sl + L) → ℕ :=
  Fin.append (fun k => L + (kpos k).val) (fun i : Fin L => i.val)

noncomputable def pA : Fin A.w → ℕ := place A.inW (tA (L := L) kpos) (L + R)

lemma tA_lt (i : Fin (sl + L)) : tA (L := L) kpos i < L + R := by
  unfold tA
  induction i using Fin.addCases with
  | left k => rw [Fin.append_left]; have := (kpos k).2; omega
  | right i => rw [Fin.append_right]; have := i.2; omega

lemma tA_inj : Function.Injective (tA (L := L) kpos) := by
  intro a b h
  unfold tA at h
  induction a using Fin.addCases with
  | left a =>
    induction b using Fin.addCases with
    | left b =>
      rw [Fin.append_left, Fin.append_left] at h
      rw [kpos.injective (Fin.ext (by omega : (kpos a).val = (kpos b).val))]
    | right b =>
      rw [Fin.append_left, Fin.append_right] at h
      have := b.2
      omega
  | right a =>
    induction b using Fin.addCases with
    | left b =>
      rw [Fin.append_right, Fin.append_left] at h
      have := a.2
      omega
    | right b =>
      rw [Fin.append_right, Fin.append_right] at h
      rw [Fin.ext h]

noncomputable def sA : Fin A.w ↪ Fin (cw (R := R) A B) :=
  mkE (pA A kpos) (place_injective _ _ _ (tA_lt kpos) (tA_inj kpos))
    (fun i => by
      have := place_lt A.inW (tA (L := L) kpos) (L + R) (tA_lt kpos) i
      unfold pA cw
      omega)

noncomputable def tB : Fin (0 + (M + qlen)) → ℕ :=
  Fin.append (fun i => i.elim0)
    (Fin.append (fun i => pA A kpos (A.outW i)) (fun q => L + (qpos q).val))

include hd in
lemma pA_ne_q (i : Fin A.w) (q : Fin qlen) : pA A kpos i ≠ L + (qpos q).val := by
  classical
  unfold pA
  by_cases h : ∃ j, A.inW j = i
  · obtain ⟨j, rfl⟩ := h
    rw [place_on _ A.inW.injective]
    unfold tA
    induction j using Fin.addCases with
    | left k =>
      rw [Fin.append_left]
      intro e
      exact hd q k (Fin.ext (by omega))
    | right j =>
      rw [Fin.append_right]
      have := j.2
      omega
  · rw [place_off _ _ _ _ (not_exists.1 h)]
    have := (qpos q).2
    omega

lemma pA_lt (i : Fin A.w) : pA A kpos i < L + R + A.w :=
  place_lt A.inW (tA (L := L) kpos) (L + R) (tA_lt kpos) i

lemma pA_inj : Function.Injective (pA A kpos) :=
  place_injective _ _ _ (tA_lt kpos) (tA_inj kpos)

lemma tB_lt (i : Fin (0 + (M + qlen))) : tB A qpos kpos i < L + R + A.w := by
  unfold tB
  induction i using Fin.addCases with
  | left k => exact k.elim0
  | right i =>
    rw [Fin.append_right]
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact pA_lt A kpos _
    | right q => rw [Fin.append_right]; have := (qpos q).2; omega

include hd in
lemma tB_inj : Function.Injective (tB A qpos kpos) := by
  intro a b h
  unfold tB at h
  induction a using Fin.addCases with
  | left a => exact a.elim0
  | right a =>
  induction b using Fin.addCases with
  | left b => exact b.elim0
  | right b =>
  rw [Fin.append_right, Fin.append_right] at h
  congr 1
  induction a using Fin.addCases with
  | left a =>
    induction b using Fin.addCases with
    | left b =>
      rw [Fin.append_left, Fin.append_left] at h
      rw [A.outW.injective (pA_inj A kpos h)]
    | right b =>
      rw [Fin.append_left, Fin.append_right] at h
      exact absurd h (pA_ne_q A qpos kpos hd _ _)
  | right a =>
    induction b using Fin.addCases with
    | left b =>
      rw [Fin.append_right, Fin.append_left] at h
      exact absurd h.symm (pA_ne_q A qpos kpos hd _ _)
    | right b =>
      rw [Fin.append_right, Fin.append_right] at h
      rw [qpos.injective (Fin.ext (by omega : (qpos a).val = (qpos b).val))]

noncomputable def pB : Fin B.w → ℕ := place B.inW (tB A qpos kpos) (L + R + A.w)

noncomputable def sB : Fin B.w ↪ Fin (cw (R := R) A B) :=
  mkE (pB A B qpos kpos) (place_injective _ _ _ (tB_lt A qpos kpos) (tB_inj A qpos kpos hd))
    (fun i => by
      have := place_lt B.inW (tB A qpos kpos) (L + R + A.w) (tB_lt A qpos kpos) i
      unfold pB cw
      omega)

def inC : Fin (0 + (L + R)) ↪ Fin (cw (R := R) A B) :=
  ⟨fun i => ⟨i.val, by have := i.2; unfold cw; omega⟩, fun _ _ h => by
    simpa [Fin.ext_iff] using h⟩

noncomputable def compAlg : QAlg 0 (L + R) o :=
  ⟨cw (R := R) A B, onWires A.circ (sA A B kpos) ++ onWires B.circ (sB A B qpos kpos hd),
    inC A B, B.outW.trans (sB A B qpos kpos hd)⟩

lemma compAlg_size : (compAlg A B qpos kpos hd).size = L + R + (A.w + B.w) +
    (A.circ.size + B.circ.size) := by
  have e : ∀ {n : ℕ} (c d : QCircuit n), (c ++ d : QCircuit n).length = c.length + d.length :=
    fun c d => List.length_append
  show cw (R := R) A B + (onWires A.circ (sA A B kpos) ++ onWires B.circ (sB A B qpos kpos hd) :
    QCircuit (cw (R := R) A B)).length = _
  rw [e]
  simp only [cw, onWires, Circuit.size, List.length_map]

theorem compAlg_apply (σ : Matrix (Qubits L) (Qubits L) ℂ) (p : Qubits R) :
    (compAlg A B qpos kpos hd).plainChannel.apply (tm σ (basisDensity p)) =
      B.plainChannel.apply (tm ((A.channel (p ∘ kpos)).apply σ) (basisDensity (p ∘ qpos))) := by
  classical
  have main : ∀ y y' : Qubits L,
      (compAlg A B qpos kpos hd).plainChannel.apply
          (tm (Matrix.single y y' 1) (basisDensity p)) =
        B.plainChannel.apply (tm ((A.channel (p ∘ kpos)).apply (Matrix.single y y' 1))
          (basisDensity (p ∘ qpos))) := by
    intro y y'
    let inp : Fin (L + R) ↪ Fin (cw (R := R) A B) :=
      ⟨fun i => ⟨i.val, by have := i.2; unfold cw; omega⟩, fun _ _ h => by
        simpa [Fin.ext_iff] using h⟩
    let base : Qubits L → Qubits (cw (R := R) A B) := fun y a =>
      if h : a.val < L + R then Fin.append y p ⟨a.val, h⟩ else false
    have base_inp : ∀ z (i : Fin (L + R)), base z (inp i) = Fin.append z p i := by
      intro z i
      show (if h : i.val < L + R then Fin.append z p ⟨i.val, h⟩ else false) = _
      rw [dif_pos i.2]
    have base_hi : ∀ z (a : Fin (cw (R := R) A B)), L + R ≤ a.val → base z a = false := by
      intro z a ha
      show (if h : a.val < L + R then _ else false) = false
      rw [dif_neg (by omega)]
    have base_L : ∀ z (a : Fin (cw (R := R) A B)) (i : Fin L), a.val = i.val → base z a = z i := by
      intro z a i ha
      have : a = inp (Fin.castAdd R i) := Fin.ext ha
      rw [this, base_inp, Fin.append_left]
    have base_R : ∀ z (a : Fin (cw (R := R) A B)) (i : Fin R), a.val = L + i.val →
        base z a = p i := by
      intro z a i ha
      have : a = inp (Fin.natAdd L i) := Fin.ext ha
      rw [this, base_inp, Fin.append_right]
    let ψ : Qubits L → Qubits (cw (R := R) A B) → ℂ := fun z => Pi.single (base z) 1
    have ψ_ne : ∀ z v, ψ z v ≠ 0 → v = base z := by
      intro z v h
      by_contra e
      exact h (Pi.single_eq_of_ne e _)
    have hin : red inp (ψ y) (ψ y') = tm (Matrix.single y y' 1) (basisDensity p) := by
      rw [red_single, tm_single_basis]
      · have : ∀ z, base z ∘ inp = Fin.append z p := fun z => funext (base_inp z)
        rw [this, this]
      · intro a ha
        by_cases h : a.val < L + R
        · exact absurd (Fin.ext rfl : inp ⟨a.val, h⟩ = a) (ha _)
        · rw [base_hi _ _ (by omega), base_hi _ _ (by omega)]
    let rA : Fin L ↪ Fin (cw (R := R) A B) :=
      ⟨fun i => ⟨i.val, by have := i.2; unfold cw; omega⟩, fun _ _ h => by
        simpa [Fin.ext_iff] using h⟩
    have hrA : red rA (ψ y) (ψ y') = Matrix.single y y' 1 := by
      rw [red_single]
      · have : ∀ z, base z ∘ rA = z := fun z => funext fun i => base_L z _ i rfl
        rw [this, this]
      · intro a ha
        by_cases h : a.val < L + R
        · by_cases h' : a.val < L
          · exact absurd (Fin.ext rfl : rA ⟨a.val, h'⟩ = a) (ha _)
          · rw [base_R y a ⟨a.val - L, by omega⟩ (by simp only; omega),
              base_R y' a ⟨a.val - L, by omega⟩ (by simp only; omega)]
        · rw [base_hi _ _ (by omega), base_hi _ _ (by omega)]
    -- the whole algorithm
    have hC := red_run (compAlg A B qpos kpos hd) (fun i => i.elim0)
      (Function.Embedding.refl _) inp
      (fun i => by
        refine Fin.ext ?_
        show i.val = (Fin.natAdd 0 i).val
        simp)
      (B.outW.trans (sB A B qpos kpos hd)) (fun i => rfl) (ψ y) (ψ y')
    have pin : ∀ z v, ψ z v ≠ 0 → ∀ i : Fin (cw (R := R) A B),
        (∀ t : Fin (L + R), (compAlg A B qpos kpos hd).inW (Fin.natAdd 0 t) ≠ i) →
        v ((Function.Embedding.refl _) i) =
          padV (compAlg A B qpos kpos hd) (fun i => i.elim0) i := by
      intro z v hv i hi
      rw [ψ_ne z v hv]
      have : ¬ i.val < L + R := by
        intro h
        refine hi ⟨i.val, h⟩ (Fin.ext ?_)
        show (Fin.natAdd 0 (⟨i.val, h⟩ : Fin (L + R))).val = i.val
        simp
      rw [Function.Embedding.refl_apply, base_hi _ _ (by omega)]
      unfold padV
      rw [dif_neg]
      rintro ⟨t, _⟩
      exact t.elim0
    have hC' := hC (pin y) (pin y')
    erw [hin] at hC'
    show ((compAlg A B qpos kpos hd).channel _).apply _ = _
    rw [← hC']
    have hid : (onWires (compAlg A B qpos kpos hd).circ (Function.Embedding.refl _)) =
        (compAlg A B qpos kpos hd).circ := by
      unfold onWires
      refine (List.map_congr_left fun g _ => ?_).trans (List.map_id _)
      cases g
      rfl
    rw [hid]
    have hU : (compAlg A B qpos kpos hd).circ.unitary =
        (onWires B.circ (sB A B qpos kpos hd)).unitary *
          (onWires A.circ (sA A B kpos)).unitary := unitary_append _ _
    rw [hU]
    erw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    -- the decoder
    have hA := red_run A (p ∘ kpos) (sA A B kpos) rA
      (fun i => by
        refine Fin.ext ?_
        show i.val = pA A kpos (A.inW (Fin.natAdd sl i))
        unfold pA
        rw [place_on _ A.inW.injective]
        unfold tA
        rw [Fin.append_right])
      (A.outW.trans (sA A B kpos)) (fun i => rfl) (ψ y) (ψ y')
    have pinA : ∀ z v, ψ z v ≠ 0 → ∀ i : Fin A.w, (∀ t : Fin L, A.inW (Fin.natAdd sl t) ≠ i) →
        v (sA A B kpos i) = padV A (p ∘ kpos) i := by
      intro z v hv i hi
      rw [ψ_ne z v hv]
      by_cases h : ∃ k : Fin sl, A.inW (Fin.castAdd L k) = i
      · obtain ⟨k, rfl⟩ := h
        have e1 : (sA A B kpos (A.inW (Fin.castAdd L k))).val = L + (kpos k).val := by
          show pA A kpos _ = _
          unfold pA
          rw [place_on _ A.inW.injective]
          unfold tA
          rw [Fin.append_left]
        rw [base_R z _ (kpos k) e1, ← initV_other A (p ∘ kpos) (fun _ => false) _ hi, initV_inW,
          Fin.append_left]
        rfl
      · have hn : ∀ j, A.inW j ≠ i := by
          intro j hj
          induction j using Fin.addCases with
          | left k => exact h ⟨k, hj⟩
          | right t => exact hi t hj
        have e1 : (sA A B kpos i).val = L + R + i.val := by
          show pA A kpos _ = _
          unfold pA
          rw [place_off _ _ _ _ hn]
        rw [base_hi _ _ (by omega)]
        unfold padV
        rw [dif_neg h]
    have hA' := hA (pinA y) (pinA y')
    rw [hrA] at hA'
    -- the step
    have hq_off : ∀ (q : Fin qlen) (i : Fin A.w),
        sA A B kpos i ≠ ⟨L + (qpos q).val, by have := (qpos q).2; unfold cw; omega⟩ := by
      intro q i e
      exact pA_ne_q A qpos kpos hd i q (congrArg Fin.val e)
    let rB : Fin (M + qlen) ↪ Fin (cw (R := R) A B) :=
      ⟨fun i => sB A B qpos kpos hd (B.inW (Fin.natAdd 0 i)), fun a b h => by
        have := B.inW.injective ((sB A B qpos kpos hd).injective h)
        exact Fin.natAdd_injective _ _ this⟩
    have rB_val : ∀ i : Fin (M + qlen), (rB i).val =
        Fin.append (fun i => pA A kpos (A.outW i)) (fun q => L + (qpos q).val) i := by
      intro i
      show pB A B qpos kpos _ = _
      unfold pB
      rw [place_on _ B.inW.injective]
      unfold tB
      rw [Fin.append_right]
    have lft_rB : lft rB = A.outW.trans (sA A B kpos) := by
      ext i
      show (rB (Fin.castAdd qlen i)).val = _
      rw [rB_val, Fin.append_left]
      rfl
    have rgt_rB : ∀ q, (rgt rB q).val = L + (qpos q).val := by
      intro q
      show (rB (Fin.natAdd M q)).val = _
      rw [rB_val, Fin.append_right]
    have pinq : ∀ z v, ((onWires A.circ (sA A B kpos)).unitary *ᵥ ψ z) v ≠ 0 →
        v ∘ rgt rB = p ∘ qpos := by
      intro z v hv
      have P0 : Pinned (fun a => ∀ i, sA A B kpos i ≠ a) (base z) (ψ z) := by
        intro v hv a _
        rw [ψ_ne z v hv]
      have P1 := P0.onWires A.circ (sA A B kpos) (fun a ha i => ha i)
      funext q
      have e : rgt rB q = ⟨L + (qpos q).val, by have := (qpos q).2; unfold cw; omega⟩ :=
        Fin.ext (rgt_rB q)
      have := P1 v hv (rgt rB q) (fun i => by rw [e]; exact hq_off q i)
      exact this.trans (base_R z _ (qpos q) (rgt_rB q))
    have hrB := red_pinned rB (p ∘ qpos) _ _ (pinq y) (pinq y')
    rw [lft_rB, hA'] at hrB
    have hB := red_run B (fun i => i.elim0) (sB A B qpos kpos hd) rB (fun i => rfl)
      (B.outW.trans (sB A B qpos kpos hd)) (fun i => rfl)
      ((onWires A.circ (sA A B kpos)).unitary *ᵥ ψ y)
      ((onWires A.circ (sA A B kpos)).unitary *ᵥ ψ y')
    have pinB : ∀ z v, ((onWires A.circ (sA A B kpos)).unitary *ᵥ ψ z) v ≠ 0 →
        ∀ i : Fin B.w, (∀ t : Fin (M + qlen), B.inW (Fin.natAdd 0 t) ≠ i) →
        v (sB A B qpos kpos hd i) = padV B (fun i => i.elim0) i := by
      intro z v hv i hi
      have hn : ∀ j, B.inW j ≠ i := by
        intro j hj
        induction j using Fin.addCases with
        | left k => exact k.elim0
        | right t => exact hi t hj
      have e1 : (sB A B qpos kpos hd i).val = L + R + A.w + i.val := by
        show pB A B qpos kpos _ = _
        unfold pB
        rw [place_off _ _ _ _ hn]
      have P0 : Pinned (fun a => L + R + A.w ≤ a.val) (fun _ => false) (ψ z) := by
        intro v hv a ha
        rw [ψ_ne z v hv, base_hi _ _ (by omega)]
      have P1 := P0.onWires A.circ (sA A B kpos) (fun a ha j e => by
        have h1 := pA_lt A kpos j
        have h2 : pA A kpos j = a.val := congrArg Fin.val e
        omega)
      rw [P1 v hv _ (by omega)]
      unfold padV
      rw [dif_neg]
      rintro ⟨t, _⟩
      exact t.elim0
    refine (hB (pinB y) (pinB y')).trans ?_
    exact congrArg B.plainChannel.apply hrB
  rw [tm_expand σ (basisDensity p)]
  conv_rhs => rw [single_expand σ]
  simp only [apply_sum, apply_smul, tm_sum_left]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Finset.sum_congr rfl fun y' _ => ?_
  rw [main]
  have : ∀ (c : ℂ) (X : Matrix (Qubits M) (Qubits M) ℂ),
      tm (c • X) (basisDensity (p ∘ qpos)) = c • tm X (basisDensity (p ∘ qpos)) := by
    intro c X
    ext u v
    simp [tm, mul_assoc]
  rw [this, apply_smul]

end Comp

/-- The decoder of the first round does nothing. -/
def idAlg (M : ℕ) : QAlg 0 M M :=
  ⟨M, [], ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by
      have := Fin.val_eq_of_eq h
      simpa using this)⟩, Function.Embedding.refl _⟩

lemma idAlg_apply (M : ℕ) (x : Qubits 0) (σ : Matrix (Qubits M) (Qubits M) ℂ) :
    ((idAlg M).channel x).apply σ = σ := by
  rw [channel_apply]
  have : IsEmpty (Compl (idAlg M).outW) :=
    ⟨fun a => a.2 ⟨(a.1 : Fin M), rfl⟩⟩
  have k : ∀ e : Compl (idAlg M).outW → Bool, kop (idAlg M) x e = 1 := by
    intro e
    refine Matrix.ext fun (y : Qubits M) (z : Qubits M) => ?_
    have h1 : glue (idAlg M).outW y e = y := funext fun i => glue_on (idAlg M).outW y e i
    have h2 : initV (idAlg M) x z = z := by
      funext (i : Fin M)
      have e1 : (idAlg M).inW (Fin.natAdd 0 i) = i := Fin.ext (by
        show (Fin.natAdd 0 i).val = i.val
        simp)
      have := initV_inW (idAlg M) x z (Fin.natAdd 0 i)
      rw [e1, Fin.append_right] at this
      exact this
    show (1 : Matrix (Qubits M) (Qubits M) ℂ) (glue (idAlg M).outW y e) (initV (idAlg M) x z) = _
    exact congrArg₂ (fun a b => (1 : Matrix (Qubits M) (Qubits M) ℂ) a b) h1 h2
  simp only [k]
  rw [Fintype.sum_unique, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]

end TightPQRepetition.Main.Dev.L35Q
end

section
set_option autoImplicit false

/-! Lemma 3.5, quantum single copy: one round of the prover as a quantum algorithm. -/

namespace TightPQRepetition.Main.Dev.L35Q

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Prob
  TightPQRepetition.Main.Dev.Rev TightPQRepetition.Main.Dev.Circ
open scoped Kronecker ComplexOrder MatrixOrder

/-! ## Linear algebra of basis vectors -/

lemma red_sum {k N : ℕ} {ι κ : Type*} (r : Fin k ↪ Fin N) (s : Finset ι) (t : Finset κ)
    (α : ι → ℂ) (β : κ → ℂ) (ψ : ι → Qubits N → ℂ) (χ : κ → Qubits N → ℂ) :
    red r (∑ i ∈ s, α i • ψ i) (∑ j ∈ t, β j • χ j) =
      ∑ i ∈ s, ∑ j ∈ t, (α i * star (β j)) • red r (ψ i) (χ j) := by
  ext y y'
  simp only [red_apply_sum, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := s) (t := t)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => by ring

lemma red_single_ne {k N : ℕ} (r : Fin k ↪ Fin N) (u u' : Qubits N)
    (h : ∃ a, (∀ i, r i ≠ a) ∧ u a ≠ u' a) :
    red r (Pi.single u 1) (Pi.single u' 1) = 0 := by
  obtain ⟨a, ha, hne⟩ := h
  ext y y'
  rw [red_eq_sum, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  split_ifs with h1
  swap
  · rfl
  by_cases hv : v = u
  · subst hv
    have : Function.extend r y' v ≠ u' := by
      intro e
      apply hne
      rw [← e, ext_not r _ _ _ ha]
    rw [Pi.single_eq_of_ne this, star_zero, mul_zero]
  · rw [Pi.single_eq_of_ne hv, zero_mul]

lemma vecMulVec_expand {α : Type} [Fintype α] [DecidableEq α] (Φ : α → ℂ) :
    vecMulVec Φ (star Φ) = ∑ a, ∑ b, (Φ a * star (Φ b)) • Matrix.single a b (1 : ℂ) := by
  conv_lhs => rw [single_expand (vecMulVec Φ (star Φ))]
  rfl

lemma vecMulVec_sum_single {α ι : Type} [Fintype α] [DecidableEq α] (s : Finset ι) (c : ι → ℂ)
    (m : ι → α) :
    vecMulVec (∑ i ∈ s, c i • Pi.single (m i) (1 : ℂ)) (star (∑ i ∈ s, c i • Pi.single (m i) 1)) =
      ∑ i ∈ s, ∑ j ∈ s, (c i * star (c j)) • Matrix.single (m i) (m j) (1 : ℂ) := by
  ext x y
  simp only [vecMulVec_apply, Pi.star_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    star_sum, Finset.sum_mul_sum, Matrix.sum_apply, Matrix.smul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.single_apply, Pi.single_apply, Pi.single_apply]
  by_cases h1 : x = m i <;> by_cases h2 : y = m j <;> simp [h1, h2, eq_comm]

lemma flipMask_map {n N : ℕ} (e : Fin n ↪ Fin N) (w : List (Fin n)) (x : Bits) (i : Fin n) :
    flipMask (w.map e) x (e i) = flipMask w x i := by
  rw [Bool.eq_iff_iff, flipMask_iff, flipMask_iff]
  refine exists_congr fun k => and_congr_left fun _ => ?_
  rw [List.getElem?_map]
  constructor
  · intro h
    obtain ⟨a, ha, he⟩ := Option.map_eq_some_iff.1 h
    rw [ha, e.injective he]
  · intro h
    rw [h]
    rfl

lemma flipMask_ofFn {k N : ℕ} (g : Fin k ↪ Fin N) (c : Qubits k) (i : Fin k) :
    flipMask (List.ofFn g) (toBits c) (g i) = c i := by
  rw [Bool.eq_iff_iff, flipMask_iff]
  unfold toBits
  constructor
  · rintro ⟨m, h1, h2⟩
    rw [List.getElem?_ofFn] at h1 h2
    split_ifs at h1 h2 with h
    have : (⟨m, h⟩ : Fin k) = i := g.injective (Option.some.inj h1)
    rw [← this]
    exact Option.some.inj h2
  · intro h
    refine ⟨i.val, ?_, ?_⟩ <;> rw [List.getElem?_ofFn, dif_pos i.2] <;> simp [h]

/-! ## The wires of one round -/

abbrev SI (n h qlen ocl a g1 g2 : ℕ) :=
  Fin n ⊕ (Fin h ⊕ (Fin qlen ⊕ (Fin h ⊕ (Fin ocl ⊕ (Fin a ⊕ (Fin g1 ⊕ Fin g2))))))

abbrev SW (n h qlen ocl a g1 g2 : ℕ) := n + (h + (qlen + (h + (ocl + (a + (g1 + g2))))))

def se (n h qlen ocl a g1 g2 : ℕ) : SI n h qlen ocl a g1 g2 ≃ Fin (SW n h qlen ocl a g1 g2) :=
  (Equiv.sumCongr (Equiv.refl _) <|
    (Equiv.sumCongr (Equiv.refl _) <|
      (Equiv.sumCongr (Equiv.refl _) <|
        (Equiv.sumCongr (Equiv.refl _) <|
          (Equiv.sumCongr (Equiv.refl _) <|
            (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv).trans
              finSumFinEquiv).trans finSumFinEquiv).trans finSumFinEquiv).trans
                finSumFinEquiv).trans finSumFinEquiv

lemma out_cases {n h a : ℕ} {P : Fin (n + h + (a + 0)) → Prop}
    (p1 : ∀ i : Fin n, P (Fin.castAdd _ (Fin.castAdd h i)))
    (p2 : ∀ i : Fin h, P (Fin.castAdd _ (Fin.natAdd n i)))
    (p3 : ∀ i : Fin a, P (Fin.natAdd (n + h) (Fin.castAdd 0 i))) (x : Fin (n + h + (a + 0))) :
    P x := by
  induction x using Fin.addCases with
  | left x =>
    induction x using Fin.addCases with
    | left i => exact p1 i
    | right i => exact p2 i
  | right x =>
    induction x using Fin.addCases with
    | left i => exact p3 i
    | right i => exact i.elim0

section Step

variable {n h qlen ocl a : ℕ} (U : QCircuit n) (wIn : List (Fin n)) (ow : Fin ocl ↪ Fin n)
  (sg : Fin h → Bool ⊕ (Fin qlen ⊕ Fin ocl))
  (F1 F2 : (ℕ → Bool) → List Bool)

def Xm (κ : Qubits h) (q : Qubits qlen) : Bits := F1 (inp (toBits κ ++ toBits q))

def ansm (a : ℕ) (κ : Qubits h) (q : Qubits qlen) (c : Qubits ocl) : Qubits a :=
  ofBits a (F2 (inp (toBits κ ++ toBits q ++ toBits c)))

def updm (κ : Qubits h) (q : Qubits qlen) (c : Qubits ocl) : Qubits h :=
  fun i => xor (κ i) (Sum.elim id (Sum.elim q c) (sg i))

noncomputable def Am (κ : Qubits h) (q : Qubits qlen) (Φ : Qubits (n + h) → ℂ) : Qubits n → ℂ :=
  U.unitary *ᵥ (loadX wIn (Xm F1 κ q) *ᵥ fun z => Φ (Fin.append z κ))

noncomputable def Psim (κ : Qubits h) (q : Qubits qlen) (c : Qubits ocl)
    (Φ : Qubits (n + h) → ℂ) : Qubits (n + h) → ℂ :=
  fun m => if sndBits m = updm sg κ q c ∧ fstBits m ∘ ow = c then
    Am U wIn F1 κ q Φ (fstBits m) else 0

lemma Psim_eq (κ : Qubits h) (q : Qubits qlen) (c : Qubits ocl) (Φ : Qubits (n + h) → ℂ) :
    Psim U wIn ow sg F1 κ q c Φ = ∑ u : Qubits n,
      (if u ∘ ow = c then Am U wIn F1 κ q Φ u else 0) •
        Pi.single (Fin.append u (updm sg κ q c)) (1 : ℂ) := by
  funext m
  obtain ⟨z, k, rfl⟩ : ∃ u v, m = Fin.append u v := ⟨_, _, (append_fst_snd m).symm⟩
  rw [Finset.sum_apply, Finset.sum_eq_single z]
  · unfold Psim
    rw [fst_append, snd_append, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    simp only [append_inj_iff, true_and]
    by_cases h1 : k = updm sg κ q c <;> by_cases h2 : z ∘ ow = c <;> simp [h1, h2]
  · intro u _ hu
    rw [Pi.smul_apply, Pi.single_eq_of_ne, smul_zero]
    intro e
    exact hu ((append_inj_iff _ _ _ _).1 e).1.symm
  · simp

lemma inpOf_eq {N nx : ℕ} (iw : Fin nx → Fin N) (y : Qubits N) (c : Qubits nx)
    (h : ∀ i, y (iw i) = c i) : inpOf iw y = inp (toBits c) := by
  funext i
  unfold inpOf inp toBits
  split_ifs with hi
  · rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn, h]
  · rw [List.getD_eq_default _ _ (by simpa using hi)]

/-- A netlist run on fresh wires, followed by XORing its outputs into target wires. -/
lemma exists_netload {nx s : ℕ} (F : (ℕ → Bool) → List Bool) (hF : Net F s) :
    ∃ (g : ℕ), g ≤ s ∧ ∃ α : Qubits nx → Qubits g,
      ∀ (N : ℕ) (iw : Fin nx → Fin N) (aw : Fin g → Fin N), Function.Injective aw →
      (∀ i k, iw i ≠ aw k) → ∃ (c : QCircuit N) (srcs : List (Bool ⊕ Fin N)), c.length ≤ 9 * g ∧
        (∀ (y : Qubits N) (x : Qubits nx), (∀ i, y (iw i) = x i) → (∀ k, y (aw k) = false) →
          ∀ y' : Qubits N, (∀ b, (∀ k, aw k ≠ b) → y' b = y b) → (∀ k, y' (aw k) = α x k) →
            Maps c y y' ∧ srcs.map (Sum.elim id y') = F (inp (toBits x))) ∧
        (∀ b, Sum.inr b ∈ srcs → ∃ k, aw k = b) := by
  obtain ⟨gs, ps, hlen, _, hFx⟩ := hF
  refine ⟨gs.length, hlen, fun x k => (vals (inp (toBits x)) gs).getD k false,
    fun N iw aw haw hd => ?_⟩
  obtain ⟨c, hc, hsim⟩ := exists_sim iw gs aw haw hd
  refine ⟨c, ps.map fun p => if hp : p < gs.length then Sum.inr (aw ⟨p, hp⟩) else Sum.inl false, hc,
    fun y x hx hz y' hoff hon => ?_, fun b hb => ?_⟩
  · obtain ⟨y'', h1, h2, h3⟩ := hsim y hz
    rw [inpOf_eq iw y x hx] at h3
    have e : y'' = y' := by
      funext b
      by_cases hb : ∃ k, aw k = b
      · obtain ⟨k, rfl⟩ := hb
        rw [h3, hon]
      · rw [h2 b (not_exists.1 hb), hoff b (not_exists.1 hb)]
    subst e
    refine ⟨h1, ?_⟩
    rw [hFx, List.map_map]
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp]
    split_ifs with hp
    · exact h3 ⟨p, hp⟩
    · rw [List.getD_eq_default _ _ (by rw [length_vals]; omega)]
      rfl
  · obtain ⟨p, _, hp⟩ := List.mem_map.1 hb
    split_ifs at hp with h
    exact ⟨⟨p, h⟩, Sum.inr.inj hp⟩

/-- XORing a source into each wire of a block. -/
lemma exists_block {N k : ℕ} (g : Fin k ↪ Fin N) (src : Fin k → Bool ⊕ Fin N)
    (hs : ∀ t b, src t = Sum.inr b → ∀ t', g t' ≠ b) :
    ∃ c : QCircuit N, c.length ≤ k ∧ ∀ y y' : Qubits N,
      (∀ t, y' (g t) = xor (y (g t)) (Sum.elim id y (src t))) →
      (∀ b, (∀ t, g t ≠ b) → y' b = y b) → Maps c y y' := by
  obtain ⟨c, hc, hm⟩ := exists_xorLoad (List.ofFn g) (List.ofFn src)
    (List.nodup_ofFn.2 g.injective) (fun b hb hw => by
      obtain ⟨t, ht⟩ := List.mem_ofFn.1 hb
      obtain ⟨t', ht'⟩ := List.mem_ofFn.1 hw
      exact hs t b ht t' ht')
  refine ⟨c, by simpa using hc, fun y y' h1 h2 => ?_⟩
  have e : y' = fun a => xor (y a) (flipMask (List.ofFn g) ((List.ofFn src).map (Sum.elim id y)) a) := by
    funext a
    have em : (List.ofFn src).map (Sum.elim id y) = toBits (fun t => Sum.elim id y (src t)) := by
      rw [List.map_ofFn]; rfl
    rw [em]
    by_cases ha : ∃ t, g t = a
    · obtain ⟨t, rfl⟩ := ha
      rw [flipMask_ofFn, h1]
    · rw [flipMask_notMem, Bool.xor_false, h2 a (not_exists.1 ha)]
      rw [List.mem_ofFn]
      exact ha
  rw [e]
  exact hm y

lemma core_single {N : ℕ} (e : Fin n ↪ Fin N) (y : Qubits N) :
    (onWires U e).unitary *ᵥ Pi.single y (1 : ℂ) =
      ∑ u : Qubits n, U.unitary u (y ∘ e) • Pi.single (Function.extend e u y) (1 : ℂ) := by
  funext v
  rw [onWires_mulVec, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, Matrix.mulVec, dotProduct]
  by_cases hv : ∀ b, (∀ i, e i ≠ b) → v b = y b
  · have h1 : ∀ u' : Qubits n, Function.extend e u' v = y ↔ u' = y ∘ e := by
      intro u'
      constructor
      · intro h
        rw [← h]
        exact funext fun i => (ext_emb e u' v i).symm
      · intro h
        funext b
        by_cases hb : ∃ i, e i = b
        · obtain ⟨i, rfl⟩ := hb
          rw [ext_emb, h]; rfl
        · rw [ext_not e _ _ _ (not_exists.1 hb), hv b (not_exists.1 hb)]
    have h2 : ∀ u : Qubits n, v = Function.extend e u y ↔ u = v ∘ e := by
      intro u
      constructor
      · intro h
        rw [h]
        exact funext fun i => (ext_emb e u y i).symm
      · intro h
        funext b
        by_cases hb : ∃ i, e i = b
        · obtain ⟨i, rfl⟩ := hb
          rw [ext_emb, h]; rfl
        · rw [ext_not e _ _ _ (not_exists.1 hb), hv b (not_exists.1 hb)]
    simp only [h1, h2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  · have h1 : ∀ u' : Qubits n, Function.extend e u' v ≠ y := by
      intro u' h
      apply hv
      intro b hb
      rw [← h, ext_not e _ _ _ hb]
    have h2 : ∀ u : Qubits n, v ≠ Function.extend e u y := by
      intro u h
      apply hv
      intro b hb
      rw [h, ext_not e _ _ _ hb]
    simp only [if_neg (h1 _), if_neg (h2 _), mul_zero, Finset.sum_const_zero]

set_option maxHeartbeats 1000000 in
theorem exists_step (hwIn : wIn.Nodup) (s1 s2 : ℕ) (h1 : Net F1 s1) (h2 : Net F2 s2) (a : ℕ) :
    ∃ B : QAlg 0 (n + h + qlen) (n + h + (a + 0)),
      B.size ≤ 2 * n + 5 * h + qlen + 3 * ocl + 3 * a + 10 * s1 + 10 * s2 + U.length + wIn.length ∧
      ∀ (Φ : Qubits (n + h) → ℂ) (q : Qubits qlen),
        B.plainChannel.apply (tm (vecMulVec Φ (star Φ)) (basisDensity q)) =
          ∑ κ : Qubits h, ∑ c : Qubits ocl,
            tm (vecMulVec (Psim U wIn ow sg F1 κ q c Φ) (star (Psim U wIn ow sg F1 κ q c Φ)))
              (tm (basisDensity (ansm F2 a κ q c)) (1 : Matrix (Qubits 0) (Qubits 0) ℂ)) := by
  classical
  obtain ⟨g1, hg1, α1, N1⟩ := exists_netload (nx := h + qlen) F1 h1
  obtain ⟨g2, hg2, α2, N2⟩ := exists_netload (nx := h + qlen + ocl) F2 h2
  let W := SW n h qlen ocl a g1 g2
  let e := se n h qlen ocl a g1 g2
  let wz : Fin n ↪ Fin W := ⟨fun i => e (.inl i), fun x y hxy => by simpa using e.injective hxy⟩
  let wk : Fin h ↪ Fin W := ⟨fun i => e (.inr (.inl i)),
    fun x y hxy => by simpa using e.injective hxy⟩
  let wq : Fin qlen ↪ Fin W := ⟨fun i => e (.inr (.inr (.inl i))),
    fun x y hxy => by simpa using e.injective hxy⟩
  let wG : Fin h ↪ Fin W := ⟨fun i => e (.inr (.inr (.inr (.inl i)))),
    fun x y hxy => by simpa using e.injective hxy⟩
  let wc : Fin ocl ↪ Fin W := ⟨fun i => e (.inr (.inr (.inr (.inr (.inl i))))),
    fun x y hxy => by simpa using e.injective hxy⟩
  let wa : Fin a ↪ Fin W := ⟨fun i => e (.inr (.inr (.inr (.inr (.inr (.inl i)))))),
    fun x y hxy => by simpa using e.injective hxy⟩
  let wα : Fin g1 ↪ Fin W := ⟨fun i => e (.inr (.inr (.inr (.inr (.inr (.inr (.inl i))))))),
    fun x y hxy => by simpa using e.injective hxy⟩
  let wβ : Fin g2 ↪ Fin W := ⟨fun i => e (.inr (.inr (.inr (.inr (.inr (.inr (.inr i))))))),
    fun x y hxy => by simpa using e.injective hxy⟩
  let st : Qubits n → Qubits h → Qubits qlen → Qubits h → Qubits ocl → Qubits a → Qubits g1 →
      Qubits g2 → Qubits W := fun z k q G c A α β w =>
    Sum.elim z (Sum.elim k (Sum.elim q (Sum.elim G (Sum.elim c (Sum.elim A (Sum.elim α β))))))
      (e.symm w)
  have stz : ∀ z k q G c A α β i, st z k q G c A α β (wz i) = z i := by
    intro z k q G c A α β i
    show Sum.elim _ _ (e.symm (e (.inl i))) = _
    rw [e.symm_apply_apply]
    rfl
  have stk : ∀ z k q G c A α β i, st z k q G c A α β (wk i) = k i := by
    intro z k q G c A α β i
    show Sum.elim _ _ (e.symm (e (.inr (.inl i)))) = _
    rw [e.symm_apply_apply]
    rfl
  have stq : ∀ z k q G c A α β i, st z k q G c A α β (wq i) = q i := by
    intro z k q G c A α β i
    show Sum.elim _ _ (e.symm (e (.inr (.inr (.inl i))))) = _
    rw [e.symm_apply_apply]
    rfl
  have stG : ∀ z k q G c A α β i, st z k q G c A α β (wG i) = G i := by
    intro z k q G c A α β i
    show Sum.elim _ _ (e.symm (e (.inr (.inr (.inr (.inl i)))))) = _
    rw [e.symm_apply_apply]
    rfl
  have stc : ∀ z k q G c A α β i, st z k q G c A α β (wc i) = c i := by
    intro z k q G c A α β i
    show Sum.elim _ _ (e.symm (e (.inr (.inr (.inr (.inr (.inl i))))))) = _
    rw [e.symm_apply_apply]
    rfl
  have sta : ∀ z k q G c A α β i, st z k q G c A α β (wa i) = A i := by
    intro z k q G c A α β i
    show Sum.elim _ _ (e.symm (e (.inr (.inr (.inr (.inr (.inr (.inl i)))))))) = _
    rw [e.symm_apply_apply]
    rfl
  have stα : ∀ z k q G c A α β i, st z k q G c A α β (wα i) = α i := by
    intro z k q G c A α β i
    show Sum.elim _ _ (e.symm (e (.inr (.inr (.inr (.inr (.inr (.inr (.inl i))))))))) = _
    rw [e.symm_apply_apply]
    rfl
  have stβ : ∀ z k q G c A α β i, st z k q G c A α β (wβ i) = β i := by
    intro z k q G c A α β i
    show Sum.elim _ _ (e.symm (e (.inr (.inr (.inr (.inr (.inr (.inr (.inr i))))))))) = _
    rw [e.symm_apply_apply]
    rfl
  have wires : ∀ (P : Fin W → Prop), (∀ i, P (wz i)) → (∀ i, P (wk i)) → (∀ i, P (wq i)) →
      (∀ i, P (wG i)) → (∀ i, P (wc i)) → (∀ i, P (wa i)) → (∀ i, P (wα i)) →
      (∀ i, P (wβ i)) → ∀ w, P w := by
    intro P a1 a2 a3 a4 a5 a6 a7 a8 w
    obtain ⟨x, rfl⟩ := e.surjective w
    rcases x with i | i | i | i | i | i | i | i
    exacts [a1 i, a2 i, a3 i, a4 i, a5 i, a6 i, a7 i, a8 i]
  -- distinctness of the blocks
  have ne : ∀ x y : SI n h qlen ocl a g1 g2, x ≠ y → e x ≠ e y := fun x y hxy h => hxy (e.injective h)
  have sne : ∀ (x y : SI n h qlen ocl a g1 g2), e x = e y → x = y := fun x y h => e.injective h
  -- the pieces of the circuit
  obtain ⟨V1, l1, m1⟩ := exists_block wG (fun j => Sum.inr (wk j)) (fun t b hb t' hc => by
    have := (Sum.inr.inj hb).trans hc.symm
    exact absurd (sne _ _ this) (by simp))
  let iw1 : Fin (h + qlen) → Fin W := Fin.append wG wq
  obtain ⟨V2, src1, l2, m2, hs1⟩ := N1 W iw1 wα wα.injective (fun i k hik => by
    simp only [iw1] at hik
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left] at hik; exact absurd (sne _ _ hik) (by simp)
    | right i => rw [Fin.append_right] at hik; exact absurd (sne _ _ hik) (by simp))
  obtain ⟨V3, l3, m3⟩ := exists_xorLoad (wIn.map wz) src1 (hwIn.map wz.injective)
    (fun b hb hw => by
      obtain ⟨k, rfl⟩ := hs1 b hb
      obtain ⟨i, _, hi⟩ := List.mem_map.1 hw
      exact absurd (sne _ _ hi) (by simp))
  obtain ⟨V4, l4, m4⟩ := exists_block wc (fun t => Sum.inr (wz (ow t))) (fun t b hb t' hc => by
    have := (Sum.inr.inj hb).trans hc.symm
    exact absurd (sne _ _ this) (by simp))
  obtain ⟨V5, l5, m5⟩ := exists_block wk
    (fun j => Sum.elim Sum.inl (Sum.elim (fun t => Sum.inr (wq t)) (fun t => Sum.inr (wc t))) (sg j))
    (fun j b hb t' hc => by
      rcases hsg : sg j with x | x | x
      · rw [hsg] at hb; exact absurd hb (by simp)
      · rw [hsg] at hb
        have := (Sum.inr.inj hb).trans hc.symm
        exact absurd (sne _ _ this) (by simp)
      · rw [hsg] at hb
        have := (Sum.inr.inj hb).trans hc.symm
        exact absurd (sne _ _ this) (by simp))
  let iw2 : Fin (h + qlen + ocl) → Fin W := Fin.append (Fin.append wG wq) wc
  obtain ⟨V6, src2, l6, m6, hs2⟩ := N2 W iw2 wβ wβ.injective (fun i k hik => by
    simp only [iw2] at hik
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left] at hik
      induction i using Fin.addCases with
      | left i => rw [Fin.append_left] at hik; exact absurd (sne _ _ hik) (by simp)
      | right i => rw [Fin.append_right] at hik; exact absurd (sne _ _ hik) (by simp)
    | right i => rw [Fin.append_right] at hik; exact absurd (sne _ _ hik) (by simp))
  obtain ⟨V7, l7, m7⟩ := exists_block wa (fun t => src2.getD t.val (Sum.inl false))
    (fun t b hb t' hc => by
      have hmem : Sum.inr b ∈ src2 := by
        rw [List.getD_eq_getElem?_getD] at hb
        cases hx : src2[t.val]? with
        | none => rw [hx] at hb; exact absurd hb (by simp)
        | some v =>
          rw [hx] at hb
          simp only [Option.getD_some] at hb
          rw [← hb]
          exact List.mem_of_getElem? hx
      obtain ⟨k, hk⟩ := hs2 b hmem
      have := hk.trans hc.symm
      exact absurd (sne _ _ this) (by simp))
  let pre : QCircuit W := V1 ++ V2 ++ V3
  let post : QCircuit W := V4 ++ V5 ++ V6 ++ V7
  let circ : QCircuit W := pre ++ onWires U wz ++ post
  have hW : W = n + (h + (qlen + (h + (ocl + (a + (g1 + g2)))))) := rfl
  have vz : ∀ i, (wz i).val = i.val := fun i => by
    rfl
  have vk : ∀ i, (wk i).val = n + i.val := fun i => by
    rfl
  have vq : ∀ i, (wq i).val = n + (h + i.val) := fun i => by
    rfl
  let inB : Fin (0 + (n + h + qlen)) ↪ Fin W :=
    ⟨fun i => ⟨i.val, by have := i.2; omega⟩, fun x y hxy => by
      simpa [Fin.ext_iff] using hxy⟩
  let oB : Fin (n + h + (a + 0)) → Fin W :=
    Fin.append (fun i : Fin (n + h) => (⟨i.val, by have := i.2; omega⟩ : Fin W))
      (Fin.append (fun i => wa i) (fun i : Fin 0 => i.elim0))
  have oBz : ∀ i : Fin n, oB (Fin.castAdd _ (Fin.castAdd h i)) = wz i := by
    intro i
    simp only [oB, Fin.append_left]
    exact Fin.ext (vz i).symm
  have oBk : ∀ i : Fin h, oB (Fin.castAdd _ (Fin.natAdd n i)) = wk i := by
    intro i
    simp only [oB, Fin.append_left]
    exact Fin.ext (vk i).symm
  have oBa : ∀ i : Fin a, oB (Fin.natAdd (n + h) (Fin.castAdd 0 i)) = wa i := by
    intro i
    simp only [oB, Fin.append_right, Fin.append_left]
  have oBinj : Function.Injective oB := by
    intro x
    induction x using out_cases with
    | p1 i =>
      intro y hy
      induction y using out_cases with
      | p1 j => rw [oBz, oBz] at hy; rw [wz.injective hy]
      | p2 j => rw [oBz, oBk] at hy; exact absurd (sne _ _ hy) (by simp)
      | p3 j => rw [oBz, oBa] at hy; exact absurd (sne _ _ hy) (by simp)
    | p2 i =>
      intro y hy
      induction y using out_cases with
      | p1 j => rw [oBk, oBz] at hy; exact absurd (sne _ _ hy) (by simp)
      | p2 j => rw [oBk, oBk] at hy; rw [wk.injective hy]
      | p3 j => rw [oBk, oBa] at hy; exact absurd (sne _ _ hy) (by simp)
    | p3 i =>
      intro y hy
      induction y using out_cases with
      | p1 j => rw [oBa, oBz] at hy; exact absurd (sne _ _ hy) (by simp)
      | p2 j => rw [oBa, oBk] at hy; exact absurd (sne _ _ hy) (by simp)
      | p3 j => rw [oBa, oBa] at hy; rw [wa.injective hy]
  let outB : Fin (n + h + (a + 0)) ↪ Fin W := ⟨oB, oBinj⟩
  let B : QAlg 0 (n + h + qlen) (n + h + (a + 0)) := ⟨W, circ, inB, outB⟩
  refine ⟨B, ?_, fun Φ q => ?_⟩
  · have e1 : ∀ c d : QCircuit W, (c ++ d : QCircuit W).length = c.length + d.length :=
      fun c d => List.length_append
    have e2 : (onWires U wz : QCircuit W).length = U.length := List.length_map _
    have e3 : (wIn.map wz).length = wIn.length := List.length_map _
    show W + circ.length ≤ _
    simp only [circ, pre, post, e1, e2]
    rw [e3] at l3
    omega
  -- the action on basis states
  let q0 : Qubits h := fun _ => false
  let c0 : Qubits ocl := fun _ => false
  let a0 : Qubits a := fun _ => false
  let x0 : Qubits g1 := fun _ => false
  let y0 : Qubits g2 := fun _ => false
  let f : Qubits h → Qubits n := fun k i => flipMask wIn (Xm F1 k q) i
  let al : Qubits h → Qubits g1 := fun k => α1 (Fin.append k q)
  let cc : Qubits n → Qubits ocl := fun u => u ∘ ow
  let be : Qubits h → Qubits ocl → Qubits g2 := fun k c => α2 (Fin.append (Fin.append k q) c)
  let fin : Qubits h → Qubits n → Qubits W := fun k u =>
    st u (updm sg k q (cc u)) q k (cc u) (ansm F2 a k q (cc u)) (al k) (be k (cc u))
  let start : Qubits n → Qubits h → Qubits W := fun z k => st z k q q0 c0 a0 x0 y0
  have act1 : ∀ (z : Qubits n) (k : Qubits h),
      Maps pre (start z k) (st (fun i => xor (z i) (f k i)) k q k c0 a0 (al k) y0) := by
    intro z k
    have M1 : Maps V1 (start z k) (st z k q k c0 a0 x0 y0) := by
      refine m1 _ _ (fun t => ?_) (fun b hb => ?_)
      · simp [start, stG, stk, q0]
      · revert hb
        refine wires (fun b => (∀ t, wG t ≠ b) → st z k q k c0 a0 x0 y0 b = start z k b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ b <;> intro i hb <;>
          first
          | exact absurd rfl (hb i)
          | (simp only [start, stz, stk, stq, stG, stc, sta, stα, stβ]; done)
          | skip
    have hx : ∀ i, st z k q k c0 a0 x0 y0 (iw1 i) = Fin.append k q i := by
      intro i
      induction i using Fin.addCases with
      | left i => simp only [iw1, Fin.append_left, stG]
      | right i => simp only [iw1, Fin.append_right, stq]
    have M2 := m2 (st z k q k c0 a0 x0 y0) (Fin.append k q) hx (fun j => by rw [stα])
      (st z k q k c0 a0 (al k) y0) (fun b hb => by
        revert hb
        refine wires (fun b => (∀ t, wα t ≠ b) → st z k q k c0 a0 (al k) y0 b = st z k q k c0 a0 x0 y0 b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ b <;> intro i hb <;>
          simp only [stz, stk, stq, stG, stc, sta, stα, stβ]
        exact absurd rfl (hb i)) (fun j => by rw [stα])
    have hX : src1.map (Sum.elim id (st z k q k c0 a0 (al k) y0)) = Xm F1 k q := by
      rw [M2.2]
      unfold Xm toBits
      rw [List.ofFn_fin_append]
    have M3 : Maps V3 (st z k q k c0 a0 (al k) y0)
        (st (fun i => xor (z i) (f k i)) k q k c0 a0 (al k) y0) := by
      have := m3 (st z k q k c0 a0 (al k) y0)
      rw [hX] at this
      have e4 : (fun b => xor (st z k q k c0 a0 (al k) y0 b)
          (flipMask (wIn.map wz) (Xm F1 k q) b)) =
          st (fun i => xor (z i) (f k i)) k q k c0 a0 (al k) y0 := by
        funext b
        have off : ∀ b, (∀ i, wz i ≠ b) → flipMask (wIn.map wz) (Xm F1 k q) b = false := by
          intro b hb
          refine flipMask_notMem _ _ _ (fun hm => ?_)
          obtain ⟨i, _, hi⟩ := List.mem_map.1 hm
          exact hb i hi
        revert b
        refine wires _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        · intro i
          rw [flipMask_map wz, stz, stz]
        all_goals
          intro i
          rw [off, Bool.xor_false]
          · simp only [stk, stq, stG, stc, sta, stα, stβ]
          · intro j hj
            exact absurd (sne _ _ hj) (by simp)
      rwa [e4] at this
    exact (M1.append M2.1).append M3
  have act2 : ∀ (k : Qubits h) (u : Qubits n),
      Maps post (st u k q k c0 a0 (al k) y0) (fin k u) := by
    intro k u
    have M4 : Maps V4 (st u k q k c0 a0 (al k) y0) (st u k q k (cc u) a0 (al k) y0) := by
      refine m4 _ _ (fun t => ?_) (fun b hb => ?_)
      · simp [stc, stz, c0, cc]
      · revert hb
        refine wires (fun b => (∀ t, wc t ≠ b) → st u k q k (cc u) a0 (al k) y0 b = st u k q k c0 a0 (al k) y0 b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ b <;> intro i hb <;>
          first
          | exact absurd rfl (hb i)
          | (simp only [stz, stk, stq, stG, stc, sta, stα, stβ]; done)
          | skip
    have M5 : Maps V5 (st u k q k (cc u) a0 (al k) y0)
        (st u (updm sg k q (cc u)) q k (cc u) a0 (al k) y0) := by
      refine m5 _ _ (fun t => ?_) (fun b hb => ?_)
      · rw [stk, stk]
        unfold updm
        congr 1
        rcases sg t with x | x | x
        · rfl
        · show q x = st _ _ _ _ _ _ _ _ (wq x)
          rw [stq]
        · show cc u x = st _ _ _ _ _ _ _ _ (wc x)
          rw [stc]
      · revert hb
        refine wires (fun b => (∀ t, wk t ≠ b) →
          st u (updm sg k q (cc u)) q k (cc u) a0 (al k) y0 b = st u k q k (cc u) a0 (al k) y0 b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ b <;> intro i hb <;>
          first
          | exact absurd rfl (hb i)
          | (simp only [stz, stk, stq, stG, stc, sta, stα, stβ]; done)
          | skip
    let k' := updm sg k q (cc u)
    have hx : ∀ i, st u k' q k (cc u) a0 (al k) y0 (iw2 i) = Fin.append (Fin.append k q) (cc u) i := by
      intro i
      induction i using Fin.addCases with
      | left i =>
        induction i using Fin.addCases with
        | left i => simp only [iw2, Fin.append_left, stG]
        | right i => simp only [iw2, Fin.append_left, Fin.append_right, stq]
      | right i => simp only [iw2, Fin.append_right, stc]
    have M6 := m6 (st u k' q k (cc u) a0 (al k) y0) _ hx (fun j => by rw [stβ])
      (st u k' q k (cc u) a0 (al k) (be k (cc u))) (fun b hb => by
        revert hb
        refine wires (fun b => (∀ t, wβ t ≠ b) →
          st u k' q k (cc u) a0 (al k) (be k (cc u)) b = st u k' q k (cc u) a0 (al k) y0 b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ b <;> intro i hb <;>
          simp only [stz, stk, stq, stG, stc, sta, stα, stβ]
        exact absurd rfl (hb i)) (fun j => by rw [stβ])
    have M7 : Maps V7 (st u k' q k (cc u) a0 (al k) (be k (cc u))) (fin k u) := by
      refine m7 _ _ (fun t => ?_) (fun b hb => ?_)
      · simp only [fin, sta, a0, Bool.false_xor]
        have : Sum.elim id (st u k' q k (cc u) a0 (al k) (be k (cc u)))
            (src2.getD t.val (Sum.inl false)) =
            (src2.map (Sum.elim id (st u k' q k (cc u) a0 (al k) (be k (cc u))))).getD t.val false := by
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
          cases src2[t.val]? <;> rfl
        refine Eq.trans ?_ this.symm
        rw [M6.2]
        unfold ansm ofBits toBits
        rw [List.ofFn_fin_append, List.ofFn_fin_append]
      · revert hb
        refine wires (fun b => (∀ t, wa t ≠ b) →
          fin k u b = st u k' q k (cc u) a0 (al k) (be k (cc u)) b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ b <;> intro i hb <;>
          first
          | exact absurd rfl (hb i)
          | (simp only [fin, k', stz, stk, stq, stG, stc, sta, stα, stβ]; done)
          | skip
    exact ((M4.append M5).append M6.1).append M7
  have act : ∀ (z : Qubits n) (k : Qubits h),
      circ.unitary *ᵥ Pi.single (start z k) 1 =
        ∑ u : Qubits n, U.unitary u (fun i => xor (z i) (f k i)) • Pi.single (fin k u) (1 : ℂ) := by
    intro z k
    have e4 : circ.unitary = post.unitary * (onWires U wz).unitary * pre.unitary := by
      simp only [circ, unitary_append, Matrix.mul_assoc]
    rw [e4, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, act1 z k, core_single,
      Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    have e5 : st (fun i => xor (z i) (f k i)) k q k c0 a0 (al k) y0 ∘ wz =
        fun i => xor (z i) (f k i) := funext fun i => stz _ _ _ _ _ _ _ _ i
    have e6 : Function.extend wz u (st (fun i => xor (z i) (f k i)) k q k c0 a0 (al k) y0) =
        st u k q k c0 a0 (al k) y0 := by
      funext b
      revert b
      refine wires _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro i
        rw [ext_emb, stz]
      all_goals
        intro i
        rw [ext_not wz]
        · simp only [stk, stq, stG, stc, sta, stα, stβ]
        · intro j hj
          exact absurd (sne _ _ hj) (by simp)
    rw [e5, e6, Matrix.mulVec_smul, act2 k u]
  -- the state
  let ψ : Qubits W → ℂ := ∑ p : Qubits n × Qubits h,
    Φ (Fin.append p.1 p.2) • Pi.single (start p.1 p.2) (1 : ℂ)
  have inBz : ∀ i : Fin n, inB (Fin.natAdd 0 (Fin.castAdd qlen (Fin.castAdd h i))) = wz i := by
    intro i
    refine Fin.ext ((?_ : _ = i.val).trans (vz i).symm)
    show (Fin.natAdd 0 (Fin.castAdd qlen (Fin.castAdd h i))).val = _
    simp
  have inBk : ∀ i : Fin h, inB (Fin.natAdd 0 (Fin.castAdd qlen (Fin.natAdd n i))) = wk i := by
    intro i
    refine Fin.ext ((?_ : _ = n + i.val).trans (vk i).symm)
    show (Fin.natAdd 0 (Fin.castAdd qlen (Fin.natAdd n i))).val = _
    simp
  have inBq : ∀ i : Fin qlen, inB (Fin.natAdd 0 (Fin.natAdd (n + h) i)) = wq i := by
    intro i
    refine Fin.ext ((?_ : _ = n + (h + i.val)).trans (vq i).symm)
    show (Fin.natAdd 0 (Fin.natAdd (n + h) i)).val = _
    simp [Nat.add_assoc]
  let rin : Fin (n + h + qlen) ↪ Fin W := ⟨fun i => inB (Fin.natAdd 0 i),
    fun x y hxy => Fin.natAdd_injective _ _ (inB.injective hxy)⟩
  have incases : ∀ b : Fin W, (∃ i, rin i = b) ∨ (∃ i, wG i = b) ∨ (∃ i, wc i = b) ∨
      (∃ i, wa i = b) ∨ (∃ i, wα i = b) ∨ (∃ i, wβ i = b) := by
    refine wires _ (fun i => Or.inl ⟨_, inBz i⟩) (fun i => Or.inl ⟨_, inBk i⟩)
      (fun i => Or.inl ⟨_, inBq i⟩) (fun i => Or.inr (Or.inl ⟨i, rfl⟩))
      (fun i => Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))
      (fun i => Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))))
      (fun i => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩)))))
      (fun i => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, rfl⟩)))))
  have start_rin : ∀ z k, start z k ∘ rin = Fin.append (Fin.append z k) q := by
    intro z k
    funext i
    show start z k (inB (Fin.natAdd 0 i)) = _
    induction i using Fin.addCases with
    | left i =>
      induction i using Fin.addCases with
      | left i => rw [inBz, Fin.append_left, Fin.append_left]; exact stz _ _ _ _ _ _ _ _ i
      | right i => rw [inBk, Fin.append_left, Fin.append_right]; exact stk _ _ _ _ _ _ _ _ i
    | right i => rw [inBq, Fin.append_right]; exact stq _ _ _ _ _ _ _ _ i
  have start_off : ∀ z k z' k' b, (∀ i, rin i ≠ b) → start z k b = start z' k' b := by
    intro z k z' k' b hb
    rcases incases b with ⟨i, hi⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact absurd hi (hb i)
    all_goals simp only [start, stG, stc, sta, stα, stβ]
  have hin : red rin ψ ψ = tm (vecMulVec Φ (star Φ)) (basisDensity q) := by
    simp only [ψ]
    rw [red_sum, vecMulVec_expand]
    simp only [tm_sum_left]
    rw [sum_append (a := n) (b := h)]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun k _ => ?_
    rw [sum_append (a := n) (b := h)]
    refine Finset.sum_congr rfl fun z' _ => Finset.sum_congr rfl fun k' _ => ?_
    have es : ∀ (c : ℂ) (X : Matrix (Qubits (n + h)) (Qubits (n + h)) ℂ),
        tm (c • X) (basisDensity q) = c • tm X (basisDensity q) := by
      intro c X
      ext u v
      simp [tm, mul_assoc]
    rw [es, tm_single_basis, red_single _ _ _ (start_off z k z' k'), start_rin, start_rin]
  have hrun := red_run B (fun i => i.elim0) (Function.Embedding.refl _) rin (fun i => rfl) outB
    (fun i => rfl) ψ ψ
  have pin : ∀ v, ψ v ≠ 0 → ∀ i : Fin W, (∀ t : Fin (n + h + qlen), B.inW (Fin.natAdd 0 t) ≠ i) →
      v ((Function.Embedding.refl _) i) = padV B (fun i => i.elim0) i := by
    intro v hv i hi
    have : ∃ p : Qubits n × Qubits h, v = start p.1 p.2 := by
      by_contra hc
      apply hv
      simp only [ψ, Finset.sum_apply, Pi.smul_apply]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [Pi.single_eq_of_ne (fun e => hc ⟨p, e⟩), smul_zero]
    obtain ⟨p, rfl⟩ := this
    have hp : padV B (fun i => i.elim0) i = false := by
      unfold padV
      rw [dif_neg]
      rintro ⟨t, _⟩
      exact t.elim0
    rw [hp, Function.Embedding.refl_apply]
    rcases incases i with ⟨j, hj⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact absurd hj (hi j)
    all_goals simp only [start, stG, stc, sta, stα, stβ, q0, c0, a0, x0, y0]
  have hrun' := hrun pin pin
  rw [hin] at hrun'
  show (B.channel _).apply _ = _
  rw [← hrun']
  have hid : onWires B.circ (Function.Embedding.refl _) = circ := by
    show List.map _ circ = circ
    refine (List.map_congr_left fun g _ => ?_).trans (List.map_id _)
    cases g
    rfl
  rw [hid]
  have hU : circ.unitary *ᵥ ψ = ∑ p : Qubits h × Qubits n,
      Am U wIn F1 p.1 q Φ p.2 • Pi.single (fin p.1 p.2) (1 : ℂ) := by
    simp only [ψ, Matrix.mulVec_sum, Matrix.mulVec_smul, act]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    unfold Am
    rw [Matrix.mulVec, dotProduct]
    let fl : Qubits n → Qubits n := fun z i => xor (z i) (f k i)
    have hfl : Function.Involutive fl := fun z => funext fun i => by simp [fl]
    refine Fintype.sum_equiv hfl.toPerm _ _ fun z => ?_
    show _ = U.unitary u (fl z) * (loadX wIn (Xm F1 k q) *ᵥ fun z => Φ (Fin.append z k)) (fl z)
    rw [loadX_mulVec]
    have : (fun i => xor (fl z i) (flipMask wIn (Xm F1 k q) i)) = z := funext fun i => by
      simp [fl, f]
    rw [this, mul_comm]
  rw [hU, red_sum]
  -- the partial trace of two final basis states
  have fin_out : ∀ k u, fin k u ∘ outB =
      jn (Fin.append u (updm sg k q (cc u))) (ansm F2 a k q (cc u)) := by
    intro k u
    funext x
    show fin k u (oB x) = _
    unfold jn
    induction x using out_cases with
    | p1 i => rw [oBz, Fin.append_left, Fin.append_left]; exact stz _ _ _ _ _ _ _ _ i
    | p2 i => rw [oBk, Fin.append_left, Fin.append_right]; exact stk _ _ _ _ _ _ _ _ i
    | p3 i => rw [oBa, Fin.append_right, Fin.append_left]; exact sta _ _ _ _ _ _ _ _ i
  have key : ∀ k u k' u', red outB (Pi.single (fin k u) 1) (Pi.single (fin k' u') 1) =
      if k = k' ∧ cc u = cc u' then
        Matrix.single (jn (Fin.append u (updm sg k q (cc u))) (ansm F2 a k q (cc u)))
          (jn (Fin.append u' (updm sg k' q (cc u'))) (ansm F2 a k' q (cc u'))) (1 : ℂ)
      else 0 := by
    intro k u k' u'
    have offG : ∀ (i : Fin h) x, outB x ≠ wG i := by
      intro i x
      induction x using out_cases with
      | p1 j => show oB _ ≠ _; rw [oBz]; exact fun h => absurd (sne _ _ h) (by simp)
      | p2 j => show oB _ ≠ _; rw [oBk]; exact fun h => absurd (sne _ _ h) (by simp)
      | p3 j => show oB _ ≠ _; rw [oBa]; exact fun h => absurd (sne _ _ h) (by simp)
    have offc : ∀ (i : Fin ocl) x, outB x ≠ wc i := by
      intro i x
      induction x using out_cases with
      | p1 j => show oB _ ≠ _; rw [oBz]; exact fun h => absurd (sne _ _ h) (by simp)
      | p2 j => show oB _ ≠ _; rw [oBk]; exact fun h => absurd (sne _ _ h) (by simp)
      | p3 j => show oB _ ≠ _; rw [oBa]; exact fun h => absurd (sne _ _ h) (by simp)
    split_ifs with hc
    · obtain ⟨rfl, hcc⟩ := hc
      rw [red_single, fin_out, fin_out]
      intro b hb
      revert hb
      refine wires (fun b => (∀ i, outB i ≠ b) → fin k u b = fin k u' b)
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ b <;> intro i hb
      · exact absurd (oBz i) (hb _)
      · exact absurd (oBk i) (hb _)
      · simp only [fin, stq]
      · simp only [fin, stG]
      · simp only [fin, stc, hcc]
      · exact absurd (oBa i) (hb _)
      · simp only [fin, stα]
      · simp only [fin, stβ, hcc]
    · apply red_single_ne
      by_cases hk : k = k'
      · have hcc : cc u ≠ cc u' := fun h => hc ⟨hk, h⟩
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hcc
        refine ⟨wc i, offc i, ?_⟩
        simp only [fin, stc]
        exact hi
      · obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
        refine ⟨wG i, offG i, ?_⟩
        simp only [fin, stG]
        exact hi
  simp only [key]
  have rhs : ∀ (k : Qubits h) (c : Qubits ocl),
      tm (vecMulVec (Psim U wIn ow sg F1 k q c Φ) (star (Psim U wIn ow sg F1 k q c Φ)))
          (tm (basisDensity (ansm F2 a k q c)) (1 : Matrix (Qubits 0) (Qubits 0) ℂ)) =
        ∑ u : Qubits n, ∑ u' : Qubits n,
          ((if cc u = c then Am U wIn F1 k q Φ u else 0) *
              star (if cc u' = c then Am U wIn F1 k q Φ u' else 0)) •
            Matrix.single (jn (Fin.append u (updm sg k q c)) (ansm F2 a k q c))
              (jn (Fin.append u' (updm sg k q c)) (ansm F2 a k q c)) (1 : ℂ) := by
    intro k c
    have eb : tm (basisDensity (ansm F2 a k q c)) (1 : Matrix (Qubits 0) (Qubits 0) ℂ) =
        basisDensity (Fin.append (ansm F2 a k q c) e0) := by
      rw [← basis_e0, tm_basis]
    rw [Psim_eq, vecMulVec_sum_single, eb, tm_sum_left]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [tm_sum_left]
    refine Finset.sum_congr rfl fun u' _ => ?_
    have es : ∀ (d : ℂ) (X : Matrix (Qubits (n + h)) (Qubits (n + h)) ℂ)
        (Y : Matrix (Qubits (a + 0)) (Qubits (a + 0)) ℂ), tm (d • X) Y = d • tm X Y := by
      intro d X Y
      ext x y
      simp [tm, mul_assoc]
    rw [es, tm_single_basis]
    rfl
  simp only [rhs]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Qubits ocl)))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Qubits ocl)))]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
  rotate_left
  · intro k' _ hk'
    refine Finset.sum_eq_zero fun u' _ => ?_
    rw [if_neg (fun h => hk' h.1.symm), smul_zero]
  · simp
  refine Finset.sum_congr rfl fun u' _ => ?_
  rw [Finset.sum_eq_single (cc u)]
  rotate_left
  · intro c _ hc
    rw [if_neg (Ne.symm hc), zero_mul, zero_smul]
  · simp
  rw [if_pos rfl]
  by_cases hc : cc u = cc u'
  · rw [if_pos ⟨rfl, hc⟩, if_pos hc.symm, ← hc]
  · rw [if_neg (fun h => hc h.2), smul_zero, if_neg (Ne.symm hc), star_zero, mul_zero, zero_smul]

end Step

end TightPQRepetition.Main.Dev.L35Q
end

section
set_option autoImplicit false

/-! Claim 5.4.1: the hybrid argument. -/

namespace TightPQRepetition.Main.Dev.C541

open QAlgorithms TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ
  TightPQRepetition.Main.Dev.Rev

/-! ## `unpack` -/

/-! ## Averages over coins -/

lemma toBits_length {n : ℕ} (x : Qubits n) : (toBits x).length = n := by simp [toBits]

lemma avgCoins_congr (c : ℕ) {g h : Bits → ℝ} (H : ∀ r : Bits, r.length = c → g r = h r) :
    avgCoins c g = avgCoins c h := by
  unfold avgCoins
  rw [Finset.sum_congr rfl fun r _ => H (toBits r) (toBits_length r)]

lemma avgCoins_const (c : ℕ) (a : ℝ) : avgCoins c (fun _ => a) = a := by
  unfold avgCoins
  rw [Finset.sum_const, Finset.card_univ]
  simp

lemma avgCoins_append (a b : ℕ) (f : Bits → ℝ) :
    avgCoins (a + b) f = avgCoins a (fun u => avgCoins b (fun v => f (u ++ v))) := by
  unfold avgCoins
  rw [← Finset.mul_sum, ← mul_assoc, ← mul_inv, ← pow_add, ← Fintype.sum_prod_type']
  congr 1
  refine (Fintype.sum_equiv (Fin.appendEquiv a b) _ _ (fun p => ?_)).symm
  simp [toBits, Fin.appendEquiv, List.ofFn_fin_append]

/-! ## Slices -/

/-! ## Blocks -/

section
variable (E : EncScheme) (V : Verifier) (lam : ℕ)

/-! ## The hybrids -/

end

/-! ## The reduction test -/

/-! ## Negligibility -/

lemma negligible_mul (δ f : ℕ → ℝ) (hδ : Negligible δ) (hf0 : ∀ n, 0 ≤ f n) (P : Polynomial ℕ)
    (g : ℕ → ℝ) (hg0 : ∀ n, 0 ≤ g n) (hg : ∀ n, g n ≤ f n * δ n)
    (hf : ∀ n, f n ≤ ((P.eval n : ℕ) : ℝ)) : Negligible g := by
  obtain ⟨k, K, hK⟩ : ∃ k K : ℕ, ∀ n : ℕ, P.eval n ≤ K * (n + 1) ^ k := by
    refine ⟨P.natDegree, ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i, fun n => ?_⟩
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
    have : i ≤ P.natDegree := by
      have := Finset.mem_range.1 hi; omega
    exact (Nat.pow_le_pow_left (Nat.le_succ n) i).trans (Nat.pow_le_pow_right (Nat.succ_pos n) this)
  refine ⟨hg0, fun c => ?_⟩
  obtain ⟨N, hN⟩ := hδ.2 (c + k + 1)
  refine ⟨max N (K + 1), fun n hn => ?_⟩
  have h1 := hN n (le_trans (le_max_left _ _) hn)
  have h2 : K + 1 ≤ n := le_trans (le_max_right _ _) hn
  have x0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hfK : f n ≤ (K : ℝ) * ((n : ℝ) + 1) ^ k := by
    refine (hf n).trans ?_
    exact_mod_cast hK n
  have hKx : (K : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : K < n + 1)
  calc g n ≤ f n * δ n := hg n
    _ ≤ ((K : ℝ) * ((n : ℝ) + 1) ^ k) * (1 / ((n : ℝ) + 1) ^ (c + k + 1)) :=
        mul_le_mul hfK h1.le (hδ.1 n) (by positivity)
    _ = (K : ℝ) / ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1) ^ c) := by
        rw [pow_succ, pow_add]
        field_simp
    _ < 1 * (1 / ((n : ℝ) + 1) ^ c) := by
        refine mul_lt_mul_of_pos_right ?_ (by positivity)
        rw [div_lt_one x0]; exact hKx
    _ = _ := one_mul _

/-! ## The claim -/

end TightPQRepetition.Main.Dev.C541

namespace TightPQRepetition.Main

end TightPQRepetition.Main
end

section
set_option autoImplicit false

/-! Lemma 3.5, quantum single copy: tree sums, averages, the ideal observables. -/

namespace TightPQRepetition.Main.Dev.L35Q

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Prob
  TightPQRepetition.Main.Dev.Rev TightPQRepetition.Main.Dev.Circ
open scoped Kronecker ComplexOrder MatrixOrder

/-! ## Runs as trees -/

noncomputable def tree (S : Strategy) (query : ℕ → List Bits → Bits) (u : Bits) :
    ℕ → RunState S.n → (RunState S.n → ℝ) → ℝ
  | 0, st, g => g st
  | k + 1, st, g => ∑ c : Qubits (S.outLen st.hist.length),
      tree S query u k (S.runStep query u st (toBits c)) g

lemma tree_snoc (S : Strategy) (query : ℕ → List Bits → Bits) (u : Bits) (k : ℕ)
    (st : RunState S.n) (g : RunState S.n → ℝ) :
    tree S query u (k + 1) st g = tree S query u k st (fun st' =>
      ∑ c : Qubits (S.outLen st'.hist.length), g (S.runStep query u st' (toBits c))) := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih =>
    conv_lhs => rw [tree]
    conv_rhs => rw [tree]
    exact Finset.sum_congr rfl fun c _ => ih _

lemma sum_eq_tree (S : Strategy) (query : ℕ → List Bits → Bits) (u : Bits) (m : ℕ)
    (g : RunState S.n → ℝ) :
    ∑ f : S.Outcomes m, g (S.run query u (S.outcomeList f)) =
      tree S query u m ⟨S.init, [], []⟩ g := by
  induction m generalizing g with
  | zero =>
    rw [Fintype.sum_unique]
    have h0 : ∀ f : S.Outcomes 0, S.outcomeList f = [] := fun f => by simp [Strategy.outcomeList]
    simp only [h0]
    rfl
  | succ m ih =>
    rw [tree_snoc, ← ih]
    let e := Fin.snocEquiv (fun j : Fin (m + 1) => Qubits (S.outLen j))
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    have hl : (S.run query u (S.outcomeList f)).hist.length = m := by
      rw [run_hist_length]; simp [Strategy.outcomeList]
    have key : ∀ j, j = m → ∑ c : Qubits (S.outLen m),
        g (S.runStep query u (S.run query u (S.outcomeList f)) (toBits c)) =
        ∑ c : Qubits (S.outLen j),
          g (S.runStep query u (S.run query u (S.outcomeList f)) (toBits c)) := by
      rintro j rfl; rfl
    rw [← key _ hl]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    have : S.outcomeList (e (c, f)) = S.outcomeList f ++ [toBits c] := by
      rw [outcomeList_snoc]
      have h1 : (fun j : Fin m => e (c, f) j.castSucc) = f := by
        funext j; simp [e, Fin.snocEquiv]
      have h2 : e (c, f) (Fin.last m) = c := by simp [e, Fin.snocEquiv]
      rw [h1, h2]
    rw [this, run_append]

/-! ## Averages of matrices -/

noncomputable def avgM {α β : Type} (c : ℕ) (f : Bits → Matrix α β ℂ) : Matrix α β ℂ :=
  ((2 : ℂ) ^ c)⁻¹ • ∑ r : Qubits c, f (toBits r)

lemma avgM_map {α β γ δ : Type} (c : ℕ) (f : Bits → Matrix α β ℂ)
    (L : Matrix α β ℂ →ₗ[ℂ] Matrix γ δ ℂ) : L (avgM c f) = avgM c fun r => L (f r) := by
  unfold avgM
  rw [map_smul, map_sum]

lemma avgCoins_re {α β : Type} (c : ℕ) (f : Bits → Matrix α β ℂ) (L : Matrix α β ℂ →ₗ[ℂ] ℂ) :
    avgCoins c (fun r => (L (f r)).re) = (L (avgM c f)).re := by
  unfold avgCoins avgM
  rw [map_smul, map_sum, smul_eq_mul]
  have : ((2 : ℂ) ^ c)⁻¹ = ((((2 : ℝ) ^ c)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.re_ofReal_mul, Complex.re_sum]

noncomputable def applyL {α β : Type} [Fintype α] [Fintype β] (K : Kraus α β) :
    Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ where
  toFun := K.apply
  map_add' X Y := by
    simp only [Kraus.apply, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c X := apply_smul K c X

def blkL {a b : ℕ} (c : Qubits b) :
    Matrix (Qubits (a + (b + 0))) (Qubits (a + (b + 0))) ℂ →ₗ[ℂ] Matrix (Qubits a) (Qubits a) ℂ where
  toFun X := blk X c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def tmRL {a b : ℕ} (A : Matrix (Qubits a) (Qubits a) ℂ) :
    Matrix (Qubits b) (Qubits b) ℂ →ₗ[ℂ] Matrix (Qubits (a + b)) (Qubits (a + b)) ℂ where
  toFun B := tm A B
  map_add' X Y := by ext u v; simp [tm, mul_add]
  map_smul' c X := tm_smul_right c A X

/-- `X ↦ tr(O X)`. -/
noncomputable def trL {α : Type} [Fintype α] [DecidableEq α] (O : Matrix α α ℂ) :
    Matrix α α ℂ →ₗ[ℂ] ℂ where
  toFun X := (O * X).trace
  map_add' X Y := by rw [Matrix.mul_add, Matrix.trace_add]
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.trace_smul]; rfl

noncomputable def ev {α : Type} [Fintype α] [DecidableEq α] (O X : Matrix α α ℂ) : ℝ :=
  (O * X).trace.re

/-! ## The ideal observables -/

def Rm {a b : ℕ} (c : Qubits b) : Matrix (Qubits a) (Qubits (a + (b + 0))) ℂ :=
  Matrix.of fun y z => if z = jn y c then 1 else 0

def Jm {a b : ℕ} (q : Qubits b) : Matrix (Qubits (a + b)) (Qubits a) ℂ :=
  Matrix.of fun z y => if z = Fin.append y q then 1 else 0

lemma Rm_mul {a b : ℕ} {β : Type} (c : Qubits b) (X : Matrix (Qubits (a + (b + 0))) β ℂ)
    (y : Qubits a) (w : β) : ((Rm (a := a) c : Matrix (Qubits a) _ ℂ) * X : Matrix (Qubits a) β ℂ) y w = X (jn y c) w := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (jn y c)]
  · simp [Rm]
  · intro z _ hz; simp [Rm, hz]
  · simp

lemma Rm_blk {a b : ℕ} (c : Qubits b)
    (X : Matrix (Qubits (a + (b + 0))) (Qubits (a + (b + 0))) ℂ) :
    (Rm (a := a) c) * X * (Rm (a := a) c)ᴴ = blk X c := by
  ext y y'
  rw [Matrix.mul_apply, Finset.sum_eq_single (jn y' c)]
  · rw [Rm_mul]
    simp [Rm, blk, Matrix.conjTranspose_apply]
  · intro z _ hz
    simp [Rm, Matrix.conjTranspose_apply, hz]
  · simp

lemma Jm_tm {a b : ℕ} (q : Qubits b) (σ : Matrix (Qubits a) (Qubits a) ℂ) :
    (Jm (a := a) q) * σ * (Jm (a := a) q)ᴴ = tm σ (basisDensity q) := by
  have h : ∀ (z : Qubits (a + b)) (w : Qubits a),
      ((Jm (a := a) q) * σ : Matrix (Qubits (a + b)) (Qubits a) ℂ) z w =
        if sndBits z = q then σ (fstBits z) w else 0 := by
    intro z w
    obtain ⟨z1, z2, rfl⟩ : ∃ u v, z = Fin.append u v := ⟨_, _, (append_fst_snd z).symm⟩
    rw [Matrix.mul_apply, fst_append, snd_append, Finset.sum_eq_single z1]
    · simp only [Jm, Matrix.of_apply, append_inj_iff, true_and]
      split_ifs <;> simp
    · intro y _ hy
      simp only [Jm, Matrix.of_apply, append_inj_iff]
      rw [if_neg (fun e => hy e.1.symm), zero_mul]
    · simp
  ext z z'
  obtain ⟨z1, z2, rfl⟩ : ∃ u v, z = Fin.append u v := ⟨_, _, (append_fst_snd z).symm⟩
  obtain ⟨w1, w2, rfl⟩ : ∃ u v, z' = Fin.append u v := ⟨_, _, (append_fst_snd z').symm⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single w1]
  · rw [h, tm_append, fst_append, snd_append, basis_apply]
    simp only [Matrix.conjTranspose_apply, Jm, Matrix.of_apply, append_inj_iff, true_and]
    by_cases h1 : z2 = q <;> by_cases h2 : w2 = q <;> simp [h1, h2, eq_comm] <;> simp_all [eq_comm]
  · intro y _ hy
    simp only [Matrix.conjTranspose_apply, Jm, Matrix.of_apply, append_inj_iff]
    rw [if_neg (fun e => hy e.1.symm), star_zero, mul_zero]
  · simp

lemma Jm_iso {a b : ℕ} (q : Qubits b) : (Jm (a := a) q)ᴴ * Jm (a := a) q = 1 := by
  ext y y'
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.append y q)]
  · simp only [Matrix.conjTranspose_apply, Jm, Matrix.of_apply, append_inj_iff, and_true,
      if_true, star_one, one_mul, Matrix.one_apply]
  · intro z _ hz
    simp [Jm, Matrix.conjTranspose_apply, hz]
  · simp

lemma Rm_complete {a b : ℕ} : ∑ c : Qubits b, (Rm (a := a) c)ᴴ * Rm (a := a) c = 1 := by
  ext z z'
  obtain ⟨y, c0, rfl⟩ : ∃ s c, z = jn (a := a) (b := b) s c := ⟨_, _, (jn_eta z).symm⟩
  rw [Matrix.sum_apply]
  have : ∀ c : Qubits b, ((Rm (a := a) c)ᴴ * Rm (a := a) c : Matrix (Qubits (a + (b + 0))) (Qubits (a + (b + 0))) ℂ) (jn y c0) z' =
      if c = c0 then (if z' = jn y c0 then 1 else 0) else 0 := by
    intro c
    rw [Matrix.mul_apply, Finset.sum_eq_single y]
    · simp only [Matrix.conjTranspose_apply, Rm, Matrix.of_apply]
      by_cases h : c = c0
      · subst h; simp
      · rw [if_neg h, if_neg, star_zero, zero_mul]
        intro e
        apply h
        have := congrArg mid e
        rwa [mid_jn, mid_jn, eq_comm] at this
    · intro w _ hw
      simp only [Matrix.conjTranspose_apply, Rm, Matrix.of_apply]
      rw [if_neg, star_zero, zero_mul]
      intro e
      apply hw
      have := congrArg fstBits e
      rwa [fst_jn, fst_jn, eq_comm] at this
    · simp
  simp only [this]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _), Matrix.one_apply]
  exact if_congr eq_comm rfl rfl

section Ideal

variable (M : ℕ) (qlen a : ℕ → ℕ)
  (B : (j : ℕ) → QAlg 0 (M + qlen j) (M + (a j + 0)))
  (qq : (j : ℕ) → List Bits → Qubits (qlen j)) (vd : List Bits → Bool)

noncomputable def Kop (j : ℕ) (h : List Bits) (c : Qubits (a j)) (e : Compl (B j).outW → Bool) :
    Matrix (Qubits M) (Qubits M) ℂ :=
  Rm (a := M) c * kop (B j) (fun i => i.elim0) e * Jm (a := M) (qq j h)

noncomputable def Wm : ℕ → List Bits → Matrix (Qubits M) (Qubits M) ℂ
  | 0, h => if vd h then 1 else 0
  | k + 1, h => ∑ c : Qubits (a h.length), ∑ e : Compl (B h.length).outW → Bool,
      (Kop M qlen a B qq h.length h c e)ᴴ * Wm k (h ++ [toBits c]) *
        Kop M qlen a B qq h.length h c e

lemma Kop_complete (j : ℕ) (h : List Bits) :
    ∑ c : Qubits (a j), ∑ e : Compl (B j).outW → Bool,
      (Kop M qlen a B qq j h c e)ᴴ * Kop M qlen a B qq j h c e = 1 := by
  rw [Finset.sum_comm]
  have : ∀ e : Compl (B j).outW → Bool, ∑ c : Qubits (a j),
      (Kop M qlen a B qq j h c e)ᴴ * Kop M qlen a B qq j h c e =
        (Jm (a := M) (qq j h))ᴴ * ((kop (B j) (fun i => i.elim0) e)ᴴ * kop (B j) (fun i => i.elim0) e) *
          Jm (a := M) (qq j h) := by
    intro e
    have : ∀ c : Qubits (a j), (Kop M qlen a B qq j h c e)ᴴ * Kop M qlen a B qq j h c e =
        (Jm (a := M) (qq j h))ᴴ * ((kop (B j) (fun i => i.elim0) e)ᴴ * (((Rm (a := M) c)ᴴ * Rm (a := M) c :
          Matrix (Qubits (M + (a j + 0))) (Qubits (M + (a j + 0))) ℂ)) *
          kop (B j) (fun i => i.elim0) e) * Jm (a := M) (qq j h) := by
      intro c
      simp only [Kop, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    simp only [this]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, Rm_complete,
      Matrix.mul_one]
  simp only [this]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, kop_complete, Matrix.mul_one, Jm_iso]

lemma Wm_obs (k : ℕ) : ∀ h, Obs (Wm M qlen a B qq vd k h) := by
  induction k with
  | zero =>
    intro h
    unfold Wm
    split_ifs
    · exact ⟨Matrix.PosSemidef.one, by rw [sub_self]; exact Matrix.PosSemidef.zero⟩
    · exact ⟨Matrix.PosSemidef.zero, by rw [sub_zero]; exact Matrix.PosSemidef.one⟩
  | succ k ih =>
    intro h
    rw [Wm]
    refine ⟨Matrix.posSemidef_sum _ fun c _ => Matrix.posSemidef_sum _ fun e _ =>
      (ih _).1.conjTranspose_mul_mul_same _, ?_⟩
    have : 1 - ∑ c : Qubits (a h.length), ∑ e : Compl (B h.length).outW → Bool,
        (Kop M qlen a B qq h.length h c e)ᴴ * Wm M qlen a B qq vd k (h ++ [toBits c]) *
          Kop M qlen a B qq h.length h c e =
        ∑ c : Qubits (a h.length), ∑ e : Compl (B h.length).outW → Bool,
          (Kop M qlen a B qq h.length h c e)ᴴ * (1 - Wm M qlen a B qq vd k (h ++ [toBits c])) *
            Kop M qlen a B qq h.length h c e := by
      conv_lhs => rw [← Kop_complete M qlen a B qq h.length h]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    rw [this]
    exact Matrix.posSemidef_sum _ fun c _ => Matrix.posSemidef_sum _ fun e _ =>
      (ih _).2.conjTranspose_mul_mul_same _

lemma Wm_step (k : ℕ) (h : List Bits) (σ : Matrix (Qubits M) (Qubits M) ℂ) :
    (Wm M qlen a B qq vd (k + 1) h * σ).trace =
      ∑ c : Qubits (a h.length), (Wm M qlen a B qq vd k (h ++ [toBits c]) *
        blk ((B h.length).plainChannel.apply (tm σ (basisDensity (qq h.length h)))) c).trace := by
  rw [Wm, Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have e1 : blk ((B h.length).plainChannel.apply (tm σ (basisDensity (qq h.length h)))) c =
      ∑ e : Compl (B h.length).outW → Bool,
        Kop M qlen a B qq h.length h c e * σ * (Kop M qlen a B qq h.length h c e)ᴴ := by
    rw [← Rm_blk, ← Jm_tm]
    unfold QAlg.plainChannel
    rw [channel_apply, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Kop, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [e1, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  set K := Kop M qlen a B qq h.length h c e
  set W := Wm M qlen a B qq vd k (h ++ [toBits c])
  calc (Kᴴ * W * K * σ).trace = (Kᴴ * (W * K * σ)).trace := by simp only [Matrix.mul_assoc]
    _ = (W * K * σ * Kᴴ).trace := Matrix.trace_mul_comm _ _
    _ = (W * (K * σ * Kᴴ)).trace := by simp only [Matrix.mul_assoc]

end Ideal

/-! ## Flip masks of appended strings -/

lemma flipMask_append {n : ℕ} (w1 w2 : List (Fin n)) (x1 x2 : Bits) (h : w1.length = x1.length)
    (a : Fin n) :
    flipMask (w1 ++ w2) (x1 ++ x2) a = (flipMask w1 x1 a || flipMask w2 x2 a) := by
  unfold flipMask
  rw [List.zip_append h, List.any_append]

lemma flipMask_getD {n : ℕ} (w : List (Fin n)) (x : Bits) (a : Fin n) :
    flipMask w ((List.range w.length).map fun i => x.getD i false) a = flipMask w x a := by
  rw [Bool.eq_iff_iff, flipMask_iff, flipMask_iff]
  refine exists_congr fun i => and_congr_right fun hi => ?_
  have hlt : i < w.length := by
    rw [List.getElem?_eq_some_iff] at hi
    exact hi.1
  rw [List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.some_inj,
    List.getD_eq_getElem?_getD]
  cases h : x[i]? with
  | none => simp
  | some v => simp

lemma loadX_getD {n : ℕ} (w : List (Fin n)) (x : Bits) :
    loadX w ((List.range w.length).map fun i => x.getD i false) = loadX w x := by
  have : flipMask w ((List.range w.length).map fun i => x.getD i false) = flipMask w x :=
    funext (flipMask_getD w x)
  unfold loadX
  rw [this]

lemma sum_toBits_congr {n n' : ℕ} (h : n = n') (F : Bits → ℝ) :
    ∑ c : Qubits n, F (toBits c) = ∑ c : Qubits n', F (toBits c) := by
  subst h
  rfl

end TightPQRepetition.Main.Dev.L35Q
end

section
set_option autoImplicit false

/-! The `k`-fold power of a prover against the threshold repetition: the copies are independent. -/

namespace TightPQRepetition.Main.Dev.L35

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Prob
  TightPQRepetition.Main.Dev.C541 TightPQRepetition.Main.Dev.Rev

/-! ## Tensor vectors over copies -/

section Tensor

variable {k n : ℕ}

end Tensor

/-! ## Loading and measuring -/

lemma length_padTo (n : ℕ) (x : Bits) : (padTo n x).length = n := by
  simp [padTo, zeros]

/-! ## The view of one copy -/

/-! ## The run of the power -/

section Run

variable (S : Strategy) (V : Verifier) (k t : ℕ → ℕ) (lam K : ℕ)

end Run

/-! ## Independence -/

/-! ## Averages of products -/

/-! ## The success probability of the power -/

section Accept

variable (S : Strategy) (V : Verifier) (k t : ℕ → ℕ) (lam : ℕ)

end Accept

end TightPQRepetition.Main.Dev.L35
end

section
set_option autoImplicit false

/-! A calculus of polynomial-size circuit families on bounded strings. -/

namespace TightPQRepetition.Main.Dev.L37

open TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ TightPQRepetition.Main.Dev.Rev
  MIPRE.SAT

/-- A set of input assignments reading only the first `n` input bits. -/
structure Dom where
  α : Type
  w : α → ℕ → Bool
  n : ℕ
  hw : ∀ a m, n ≤ m → w a m = false

/-- A Boolean function computed by a netlist of size `s`. -/
def Bl (D : Dom) (b : D.α → Bool) (s : ℕ) : Prop :=
  ∃ F : (ℕ → Bool) → List Bool, Net F s ∧ ∀ a, F (D.w a) = [b a]

lemma Bl.mono {D : Dom} {b : D.α → Bool} {s t : ℕ} (h : Bl D b s) (hst : s ≤ t) : Bl D b t := by
  obtain ⟨F, h1, h2⟩ := h
  exact ⟨F, h1.mono hst, h2⟩

lemma Bl.congr {D : Dom} {b c : D.α → Bool} {s : ℕ} (h : Bl D b s) (e : ∀ a, c a = b a) :
    Bl D c s := by
  have : c = b := funext e
  rw [this]; exact h

lemma Bl.const (D : Dom) (v : Bool) : Bl D (fun _ => v) 1 :=
  ⟨fun _ => [v], Net.const v, fun _ => rfl⟩

lemma Bl.input (D : Dom) (i : ℕ) : Bl D (fun a => D.w a i) 1 :=
  ⟨fun x => [x i], Net.input i, fun _ => rfl⟩

lemma Bl.not {D : Dom} {b : D.α → Bool} {s : ℕ} (h : Bl D b s) : Bl D (fun a => !(b a)) (s + 3) := by
  obtain ⟨F, h1, h2⟩ := h
  have h3 : Net (fun x => [(F x).getD 0 false]) (s + 1) := Net.get h1 0
  exact ⟨_, Net.not (a := fun x => (F x).getD 0 false) h3, fun a => by simp [h2 a]⟩

lemma Bl.and {D : Dom} {b c : D.α → Bool} {s t : ℕ} (h : Bl D b s) (k : Bl D c t) :
    Bl D (fun a => b a && c a) (s + t + 5) := by
  obtain ⟨F, h1, h2⟩ := h
  obtain ⟨G, k1, k2⟩ := k
  exact ⟨_, (Net.and (Net.get h1 0) (Net.get k1 0)).mono (by omega), fun a => by
    simp [h2 a, k2 a]⟩

lemma Bl.or {D : Dom} {b c : D.α → Bool} {s t : ℕ} (h : Bl D b s) (k : Bl D c t) :
    Bl D (fun a => b a || c a) (s + t + 5) := by
  obtain ⟨F, h1, h2⟩ := h
  obtain ⟨G, k1, k2⟩ := k
  exact ⟨_, (Net.or (Net.get h1 0) (Net.get k1 0)).mono (by omega), fun a => by
    simp [h2 a, k2 a]⟩

lemma Bl.any {D : Dom} {γ : Type} (l : List γ) (b : γ → D.α → Bool) (s : ℕ)
    (h : ∀ c ∈ l, Bl D (b c) s) : Bl D (fun a => l.any (fun c => b c a)) (l.length * (s + 6) + 1) := by
  induction l with
  | nil => exact Bl.mono (Bl.const D false) (by omega)
  | cons c l ih =>
    have := Bl.or (h c (by simp)) (ih fun d hd => h d (by simp [hd]))
    refine (this.congr fun a => by simp).mono ?_
    simp only [List.length_cons, Nat.add_mul]; omega

/-- The joint netlist of finitely many Boolean functions. -/
lemma net_joint {D : Dom} (M : ℕ) (b : ℕ → D.α → Bool) (s : ℕ) (h : ∀ p < M, Bl D (b p) s) :
    ∃ F : (ℕ → Bool) → List Bool, Net F (M * s) ∧
      ∀ a, F (D.w a) = List.ofFn (fun p : Fin M => b p a) := by
  choose F hF1 hF2 using fun p : Fin M => h p p.2
  have : ∀ p : Fin M, Net (fun x => [(F p x).getD 0 false]) (s + 1) := fun p => Net.get (hF1 p) 0
  have := Net.flatMap (List.finRange M) (fun p x => F p x) s (fun p _ => hF1 p)
  rw [List.length_finRange] at this
  refine ⟨_, this, fun a => ?_⟩
  simp [hF2, List.ofFn_eq_map, List.map_eq_flatMap]

/-! ## Polynomial bounds in a size parameter -/

def PB {I : Type} (z : I → ℕ) (g : I → ℕ) : Prop := ∃ c d : ℕ, ∀ i, g i ≤ c * (z i + 1) ^ d

lemma PB.le {I : Type} {z g h : I → ℕ} (hh : PB z h) (e : ∀ i, g i ≤ h i) : PB z g := by
  obtain ⟨c, d, k⟩ := hh
  exact ⟨c, d, fun i => (e i).trans (k i)⟩

lemma PB.const {I : Type} (z : I → ℕ) (n : ℕ) : PB z (fun _ => n) := ⟨n, 0, fun i => by simp⟩

lemma PB.self {I : Type} (z : I → ℕ) : PB z z := ⟨1, 1, fun i => by simp⟩

lemma PB.add {I : Type} {z g h : I → ℕ} (a : PB z g) (b : PB z h) : PB z (fun i => g i + h i) := by
  obtain ⟨c, d, k⟩ := a
  obtain ⟨c', d', k'⟩ := b
  refine ⟨c + c', d + d', fun i => ?_⟩
  have h1 : (z i + 1) ^ d ≤ (z i + 1) ^ (d + d') := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (z i + 1) ^ d' ≤ (z i + 1) ^ (d + d') := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.add_mul]
  exact add_le_add ((k i).trans (Nat.mul_le_mul_left _ h1)) ((k' i).trans (Nat.mul_le_mul_left _ h2))

lemma PB.mul {I : Type} {z g h : I → ℕ} (a : PB z g) (b : PB z h) : PB z (fun i => g i * h i) := by
  obtain ⟨c, d, k⟩ := a
  obtain ⟨c', d', k'⟩ := b
  refine ⟨c * c', d + d', fun i => ?_⟩
  calc g i * h i ≤ (c * (z i + 1) ^ d) * (c' * (z i + 1) ^ d') := Nat.mul_le_mul (k i) (k' i)
    _ = c * c' * (z i + 1) ^ (d + d') := by rw [pow_add]; ring

lemma PB.pow {I : Type} {z g : I → ℕ} (a : PB z g) (n : ℕ) : PB z (fun i => g i ^ n) := by
  induction n with
  | zero => simpa using PB.const z 1
  | succ n ih => simpa [pow_succ] using PB.mul ih a

lemma PB.comp {I J : Type} {z g : I → ℕ} (a : PB z g) (f : J → I) :
    PB (fun j => z (f j)) (fun j => g (f j)) := by
  obtain ⟨c, d, k⟩ := a
  exact ⟨c, d, fun j => k (f j)⟩

/-! ## Polynomial families of Boolean functions and strings -/

variable {I J : Type} {D : I → Dom} {z : I → ℕ}

def PBl (D : I → Dom) (z : I → ℕ) (b : ∀ i, (D i).α → Bool) : Prop :=
  ∃ s : I → ℕ, PB z s ∧ ∀ i, Bl (D i) (b i) (s i)

def PS (D : I → Dom) (z : I → ℕ) (f : ∀ i, (D i).α → Bits) : Prop :=
  ∃ M s : I → ℕ, PB z M ∧ PB z s ∧ ∀ i, (∀ a, (f i a).length ≤ M i) ∧
    ∀ p, Bl (D i) (fun a => decide (p < (f i a).length)) (s i) ∧
      Bl (D i) (fun a => (f i a).getD p false) (s i)

lemma PBl.congr {b c : ∀ i, (D i).α → Bool} (h : PBl D z b) (e : ∀ i a, c i a = b i a) :
    PBl D z c := by
  have : c = b := funext fun i => funext (e i)
  rw [this]; exact h

lemma PS.congr {f g : ∀ i, (D i).α → Bits} (h : PS D z f) (e : ∀ i a, g i a = f i a) :
    PS D z g := by
  have : g = f := funext fun i => funext (e i)
  rw [this]; exact h

lemma PS.reindex {f : ∀ i, (D i).α → Bits} (h : PS D z f) (g : J → I) :
    PS (fun j => D (g j)) (fun j => z (g j)) (fun j => f (g j)) := by
  obtain ⟨M, s, hM, hs, k⟩ := h
  exact ⟨fun j => M (g j), fun j => s (g j), PB.comp hM g, PB.comp hs g, fun j => k (g j)⟩

lemma PBl.const (v : I → Bool) : PBl D z (fun i _ => v i) :=
  ⟨fun _ => 1, PB.const z 1, fun i => Bl.const (D i) (v i)⟩

lemma PBl.not {b : ∀ i, (D i).α → Bool} (h : PBl D z b) : PBl D z (fun i a => !(b i a)) := by
  obtain ⟨s, hs, k⟩ := h
  exact ⟨_, PB.add hs (PB.const z 3), fun i => Bl.not (k i)⟩

lemma PBl.and {b c : ∀ i, (D i).α → Bool} (h : PBl D z b) (h' : PBl D z c) :
    PBl D z (fun i a => b i a && c i a) := by
  obtain ⟨s, hs, k⟩ := h
  obtain ⟨t, ht, l⟩ := h'
  exact ⟨_, PB.add (PB.add hs ht) (PB.const z 5), fun i => Bl.and (k i) (l i)⟩

lemma PBl.or {b c : ∀ i, (D i).α → Bool} (h : PBl D z b) (h' : PBl D z c) :
    PBl D z (fun i a => b i a || c i a) := by
  obtain ⟨s, hs, k⟩ := h
  obtain ⟨t, ht, l⟩ := h'
  exact ⟨_, PB.add (PB.add hs ht) (PB.const z 5), fun i => Bl.or (k i) (l i)⟩

lemma PBl.ite {b c d : ∀ i, (D i).α → Bool} (h : PBl D z b) (h1 : PBl D z c) (h2 : PBl D z d) :
    PBl D z (fun i a => if b i a then c i a else d i a) :=
  PBl.congr (PBl.or (PBl.and h h1) (PBl.and (PBl.not h) h2)) fun i a => by
    cases b i a <;> simp

lemma PBl.any {T : I → ℕ} (hT : PB z T) {b : ∀ i, ℕ → (D i).α → Bool}
    (h : PBl (fun j : Σ i, Fin (T i) => D j.1) (fun j => z j.1) (fun j a => b j.1 j.2.val a)) :
    PBl D z (fun i a => (List.range (T i)).any (fun l => b i l a)) := by
  obtain ⟨s, ⟨c, d, hs⟩, k⟩ := h
  have : PB z (fun i => c * (z i + 1) ^ d) :=
    PB.mul (PB.const z c) (PB.pow (PB.add (PB.self z) (PB.const z 1)) d)
  refine ⟨fun i => T i * (c * (z i + 1) ^ d + 6) + 1,
    PB.add (PB.mul hT (PB.add this (PB.const z 6))) (PB.const z 1), fun i => ?_⟩
  have := Bl.any (D := D i) (List.range (T i)) (b i) (c * (z i + 1) ^ d) (fun l hl => by
    have hl' := List.mem_range.1 hl
    exact (k ⟨i, ⟨l, hl'⟩⟩).mono (hs ⟨i, ⟨l, hl'⟩⟩))
  simpa using this

lemma PBl.all {T : I → ℕ} (hT : PB z T) {b : ∀ i, ℕ → (D i).α → Bool}
    (h : PBl (fun j : Σ i, Fin (T i) => D j.1) (fun j => z j.1) (fun j a => b j.1 j.2.val a)) :
    PBl D z (fun i a => (List.range (T i)).all (fun l => b i l a)) :=
  PBl.congr (PBl.not (PBl.any (b := fun i l a => !(b i l a)) hT (PBl.not h))) fun i a => by
    rw [List.any_eq_not_all_not]; simp

lemma PS.has {f : ∀ i, (D i).α → Bits} (h : PS D z f) (p : I → ℕ) :
    PBl D z (fun i a => decide (p i < (f i a).length)) := by
  obtain ⟨M, s, _, hs, k⟩ := h
  exact ⟨s, hs, fun i => ((k i).2 (p i)).1⟩

lemma PS.bit {f : ∀ i, (D i).α → Bits} (h : PS D z f) (p : I → ℕ) :
    PBl D z (fun i a => (f i a).getD (p i) false) := by
  obtain ⟨M, s, _, hs, k⟩ := h
  exact ⟨s, hs, fun i => ((k i).2 (p i)).2⟩

lemma PS.width {f : ∀ i, (D i).α → Bits} (h : PS D z f) :
    ∃ M : I → ℕ, PB z M ∧ ∀ i a, (f i a).length ≤ M i := by
  obtain ⟨M, _, hM, _, k⟩ := h
  exact ⟨M, hM, fun i => (k i).1⟩

/-- Build a string from its presence and data bits. -/
lemma PS.mk {f : ∀ i, (D i).α → Bits} {M : I → ℕ} (hM : PB z M) (hlen : ∀ i a, (f i a).length ≤ M i)
    (h1 : PBl (fun j : I × ℕ => D j.1) (fun j => z j.1 + j.2)
      (fun j a => decide (j.2 < (f j.1 a).length)))
    (h2 : PBl (fun j : I × ℕ => D j.1) (fun j => z j.1 + j.2)
      (fun j a => (f j.1 a).getD j.2 false)) : PS D z f := by
  obtain ⟨s, ⟨c, d, hs⟩, k⟩ := h1
  obtain ⟨t, ⟨c', d', ht⟩, l⟩ := h2
  have e : ∀ (c d : ℕ), PB z (fun i => c * (z i + M i + 1) ^ d) := fun c d =>
    PB.mul (PB.const z c) (PB.pow (PB.add (PB.add (PB.self z) hM) (PB.const z 1)) d)
  refine ⟨M, fun i => c * (z i + M i + 1) ^ d + c' * (z i + M i + 1) ^ d' + 1, hM,
    PB.add (PB.add (e c d) (e c' d')) (PB.const z 1), fun i => ⟨hlen i, fun p => ?_⟩⟩
  by_cases hp : p < M i
  · have a1 : s (i, p) ≤ c * (z i + p + 1) ^ d := hs (i, p)
    have a2 : t (i, p) ≤ c' * (z i + p + 1) ^ d' := ht (i, p)
    have b1 : c * (z i + p + 1) ^ d ≤ c * (z i + M i + 1) ^ d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    have b2 : c' * (z i + p + 1) ^ d' ≤ c' * (z i + M i + 1) ^ d' :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    constructor
    · exact (k (i, p)).mono (Nat.le_succ_of_le (le_add_right (a1.trans b1)))
    · exact (l (i, p)).mono (Nat.le_succ_of_le (le_add_left (a2.trans b2)))
  · have hl : ∀ a, (f i a).length ≤ p := fun a => (hlen i a).trans (by omega)
    constructor
    · refine ((Bl.const (D i) false).congr fun a => ?_).mono (Nat.le_add_left 1 _)
      have := hl a; simp; omega
    · refine ((Bl.const (D i) false).congr fun a => ?_).mono (Nat.le_add_left 1 _)
      rw [List.getD_eq_default _ _ (hl a)]

lemma getD_take (v : Bits) (c p : ℕ) :
    (v.take c).getD p false = (decide (p < c) && v.getD p false) := by
  by_cases h : p < c
  · simp [List.getD_eq_getElem?_getD, h]
  · simp only [h, decide_false, Bool.false_and]
    rw [List.getD_eq_default _ _ (by simp; omega)]

lemma pb_pos_fst {g : I → ℕ} (h : PB z g) : PB (fun j : I × ℕ => z j.1 + j.2) (fun j => g j.1) := by
  obtain ⟨c, d, k⟩ := h
  exact ⟨c, d, fun j => (k j.1).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.le_add_right _ _)) _))⟩

lemma PBl.pos {b : ∀ i, (D i).α → Bool} (h : PBl D z b) :
    PBl (fun j : I × ℕ => D j.1) (fun j => z j.1 + j.2) (fun j => b j.1) := by
  obtain ⟨s, ⟨c, d, hs⟩, k⟩ := h
  exact ⟨fun j => s j.1, ⟨c, d, fun j => (hs j.1).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.le_add_right _ _)) _))⟩,
    fun j => k j.1⟩

lemma PS.pos {f : ∀ i, (D i).α → Bits} (h : PS D z f) :
    PS (fun j : I × ℕ => D j.1) (fun j => z j.1 + j.2) (fun j => f j.1) := by
  obtain ⟨M, s, hM, hs, k⟩ := h
  exact ⟨fun j => M j.1, fun j => s j.1, pb_pos_fst hM, pb_pos_fst hs, fun j => k j.1⟩

lemma PS.const (v : I → Bits) {M : I → ℕ} (hM : PB z M) (h : ∀ i, (v i).length ≤ M i) :
    PS D z (fun i _ => v i) := by
  refine PS.mk hM (fun i _ => h i) ?_ ?_
  · exact PBl.const (D := fun j : I × ℕ => D j.1) (fun j => decide (j.2 < (v j.1).length))
  · exact PBl.const (D := fun j : I × ℕ => D j.1) (fun j => (v j.1).getD j.2 false)

lemma PS.nil : PS D z (fun _ _ => []) := PS.const (fun _ => []) (PB.const z 0) (fun _ => le_rfl)

lemma PS.ite {b : ∀ i, (D i).α → Bool} {f g : ∀ i, (D i).α → Bits} (h : PBl D z b)
    (hf : PS D z f) (hg : PS D z g) : PS D z (fun i a => if b i a then f i a else g i a) := by
  obtain ⟨M, hM, k⟩ := hf.width
  obtain ⟨M', hM', k'⟩ := hg.width
  refine PS.mk (PB.add hM hM') (fun i a => ?_) ?_ ?_
  · split
    · exact (k i a).trans (by omega)
    · exact (k' i a).trans (by omega)
  · refine PBl.congr (PBl.ite h.pos (hf.pos.has (fun j => j.2)) (hg.pos.has (fun j => j.2)))
      fun j a => ?_
    cases b j.1 a <;> simp
  · refine PBl.congr (PBl.ite h.pos (hf.pos.bit (fun j => j.2)) (hg.pos.bit (fun j => j.2)))
      fun j a => ?_
    cases b j.1 a <;> simp

lemma PS.take {f : ∀ i, (D i).α → Bits} (hf : PS D z f) (c : I → ℕ) :
    PS D z (fun i a => (f i a).take (c i)) := by
  obtain ⟨M, hM, k⟩ := hf.width
  refine PS.mk hM (fun i a => (List.length_take_le' _ _).trans (k i a)) ?_ ?_
  · refine PBl.congr (PBl.and (PBl.const (D := fun j : I × ℕ => D j.1)
      (fun j => decide (j.2 < c j.1))) (hf.pos.has (fun j => j.2))) fun j a => ?_
    simp
  · refine PBl.congr (PBl.and (PBl.const (D := fun j : I × ℕ => D j.1)
      (fun j => decide (j.2 < c j.1))) (hf.pos.bit (fun j => j.2))) fun j a => ?_
    exact getD_take _ _ _

lemma getD_append_split (u v : Bits) (p : ℕ) :
    (u ++ v).getD p false =
      if p < u.length then u.getD p false else v.getD (p - u.length) false := by
  split
  · rename_i h; rw [List.getD_append _ _ _ _ h]
  · rw [List.getD_append_right _ _ _ _ (by omega)]

/-- `|f a| = l`. -/
lemma PS.isLen {f : ∀ i, (D i).α → Bits} (hf : PS D z f) (l : I → ℕ) :
    PBl D z (fun i a => decide ((f i a).length = l i)) := by
  refine PBl.congr (PBl.and (PBl.or (PBl.const (D := D) (fun i => decide (l i = 0)))
    (hf.has (fun i => l i - 1))) (PBl.not (hf.has l))) fun i a => ?_
  rw [Bool.eq_iff_iff]; simp; omega

lemma any_eq_at {n m : ℕ} (hm : m < n) (g : ℕ → Bool) :
    (List.range n).any (fun l => decide (m = l) && g l) = g m := by
  rw [Bool.eq_iff_iff, List.any_eq_true]
  constructor
  · rintro ⟨l, _, h⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1]; exact h.2
  · intro h
    exact ⟨m, List.mem_range.2 hm, by simp [h]⟩

lemma PS.append {f g : ∀ i, (D i).α → Bits} (hf : PS D z f) (hg : PS D z g) :
    PS D z (fun i a => f i a ++ g i a) := by
  obtain ⟨M, hM, k⟩ := hf.width
  obtain ⟨M', hM', k'⟩ := hg.width
  have hT : PB (fun j : I × ℕ => z j.1 + j.2) (fun j => M j.1 + 1) :=
    PB.add (pb_pos_fst hM) (PB.const _ 1)
  -- index (position, split)
  let ix : (Σ j : I × ℕ, Fin (M j.1 + 1)) → I := fun x => x.1.1
  have split : ∀ (b : ∀ i, ℕ → ℕ → (D i).α → Bool),
      PBl (fun x : Σ j : I × ℕ, Fin (M j.1 + 1) => D x.1.1) (fun x => z x.1.1 + x.1.2)
        (fun x a => b x.1.1 x.1.2 x.2.val a) →
      PBl (fun j : I × ℕ => D j.1) (fun j => z j.1 + j.2)
        (fun j a => b j.1 j.2 (f j.1 a).length a) := by
    intro b hb
    have e : PBl (fun x : Σ j : I × ℕ, Fin (M j.1 + 1) => D x.1.1) (fun x => z x.1.1 + x.1.2)
        (fun x a => decide ((f x.1.1 a).length = x.2.val)) :=
      PS.isLen (D := fun x : Σ j : I × ℕ, Fin (M j.1 + 1) => D x.1.1)
        (z := fun x => z x.1.1 + x.1.2) (f := fun x => f x.1.1)
        (PS.reindex (PS.pos hf) (fun x : Σ j : I × ℕ, Fin (M j.1 + 1) => x.1)) (fun x => x.2.val)
    refine PBl.congr (PBl.any (D := fun j : I × ℕ => D j.1) (z := fun j => z j.1 + j.2)
      (b := fun j l a => decide ((f j.1 a).length = l) && b j.1 j.2 l a) hT
      (PBl.and e hb)) fun j a => ?_
    exact (any_eq_at (Nat.lt_succ_of_le (k j.1 a)) (fun l => b j.1 j.2 l a)).symm
  have pfst : ∀ x : Σ j : I × ℕ, Fin (M j.1 + 1), x.1.2 ≤ z x.1.1 + x.1.2 := fun x => by omega
  let E : (Σ j : I × ℕ, Fin (M j.1 + 1)) → I × ℕ := fun x => x.1
  refine PS.mk (PB.add hM hM') (fun i a => by
    rw [List.length_append]; exact add_le_add (k i a) (k' i a)) ?_ ?_
  · refine PBl.congr (split (fun i p l a => decide (p < l) || decide (p - l < (g i a).length)) ?_)
      fun j a => ?_
    · refine PBl.or (PBl.const (D := fun x : Σ j : I × ℕ, Fin (M j.1 + 1) => D x.1.1)
        (fun x => decide (x.1.2 < x.2.val))) ?_
      exact PS.has (D := fun x : Σ j : I × ℕ, Fin (M j.1 + 1) => D x.1.1)
        (z := fun x => z x.1.1 + x.1.2) (f := fun x => g x.1.1)
        (PS.reindex (PS.pos hg) E) (fun x => x.1.2 - x.2.val)
    · rw [Bool.eq_iff_iff]; simp; omega
  · refine PBl.congr (split (fun i p l a => if decide (p < l) then (f i a).getD p false
      else (g i a).getD (p - l) false) ?_) fun j a => ?_
    · refine PBl.ite (PBl.const (D := fun x : Σ j : I × ℕ, Fin (M j.1 + 1) => D x.1.1)
        (fun x => decide (x.1.2 < x.2.val))) ?_ ?_
      · exact PS.bit (D := fun x : Σ j : I × ℕ, Fin (M j.1 + 1) => D x.1.1)
          (z := fun x => z x.1.1 + x.1.2) (f := fun x => f x.1.1)
          (PS.reindex (PS.pos hf) E) (fun x => x.1.2)
      · exact PS.bit (D := fun x : Σ j : I × ℕ, Fin (M j.1 + 1) => D x.1.1)
          (z := fun x => z x.1.1 + x.1.2) (f := fun x => g x.1.1)
          (PS.reindex (PS.pos hg) E) (fun x => x.1.2 - x.2.val)
    · rw [getD_append_split]; simp

/-! ## The input string -/

def Dom.str (n : ℕ) : Dom :=
  ⟨{x : Bits // x.length = n}, fun a m => a.1.getD m false, n, fun a m h =>
    List.getD_eq_default _ _ (by rw [a.2]; exact h)⟩

lemma PS.input {n : I → ℕ} (hn : PB z n) :
    PS (fun i => Dom.str (n i)) z (fun _ a => a.1) := by
  refine PS.mk hn (fun i a => le_of_eq a.2) ?_ ?_
  · refine PBl.congr (PBl.const (D := fun j : I × ℕ => Dom.str (n j.1))
      (fun j => decide (j.2 < n j.1))) fun j a => ?_
    show decide (j.2 < a.1.length) = decide (j.2 < n j.1)
    rw [a.2]
  · exact ⟨fun _ => 1, PB.const _ 1, fun j => Bl.input (Dom.str (n j.1)) j.2⟩

/-! ## `packOne` and the parser -/

lemma getD_packOne' (w : Bits) (p : ℕ) :
    (packOne w).getD p false =
      if p % 2 = 0 then decide (p / 2 < w.length) else w.getD (p / 2) false := by
  rcases Nat.even_or_odd' p with ⟨k, rfl | rfl⟩
  · rw [getD_packOne_even]
    simp
  · rw [getD_packOne_odd]
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    simp [h1, h2]

lemma PS.packOne {f : ∀ i, (D i).α → Bits} (hf : PS D z f) :
    PS D z (fun i a => TightPQRepetition.Main.packOne (f i a)) := by
  obtain ⟨M, hM, k⟩ := hf.width
  refine PS.mk (PB.add (PB.add hM hM) (PB.const z 1)) (fun i a => ?_) ?_ ?_
  · rw [length_packOne]; have := k i a; omega
  · refine PBl.congr (PBl.or (PBl.const (D := fun j : I × ℕ => D j.1)
      (fun j => decide (j.2 = 0))) (hf.pos.has (fun j => (j.2 - 1) / 2))) fun j a => ?_
    rw [length_packOne, Bool.eq_iff_iff]; simp; omega
  · refine PBl.congr (PBl.ite (PBl.const (D := fun j : I × ℕ => D j.1)
      (fun j => decide (j.2 % 2 = 0))) (hf.pos.has (fun j => j.2 / 2))
      (hf.pos.bit (fun j => j.2 / 2))) fun j a => ?_
    rw [getD_packOne']; simp

/-- Is there a complete item? -/
def hasS : Bits → Bool
  | false :: _ => true
  | true :: _ :: r => hasS r
  | _ => false

def headS : Bits → Bits
  | true :: b :: r => if hasS r then b :: headS r else []
  | _ => []

def tailS : Bits → Bits
  | false :: r => r
  | true :: _ :: r => tailS r
  | _ => []

lemma unpackAux_eq : ∀ (x cur : Bits),
    unpackAux x cur = if hasS x then (cur.reverse ++ headS x) :: unpackAux (tailS x) [] else []
  | [], cur => by simp [unpackAux, hasS]
  | false :: r, cur => by simp [unpackAux, hasS, headS, tailS]
  | [true], cur => by simp [unpackAux, hasS]
  | true :: b :: r, cur => by
    rw [unpackAux, unpackAux_eq r (b :: cur)]
    simp only [hasS, headS, tailS]
    split
    · simp
    · rfl

lemma unpack_eq (x : Bits) : unpack x = if hasS x then headS x :: unpack (tailS x) else [] := by
  simpa [unpack] using unpackAux_eq x []

lemma headS_of_not : ∀ x : Bits, hasS x = false → headS x = [] ∧ tailS x = []
  | [], _ => by simp [headS, tailS]
  | false :: r, h => by simp [hasS] at h
  | [true], _ => by simp [headS, tailS]
  | true :: b :: r, h => by
    simp only [hasS] at h
    simp [headS, tailS, h, (headS_of_not r h).2]

lemma headD_unpack (x : Bits) : (unpack x).headD [] = headS x := by
  rw [unpack_eq]
  split
  · rfl
  · rename_i h; simp [(headS_of_not x (by simpa using h)).1]

lemma unpack_tailS (x : Bits) : unpack (tailS x) = (unpack x).tail := by
  conv_rhs => rw [unpack_eq]
  split
  · rfl
  · rename_i h; simp [(headS_of_not x (by simpa using h)).2, unpack, unpackAux]

lemma unpack_iterate (k : ℕ) (x : Bits) : unpack (tailS^[k] x) = (unpack x).drop k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, unpack_tailS, List.drop_tail]

lemma item_eq (k : ℕ) (x : Bits) : headS (tailS^[k] x) = (unpack x).getD k [] := by
  rw [← headD_unpack, unpack_iterate]
  simp [List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_drop]

/-- The first marker that is `false` is at position `2 i`. -/
def foundAt (x : Bits) (i : ℕ) : Bool :=
  decide (2 * i < x.length) && !(x.getD (2 * i) false) &&
    (List.range i).all (fun l => x.getD (2 * l) false)

lemma foundAt_zero (x : Bits) : foundAt (false :: x) 0 = true := by simp [foundAt]

lemma foundAt_cons (b : Bool) (r : Bits) (i : ℕ) :
    foundAt (true :: b :: r) (i + 1) = foundAt r i := by
  have e : ∀ l, (true :: b :: r).getD (2 * (l + 1)) false = r.getD (2 * l) false := by
    intro l
    have : 2 * (l + 1) = 2 * l + 1 + 1 := by omega
    rw [this]; simp
  unfold foundAt
  rw [e, List.range_succ_eq_map, List.all_cons, List.all_map]
  have h1 : decide (2 * (i + 1) < (true :: b :: r).length) = decide (2 * i < r.length) := by
    rw [decide_eq_decide]; simp; omega
  have h2 : ((fun l => (true :: b :: r).getD (2 * l) false) ∘ Nat.succ) =
      fun l => r.getD (2 * l) false := by
    funext l; exact e l
  rw [h1, h2]; simp

lemma foundAt_iff : ∀ (x : Bits) (i : ℕ),
    foundAt x i = true ↔ hasS x = true ∧ i = (headS x).length
  | [], i => by simp [foundAt, hasS]
  | false :: r, i => by
    cases i with
    | zero => simp [foundAt_zero, hasS, headS]
    | succ i =>
      have : foundAt (false :: r) (i + 1) = false := by
        unfold foundAt
        have : (List.range (i + 1)).all (fun l => (false :: r).getD (2 * l) false) = false := by
          rw [List.all_eq_false]
          exact ⟨0, by simp, by simp⟩
        rw [this, Bool.and_false]
      simp [this, headS]
  | [true], i => by
    cases i with
    | zero => simp [foundAt, hasS]
    | succ i => simp [foundAt, hasS]
  | true :: b :: r, i => by
    cases i with
    | zero =>
      have : foundAt (true :: b :: r) 0 = false := by simp [foundAt]
      simp only [this, hasS, headS, Bool.false_eq_true, false_iff, not_and]
      intro h
      simp [h]
    | succ i =>
      rw [foundAt_cons, foundAt_iff r i]
      simp only [hasS, headS]
      constructor
      · rintro ⟨h1, h2⟩; simp [h1, h2]
      · rintro ⟨h1, h2⟩; simp [h1] at h2; exact ⟨h1, h2⟩

lemma headS_tailS_spec : ∀ x : Bits, hasS x = true →
    x = TightPQRepetition.Main.packOne (headS x) ++ tailS x
  | [], h => by simp [hasS] at h
  | false :: r, _ => by simp [headS, tailS, TightPQRepetition.Main.packOne]
  | [true], h => by simp [hasS] at h
  | true :: b :: r, h => by
    simp only [hasS] at h
    simp only [headS, tailS, h, if_true]
    conv_lhs => rw [headS_tailS_spec r h]
    simp [TightPQRepetition.Main.packOne]

lemma headS_length_lt (x : Bits) (h : hasS x = true) : 2 * (headS x).length < x.length := by
  have := congrArg List.length (headS_tailS_spec x h)
  rw [List.length_append, length_packOne] at this
  omega

lemma length_headS_le (x : Bits) : (headS x).length ≤ x.length := by
  cases h : hasS x
  · simp [(headS_of_not x h).1]
  · have := headS_length_lt x h; omega

lemma length_tailS_le (x : Bits) : (tailS x).length ≤ x.length := by
  cases h : hasS x
  · simp [(headS_of_not x h).2]
  · have := congrArg List.length (headS_tailS_spec x h)
    rw [List.length_append] at this
    omega

lemma any_found (x : Bits) {M : ℕ} (hM : x.length ≤ M) (g : ℕ → Bool) :
    (List.range M).any (fun i => foundAt x i && g i) = (hasS x && g (headS x).length) := by
  rw [Bool.eq_iff_iff, List.any_eq_true]
  simp only [Bool.and_eq_true, foundAt_iff, List.mem_range]
  constructor
  · rintro ⟨i, _, ⟨h1, rfl⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h2⟩
    have := headS_length_lt x h1
    exact ⟨_, by omega, ⟨h1, rfl⟩, h2⟩

lemma PBl.foundAt {f : ∀ i, (D i).α → Bits} (hf : PS D z f) (c : I → ℕ) (hc : PB z c) :
    PBl D z (fun i a => foundAt (f i a) (c i)) := by
  refine PBl.and (PBl.and (hf.has (fun i => 2 * c i)) (PBl.not (hf.bit (fun i => 2 * c i)))) ?_
  refine PBl.all (b := fun i l a => (f i a).getD (2 * l) false) hc ?_
  exact PS.bit (PS.reindex hf (fun x : Σ i, Fin (c i) => x.1)) (fun x => 2 * x.2.val)

/-- A search over the possible positions of the first terminator. -/
lemma PBl.anyFound {f : ∀ i, (D i).α → Bits} (hf : PS D z f)
    (g : ∀ i, ℕ → (D i).α → Bool)
    (hg : ∀ M : I → ℕ, PB z M →
      PBl (fun x : Σ i, Fin (M i) => D x.1) (fun x => z x.1) (fun x a => g x.1 x.2.val a)) :
    PBl D z (fun i a => hasS (f i a) && g i (headS (f i a)).length a) := by
  obtain ⟨M, hM, k⟩ := hf.width
  have hfound : PBl (fun x : Σ i, Fin (M i) => D x.1) (fun x => z x.1)
      (fun x a => Dev.L37.foundAt (f x.1 a) x.2.val) := by
    obtain ⟨c, d, hb⟩ := hM
    have hf' : PS (fun x : Σ i, Fin (M i) => D x.1) (fun x => z x.1) (fun x => f x.1) :=
      PS.reindex hf (fun x : Σ i, Fin (M i) => x.1)
    refine PBl.foundAt (f := fun x : Σ i, Fin (M i) => f x.1) hf' (fun x => x.2.val)
      ⟨c, d, fun x => ?_⟩
    exact le_trans (le_of_lt x.2.2) (hb x.1)
  refine PBl.congr (PBl.any (b := fun i l a => Dev.L37.foundAt (f i a) l && g i l a) hM
    (PBl.and hfound (hg M hM))) fun i a => ?_
  exact (any_found (f i a) (k i a) (fun l => g i l a)).symm

lemma PS.headS {f : ∀ i, (D i).α → Bits} (hf : PS D z f) :
    PS D z (fun i a => Dev.L37.headS (f i a)) := by
  obtain ⟨M, hM, k⟩ := hf.width
  have hpres : PBl (fun j : I × ℕ => D j.1) (fun j => z j.1 + j.2)
      (fun j a => decide (j.2 < (Dev.L37.headS (f j.1 a)).length)) := by
    refine PBl.congr (PBl.anyFound (f := fun j : I × ℕ => f j.1) hf.pos
      (fun j l _ => decide (j.2 < l)) fun M _ => ?_) fun j a => ?_
    · exact PBl.const (D := fun x : Σ j : I × ℕ, Fin (M j) => D x.1.1)
        (fun x => decide (x.1.2 < x.2.val))
    · cases h : Dev.L37.hasS (f j.1 a)
      · simp [(headS_of_not _ h).1]
      · simp
  refine PS.mk hM (fun i a => (length_headS_le _).trans (k i a)) hpres ?_
  refine PBl.congr (PBl.and hpres (hf.pos.bit (fun j => 2 * j.2 + 1))) fun j a => ?_
  have key : ∀ (x : Bits) (p : ℕ), (Dev.L37.headS x).getD p false =
      (decide (p < (Dev.L37.headS x).length) && x.getD (2 * p + 1) false) := by
    intro x p
    by_cases hp : p < (Dev.L37.headS x).length
    · have hh : Dev.L37.hasS x = true := by
        cases h : Dev.L37.hasS x
        · simp [(headS_of_not _ h).1] at hp
        · rfl
      simp only [hp, decide_true, Bool.true_and]
      conv_rhs => rw [headS_tailS_spec x hh]
      rw [List.getD_append _ _ _ _ (by rw [length_packOne]; omega), getD_packOne_odd]
    · simp only [hp, decide_false, Bool.false_and]
      rw [List.getD_eq_default _ _ (by omega)]
  exact key _ _

lemma PS.tailS {f : ∀ i, (D i).α → Bits} (hf : PS D z f) :
    PS D z (fun i a => Dev.L37.tailS (f i a)) := by
  obtain ⟨M, hM, k⟩ := hf.width
  have len : ∀ (x : Bits) (p : ℕ), decide (p < (Dev.L37.tailS x).length) =
      (Dev.L37.hasS x && decide (p + (2 * (Dev.L37.headS x).length + 1) < x.length)) := by
    intro x p
    cases h : Dev.L37.hasS x
    · simp [(headS_of_not _ h).2]
    · have := congrArg List.length (headS_tailS_spec x h)
      rw [List.length_append, length_packOne] at this
      rw [Bool.true_and, decide_eq_decide]; omega
  have bit : ∀ (x : Bits) (p : ℕ), (Dev.L37.tailS x).getD p false =
      (Dev.L37.hasS x && x.getD (p + (2 * (Dev.L37.headS x).length + 1)) false) := by
    intro x p
    cases h : Dev.L37.hasS x
    · simp [(headS_of_not _ h).2]
    · rw [Bool.true_and]
      conv_rhs => arg 1; rw [headS_tailS_spec x h]
      rw [List.getD_append_right _ _ _ _ (by rw [length_packOne]; omega), length_packOne]
      congr 1
      omega
  refine PS.mk hM (fun i a => (length_tailS_le _).trans (k i a)) ?_ ?_
  · refine PBl.congr (PBl.anyFound (f := fun j : I × ℕ => f j.1) hf.pos
      (fun j l a => decide (j.2 + (2 * l + 1) < (f j.1 a).length)) fun M _ => ?_)
      fun j a => len _ _
    exact PS.has (PS.reindex (PS.pos hf) (fun x : Σ j : I × ℕ, Fin (M j) => x.1))
      (fun x => x.1.2 + (2 * x.2.val + 1))
  · refine PBl.congr (PBl.anyFound (f := fun j : I × ℕ => f j.1) hf.pos
      (fun j l a => (f j.1 a).getD (j.2 + (2 * l + 1)) false) fun M _ => ?_)
      fun j a => bit _ _
    exact PS.bit (PS.reindex (PS.pos hf) (fun x : Σ j : I × ℕ, Fin (M j) => x.1))
      (fun x => x.1.2 + (2 * x.2.val + 1))

/-! ## Calling a given circuit family -/

/-! ## Iteration -/

def code (W : ℕ) (v : Bits) : List Bool :=
  List.ofFn (fun p : Fin W => decide (p.val < v.length)) ++
    List.ofFn (fun p : Fin W => v.getD p.val false)

lemma length_code (W : ℕ) (v : Bits) : (code W v).length = 2 * W := by
  simp [code, two_mul]

lemma code_getD_pres (W : ℕ) (v : Bits) (p : ℕ) (h : p < W) :
    (code W v).getD p false = decide (p < v.length) := by
  unfold code
  rw [List.getD_append _ _ _ _ (by simpa using h), List.getD_eq_getElem _ _ (by simpa using h),
    List.getElem_ofFn]

lemma code_getD_data (W : ℕ) (v : Bits) (p : ℕ) (h : p < W) :
    (code W v).getD (W + p) false = v.getD p false := by
  unfold code
  rw [List.getD_append_right _ _ _ _ (by simp),
    List.getD_eq_getElem _ _ (by simpa using h), List.getElem_ofFn]
  simp

def Dom.ext (D : Dom) (W : ℕ) : Dom :=
  ⟨D.α × {v : Bits // v.length ≤ W},
    fun p m => if m < D.n then D.w p.1 m else (code W p.2.val).getD (m - D.n) false,
    D.n + 2 * W, fun p m h => by
      show (if m < D.n then D.w p.1 m else (code W p.2.val).getD (m - D.n) false) = false
      rw [if_neg (by omega), List.getD_eq_default _ _ (by rw [length_code]; omega)]⟩

lemma PS.state (W : J → ℕ) {z' : J → ℕ} (hW : PB z' W) (D' : J → Dom) :
    PS (fun j => (D' j).ext (W j)) z' (fun _ p => p.2.val) := by
  refine PS.mk hW (fun j p => p.2.2) ?_ ?_
  · refine ⟨fun _ => 1, PB.const _ 1, fun x => ?_⟩
    by_cases h : x.2 < W x.1
    · refine (Bl.input ((D' x.1).ext (W x.1)) ((D' x.1).n + x.2)).congr fun p => ?_
      show _ = (if _ < (D' x.1).n then _ else (code (W x.1) p.2.val).getD _ false)
      rw [if_neg (by omega), Nat.add_sub_cancel_left, code_getD_pres _ _ _ h]
    · refine (Bl.const _ false).congr fun p => ?_
      have : p.2.val.length ≤ W x.1 := p.2.2
      simp; omega
  · refine ⟨fun _ => 1, PB.const _ 1, fun x => ?_⟩
    by_cases h : x.2 < W x.1
    · refine (Bl.input ((D' x.1).ext (W x.1)) ((D' x.1).n + (W x.1 + x.2))).congr fun p => ?_
      show _ = (if _ < (D' x.1).n then _ else (code (W x.1) p.2.val).getD _ false)
      rw [if_neg (by omega), Nat.add_sub_cancel_left, code_getD_data _ _ _ h]
    · refine (Bl.const _ false).congr fun p => ?_
      have : p.2.val.length ≤ W x.1 := p.2.2
      show p.2.val.getD x.2 false = false
      rw [List.getD_eq_default _ _ (by omega)]

lemma net_code {D : Dom} (W : ℕ) (f : D.α → Bits) (s : ℕ)
    (h : ∀ p, Bl D (fun a => decide (p < (f a).length)) s ∧
      Bl D (fun a => (f a).getD p false) s) :
    ∃ F : (ℕ → Bool) → List Bool, Net F (2 * W * s) ∧ ∀ a, F (D.w a) = code W (f a) := by
  obtain ⟨F, hF, hFv⟩ := net_joint (D := D) W (fun p a => decide (p < (f a).length)) s
    (fun p _ => (h p).1)
  obtain ⟨G, hG, hGv⟩ := net_joint (D := D) W (fun p a => (f a).getD p false) s
    (fun p _ => (h p).2)
  refine ⟨_, (Net.append hF hG).mono (le_of_eq (by ring)), fun a => ?_⟩
  simp [code, hFv, hGv]

lemma PS.iterate (hn : PB z (fun i => (D i).n)) {T W : I → ℕ} (hT : PB z T) (hW : PB z W)
    (st : ∀ i, ℕ → (D i).α → Bits) (stp : ∀ i, ℕ → (D i).α → Bits → Bits)
    (hinit : PS D z (fun i a => st i 0 a))
    (hbound : ∀ i l a, l ≤ T i → (st i l a).length ≤ W i)
    (hstep : PS (fun j : Σ i, Fin (T i) => (D j.1).ext (W j.1)) (fun j => z j.1)
      (fun j p => stp j.1 j.2.val p.1 p.2.val))
    (heq : ∀ i l a, l < T i → st i (l + 1) a = stp i l a (st i l a)) :
    PS D z (fun i a => st i (T i) a) := by
  obtain ⟨M0, s0, hM0, hs0, k0⟩ := hinit
  obtain ⟨M1, s1, _, ⟨c, d, hs1⟩, k1⟩ := hstep
  set u : I → ℕ := fun i => c * (z i + 1) ^ d with hu
  have hub : PB z u := PB.mul (PB.const z c) (PB.pow (PB.add (PB.self z) (PB.const z 1)) d)
  have main : ∀ i l, l ≤ T i → ∃ F : (ℕ → Bool) → List Bool,
      Net F ((D i).n + 2 * W i * s0 i + l * ((D i).n + 2 * W i * u i)) ∧
      ∀ a, F ((D i).w a) =
        List.ofFn (fun m : Fin (D i).n => (D i).w a m) ++ code (W i) (st i l a) := by
    intro i l
    induction l with
    | zero =>
      intro _
      obtain ⟨F, hF, hFv⟩ := net_code (D := D i) (W i) (fun a => st i 0 a) (s0 i) (k0 i).2
      refine ⟨_, (Net.append (net_inputs (D i).n) hF).mono (by omega), fun a => ?_⟩
      rw [hFv]
    | succ l ih =>
      intro hl
      obtain ⟨F, hF, hFv⟩ := ih (by omega)
      let j : Σ i, Fin (T i) := ⟨i, ⟨l, by omega⟩⟩
      obtain ⟨G, hG, hGv⟩ := net_code (D := (D i).ext (W i)) (W i)
        (fun p => stp i l p.1 p.2.val) (u i) (fun q =>
          ⟨(((k1 j).2 q).1).mono (hs1 j), (((k1 j).2 q).2).mono (hs1 j)⟩)
      have hG' := Net.append (net_inputs (D i).n) hG
      refine ⟨_, (Net.comp hF hG').mono (by rw [Nat.add_mul, one_mul]; omega), fun a => ?_⟩
      let v : {v : Bits // v.length ≤ W i} := ⟨st i l a, hbound i l a (by omega)⟩
      have hw : (fun m => (F ((D i).w a)).getD m false) = ((D i).ext (W i)).w (a, v) := by
        funext m
        show _ = (if m < (D i).n then (D i).w a m else (code (W i) (st i l a)).getD _ false)
        rw [hFv]
        by_cases hm : m < (D i).n
        · rw [if_pos hm, List.getD_append _ _ _ _ (by simpa using hm),
            List.getD_eq_getElem _ _ (by simpa using hm), List.getElem_ofFn]
        · rw [if_neg hm, List.getD_append_right _ _ _ _ (by simpa using hm), List.length_ofFn]
      rw [hw, heq i l a (by omega)]
      have h2 := hGv (a, v)
      show List.ofFn (fun m : Fin (D i).n => ((D i).ext (W i)).w (a, v) m) ++ _ = _
      rw [h2]
      congr 1
      congr 1
      funext m
      show (if m.val < (D i).n then (D i).w a m else _) = _
      rw [if_pos m.2]
  choose F hF hFv using fun i => main i (T i) le_rfl
  have hsize : PB z (fun i => (D i).n + 2 * W i * s0 i + T i * ((D i).n + 2 * W i * u i) + 1) :=
    PB.add (PB.add (PB.add hn (PB.mul (PB.mul (PB.const z 2) hW) hs0))
      (PB.mul hT (PB.add hn (PB.mul (PB.mul (PB.const z 2) hW) hub)))) (PB.const z 1)
  have hlen : ∀ i a, (st i (T i) a).length ≤ W i := fun i a => hbound i _ a le_rfl
  refine ⟨W, _, hW, hsize, fun i => ⟨hlen i, fun p => ?_⟩⟩
  by_cases hp : p < W i
  · constructor
    · refine ⟨_, Net.get (hF i) ((D i).n + p), fun a => ?_⟩
      rw [hFv, List.getD_append_right _ _ _ _ (by simp), List.length_ofFn,
        Nat.add_sub_cancel_left, code_getD_pres _ _ _ hp]
    · refine ⟨_, Net.get (hF i) ((D i).n + (W i + p)), fun a => ?_⟩
      rw [hFv, List.getD_append_right _ _ _ _ (by simp), List.length_ofFn,
        Nat.add_sub_cancel_left, code_getD_data _ _ _ hp]
  · have hl : ∀ a, (st i (T i) a).length ≤ p := fun a => (hlen i a).trans (by omega)
    constructor
    · refine ((Bl.const (D i) false).congr fun a => ?_).mono (Nat.le_add_left 1 _)
      have := hl a; simp; omega
    · refine ((Bl.const (D i) false).congr fun a => ?_).mono (Nat.le_add_left 1 _)
      rw [List.getD_eq_default _ _ (hl a)]

/-! ## Derived operations -/

lemma PS.tails (hn : PB z (fun i => (D i).n)) {f : ∀ i, (D i).α → Bits} (hf : PS D z f)
    {k : I → ℕ} (hk : PB z k) : PS D z (fun i a => Dev.L37.tailS^[k i] (f i a)) := by
  obtain ⟨M, hM, hlen⟩ := hf.width
  have hb : ∀ i l a, (Dev.L37.tailS^[l] (f i a)).length ≤ M i := by
    intro i l a
    induction l with
    | zero => exact hlen i a
    | succ l ih =>
      rw [Function.iterate_succ_apply']
      exact (length_tailS_le _).trans ih
  refine PS.iterate hn (T := k) (W := M) hk hM (fun i l a => Dev.L37.tailS^[l] (f i a))
    (fun _ _ _ v => Dev.L37.tailS v) hf (fun i l a _ => hb i l a) ?_
    (fun i l a _ => Function.iterate_succ_apply' _ _ _)
  exact PS.tailS (PS.state (fun j : Σ i, Fin (k i) => M j.1)
    (PB.comp hM (fun j : Σ i, Fin (k i) => j.1)) (fun j => D j.1))

lemma PS.item (hn : PB z (fun i => (D i).n)) {f : ∀ i, (D i).α → Bits} (hf : PS D z f)
    {k : I → ℕ} (hk : PB z k) : PS D z (fun i a => (unpack (f i a)).getD (k i) []) :=
  (PS.headS (PS.tails hn hf hk)).congr fun _ _ => (item_eq _ _).symm

end TightPQRepetition.Main.Dev.L37
end

section
set_option autoImplicit false

/-! Circuits for the encrypted verifier `V̂`. -/

namespace TightPQRepetition.Main.Dev.L37

open TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ MIPRE.SAT

/-! ## `pack` and `unpack` -/

lemma pack_nil : pack [] = [] := rfl

lemma pack_cons (a : Bits) (l : List Bits) :
    pack (a :: l) = TightPQRepetition.Main.packOne a ++ pack l := by
  simp [pack]

lemma hasS_packOne (a r : Bits) :
    hasS (TightPQRepetition.Main.packOne a ++ r) = true ∧
      headS (TightPQRepetition.Main.packOne a ++ r) = a ∧
      tailS (TightPQRepetition.Main.packOne a ++ r) = r := by
  induction a with
  | nil => simp [TightPQRepetition.Main.packOne, hasS, headS, tailS]
  | cons b a ih =>
    have e : TightPQRepetition.Main.packOne (b :: a) ++ r =
        true :: b :: (TightPQRepetition.Main.packOne a ++ r) := by
      simp [TightPQRepetition.Main.packOne]
    rw [e]
    simp only [hasS, headS, tailS, ih.1, if_true, ih.2.1, ih.2.2, and_self]

lemma unpack_nil : unpack [] = [] := rfl

lemma unpack_packOne_append (a r : Bits) :
    unpack (TightPQRepetition.Main.packOne a ++ r) = a :: unpack r := by
  obtain ⟨h1, h2, h3⟩ := hasS_packOne a r
  rw [unpack_eq, h1, h2, h3, if_pos rfl]

lemma unpack_pack_append (l : List Bits) (r : Bits) : unpack (pack l ++ r) = l ++ unpack r := by
  induction l with
  | nil => simp [pack_nil]
  | cons a l ih => rw [pack_cons, List.append_assoc, unpack_packOne_append, ih]; rfl

lemma unpack_pack (l : List Bits) : unpack (pack l) = l := by
  have := unpack_pack_append l []
  simpa [unpack_nil] using this

/-! ## Bounds from `PolyBound` -/

variable {I : Type} {D : I → Dom} {z : I → ℕ}

/-- From the calculus to `ComputedBySize`. -/
lemma computed_of_PS {n : I → ℕ} {f : I → Bits → Bits}
    (h : PS (fun i => Dom.str (n i)) z (fun i a => f i a.1)) :
    ∃ S : I → ℕ, PB z S ∧ ∀ i, ComputedBySize (f i) (n i) (S i) := by
  have h' := PS.packOne h
  obtain ⟨M, s, hM, hs, k⟩ := h'
  refine ⟨fun i => M i * (M i * s i + 2) + M i, PB.add (PB.mul hM (PB.add (PB.mul hM hs)
    (PB.const z 2))) hM, fun i => ?_⟩
  obtain ⟨F, hF, hFv⟩ := net_joint (D := Dom.str (n i)) (M i)
    (fun p a => (TightPQRepetition.Main.packOne (f i a.1)).getD p false) (s i)
    (fun p _ => ((k i).2 p).2)
  refine computedBySize_of_net (L := M i) hF fun x hx => ?_
  let a : (Dom.str (n i)).α := ⟨x, hx⟩
  have e : (Dom.str (n i)).w a = inp x := rfl
  have hl := (k i).1 a
  refine ⟨hl, fun p hp => ?_⟩
  rw [← e, hFv a, List.getD_eq_getElem (List.ofFn _) _ (by simpa using hp), List.getElem_ofFn]

/-! ## The encrypted verifier -/

section Hat

variable (E : EncScheme) (V : Verifier) (hE : E.IsEfficient) (hV : V.IsEfficient)

end Hat

end TightPQRepetition.Main.Dev.L37
end

section
set_option autoImplicit false

/-! The cost of the simulating adversary `A_S`. -/

namespace TightPQRepetition.Main.Dev.L37

open TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ MIPRE.SAT

variable {I : Type} {D : I → Dom} {z : I → ℕ}

/-! ## The simulating adversary -/

section Sim

variable (E : EncScheme) (V : Verifier)

variable {E V}

variable (P : Polynomial ℕ)

variable (E V)

variable {E V}

variable (E V)

variable {E V}

end Sim

end TightPQRepetition.Main.Dev.L37
end

section
set_option autoImplicit false

/-! Lemma 3.5, part (1): a prover against `V̂` gives a prover against `V`. -/

namespace TightPQRepetition.Main.Dev.L35

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Circ
  TightPQRepetition.Main.Dev.Prob TightPQRepetition.Main.Dev.C541 TightPQRepetition.Main.Dev.L37

/-- The index of the controller circuits. -/
structure Ix where
  lam : ℕ
  j : ℕ
  n : ℕ

def Ix.z (i : Ix) : ℕ := i.lam + i.j + i.n

lemma pb_j : PB Ix.z Ix.j :=
  PB.le (PB.self Ix.z) fun i => by unfold Ix.z; omega

lemma pb_n : PB Ix.z Ix.n :=
  PB.le (PB.self Ix.z) fun i => by unfold Ix.z; omega

abbrev IxD : Ix → Dom := fun i => Dom.str i.n

lemma pb_dom : PB Ix.z (fun i => (IxD i).n) := pb_n

lemma ps_input : PS IxD Ix.z (fun _ a => a.1) :=
  PS.input (z := Ix.z) (n := fun i => i.n) pb_n

lemma polyBound_pow_succ (c d : ℕ) : PolyBound (fun w => c * (w + 1) ^ d) :=
  polyBound_mul (polyBound_const c) (polyBound_pow (polyBound_add polyBound_id (polyBound_const 1)) d)

lemma efficient₂_of_PS (f : ℕ → ℕ → Bits → Bits)
    (h : PS IxD Ix.z (fun i a => f i.lam i.j a.1)) : Efficient₂ f := by
  obtain ⟨S, ⟨c, d, hS⟩, k⟩ := computed_of_PS (z := Ix.z) (n := fun i => i.n)
    (f := fun i x => f i.lam i.j x) h
  refine ⟨fun w => c * (w + 1) ^ d, polyBound_pow_succ c d, fun lam j n => ?_⟩
  exact computedBySize_mono (k ⟨lam, j, n⟩) (hS ⟨lam, j, n⟩)

/-! ## The simulating prover -/

section Sim

variable (E : EncScheme) (V : Verifier) (hE : E.IsEfficient) (hV : V.IsEfficient)

/-! ### The view -/

/-! ### The run -/

/-! ### Efficiency -/

lemma qpt_len {A : ℕ → Strategy} (hA : IsQPT A) :
    ∃ P : Polynomial ℕ, ∀ lam j v,
      ((A lam).toCore j v).length ≤ P.eval lam ∧ ((A lam).toVerifier j v).length ≤ P.eval lam := by
  obtain ⟨_, _, _, _, L, ⟨P, hP⟩, h⟩ := hA
  exact ⟨P, fun lam j v => ⟨(h lam j v).1.trans (hP _), (h lam j v).2.trans (hP _)⟩⟩

end Sim

end TightPQRepetition.Main.Dev.L35
end

section
set_option autoImplicit false

/-! Lemma 3.5, quantum single copy: the classical data of the prover and its round algorithms. -/

namespace TightPQRepetition.Main.Dev.L35Q

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Prob
  TightPQRepetition.Main.Dev.Rev TightPQRepetition.Main.Dev.Circ
open scoped Kronecker ComplexOrder MatrixOrder

def slice (x : Bits) (off len : ℕ) : Bits := (x.drop off).take len

lemma length_slice_le (x : Bits) (off len : ℕ) : (slice x off len).length ≤ len :=
  List.length_take_le _ _

/-- A netlist computing a program on a rewiring of the input. -/
lemma exists_viewnet (f : Bits → Bits) (view : Bits → Bits) (nx K Lb : ℕ) (s : Polynomial ℕ)
    (c : ℕ) (hw : Wired (fun x : {x : Bits // x.length = nx} => inp x.1) (fun x => view x.1))
    (hlen : ∀ x : Bits, x.length = nx → (view x).length ≤ Lb)
    (hf : ∀ n, ComputedBySize f n (s.eval (c + n))) :
    ∃ F : (ℕ → Bool) → List Bool,
      Net F (nx + s.eval (c + Lb) * (s.eval (c + Lb) + 1) + 4) ∧
      ∀ x : Bits, x.length = nx →
        F (inp x) = (List.range K).map fun i => (f (view x)).getD i false := by
  obtain ⟨l, hl⟩ := hw
  have hv : ∀ x : Bits, x.length = nx → view x = l.map (Sum.elim id (inp x)) :=
    fun x hx => hl ⟨x, hx⟩
  have hlb : l.length ≤ Lb := by
    have h0 : (zeros nx).length = nx := by simp [zeros]
    have := hlen _ h0
    rw [hv _ h0, List.length_map] at this
    exact this
  have hsf : ComputedBySize f l.length (s.eval (c + Lb)) :=
    computedBySize_mono (hf l.length) (eval_mono s (by omega))
  obtain ⟨G, hG, hGs⟩ := net_of_computedBySize hsf
  have F0 := net_rewire (net_inputs nx) l
  have F1 := Net.comp F0 hG
  have F2 := net_rewire F1 ((List.range K).map fun i => Sum.inr (2 * i + 1))
  refine ⟨_, F2.mono (by omega), fun x hx => ?_⟩
  have e0 : (List.ofFn fun i : Fin nx => inp x i) = x := by
    refine List.ext_getElem (by simp [hx]) fun i h1 h2 => ?_
    rw [List.getElem_ofFn]
    exact List.getD_eq_getElem _ _ h2
  have e1 : (fun i => (l.map (Sum.elim id (fun i => (List.ofFn fun i : Fin nx => inp x i).getD i
      false))).getD i false) = inp (view x) := by
    rw [e0, hv x hx]
    rfl
  rw [List.map_map]
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp, Sum.elim_inr]
  rw [e1]
  have hxl : (view x).length = l.length := by rw [hv x hx, List.length_map]
  rw [(hGs (view x) hxl).2, getD_packOne_odd]

lemma wired_slice {nx : ℕ} (off len : ℕ) :
    Wired (fun x : {x : Bits // x.length = nx} => inp x.1) (fun x => slice x.1 off len) := by
  refine Wired.vars (min len (nx - off)) (fun i => off + i.val) fun x => ?_
  refine List.ext_getElem (by simp [slice, x.2]) fun i h1 h2 => ?_
  have hi : i < min len (nx - off) := by simpa using h2
  rw [List.getElem_ofFn]
  simp only [slice, List.getElem_take, List.getElem_drop, inp]
  exact (List.getD_eq_getElem _ _ (by rw [x.2]; omega)).symm

lemma length_pack_le (l : List Bits) (B : ℕ) (h : ∀ x ∈ l, x.length ≤ B) :
    (TightPQRepetition.Main.pack l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp [TightPQRepetition.Main.pack]
  | cons x l ih =>
    have h1 := h x (by simp)
    have h2 := ih fun y hy => h y (by simp [hy])
    have : TightPQRepetition.Main.pack (x :: l) =
        TightPQRepetition.Main.packOne x ++ TightPQRepetition.Main.pack l := by
      simp [TightPQRepetition.Main.pack]
    rw [this, List.length_append, length_packOne, List.length_cons, Nat.add_mul, one_mul]
    omega

lemma length_flattenPairs (l : List (Bits × Bits)) : (flattenPairs l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have : flattenPairs (p :: l) = [p.1, p.2] ++ flattenPairs l := rfl
    rw [this, List.length_append, ih]
    simp
    omega

section Data

variable (Q : QFHE) (V : Verifier) (P : ℕ → Strategy) (a : ℕ → ℕ → ℕ) (lam : ℕ)

def qOff (j : ℕ) : ℕ := ((List.range j).map (V.qLen lam)).sum

noncomputable def olen (j : ℕ) : ℕ := (P lam).outLen j

noncomputable def oOff (j : ℕ) : ℕ := ((List.range j).map (olen P lam)).sum

noncomputable def Hl : ℕ := (P lam).tape + (qOff V lam (V.rounds lam) + oOff P lam (V.rounds lam))

noncomputable abbrev Ml : ℕ := (P lam).n + Hl V P lam

noncomputable def uS (x : Bits) : Bits := slice x 0 (P lam).tape

noncomputable def qS (i : ℕ) (x : Bits) : Bits :=
  slice x ((P lam).tape + qOff V lam i) (V.qLen lam i)

noncomputable def cS (i : ℕ) (x : Bits) : Bits :=
  slice x ((P lam).tape + qOff V lam (V.rounds lam) + oOff P lam i) (olen P lam i)

noncomputable def histS (j : ℕ) (x : Bits) : List (Bits × Bits) :=
  (List.range j).map fun i => (qS V P lam i x, cS V P lam i x)

noncomputable def view1 (j : ℕ) (x : Bits) : Bits :=
  TightPQRepetition.Main.pack (controllerView (uS P lam x) (histS V P lam j x) ++
    [slice x (Hl V P lam) (V.qLen lam j)])

noncomputable def view2 (j : ℕ) (x : Bits) : Bits :=
  TightPQRepetition.Main.pack (controllerView (uS P lam x) (histS V P lam j x ++
    [(slice x (Hl V P lam) (V.qLen lam j),
      slice x (Hl V P lam + V.qLen lam j) (olen P lam j))]))

lemma wired_list {nx : ℕ} (l : List (Bits → Bits))
    (h : ∀ g ∈ l, Wired (fun x : {x : Bits // x.length = nx} => inp x.1) (fun x => g x.1)) :
    Wired (fun x : {x : Bits // x.length = nx} => inp x.1)
      (fun x => TightPQRepetition.Main.pack (l.map fun g => g x.1)) :=
  Wired.pack l (fun g (x : {x : Bits // x.length = nx}) => g x.1) h

noncomputable def hl (j : ℕ) : List (Bits → Bits) :=
  (List.range j).flatMap fun i => [qS V P lam i, cS V P lam i]

lemma hl_map (j : ℕ) (x : Bits) :
    (hl V P lam j).map (fun g => g x) = flattenPairs (histS V P lam j x) := by
  unfold hl histS flattenPairs
  rw [List.map_flatMap, List.flatMap_map]
  rfl

lemma hl_wired (j nx : ℕ) : ∀ g ∈ hl V P lam j,
    Wired (fun x : {x : Bits // x.length = nx} => inp x.1) (fun x => g x.1) := by
  intro g hg
  obtain ⟨i, _, hg⟩ := List.mem_flatMap.1 hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact wired_slice _ _
  · exact wired_slice _ _

lemma wired_view1 (j nx : ℕ) :
    Wired (fun x : {x : Bits // x.length = nx} => inp x.1) (fun x => view1 V P lam j x.1) := by
  have := wired_list (nx := nx) (uS P lam :: hl V P lam j ++
    [fun x => slice x (Hl V P lam) (V.qLen lam j)]) (fun g hg => by
      rcases List.mem_append.1 hg with hg | hg
      · rcases List.mem_cons.1 hg with rfl | hg
        · exact wired_slice _ _
        · exact hl_wired V P lam j nx g hg
      · rw [List.mem_singleton] at hg
        subst hg
        exact wired_slice _ _)
  have e : (fun x : {x : Bits // x.length = nx} => view1 V P lam j x.1) =
      fun x => TightPQRepetition.Main.pack ((uS P lam :: hl V P lam j ++
        [fun x => slice x (Hl V P lam) (V.qLen lam j)]).map fun g => g x.1) := by
    funext x
    rw [List.map_append, List.map_cons, hl_map]
    rfl
  rw [e]
  exact this

lemma wired_view2 (j nx : ℕ) :
    Wired (fun x : {x : Bits // x.length = nx} => inp x.1) (fun x => view2 V P lam j x.1) := by
  have := wired_list (nx := nx) (uS P lam :: hl V P lam j ++
    [fun x => slice x (Hl V P lam) (V.qLen lam j),
     fun x => slice x (Hl V P lam + V.qLen lam j) (olen P lam j)]) (fun g hg => by
      rcases List.mem_append.1 hg with hg | hg
      · rcases List.mem_cons.1 hg with rfl | hg
        · exact wired_slice _ _
        · exact hl_wired V P lam j nx g hg
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact wired_slice _ _
        · exact wired_slice _ _)
  have e : (fun x : {x : Bits // x.length = nx} => view2 V P lam j x.1) =
      fun x => TightPQRepetition.Main.pack ((uS P lam :: hl V P lam j ++
        [fun x => slice x (Hl V P lam) (V.qLen lam j),
         fun x => slice x (Hl V P lam + V.qLen lam j) (olen P lam j)]).map fun g => g x.1) := by
    funext x
    rw [List.map_append, List.map_cons, hl_map]
    unfold view2 controllerView
    congr 1
    simp [flattenPairs]
  rw [e]
  exact this

/-- The length of the views, given a bound on all the pieces. -/
lemma length_view (B j : ℕ) (x : Bits) (ht : (P lam).tape ≤ B) (hq : ∀ i ≤ j, V.qLen lam i ≤ B)
    (ho : ∀ i ≤ j, olen P lam i ≤ B) :
    (view1 V P lam j x).length ≤ (2 * j + 3) * (2 * B + 1) ∧
      (view2 V P lam j x).length ≤ (2 * j + 3) * (2 * B + 1) := by
  have hu : (uS P lam x).length ≤ B := (length_slice_le _ _ _).trans ht
  have hh : ∀ y ∈ flattenPairs (histS V P lam j x), y.length ≤ B := by
    intro y hy
    rw [← hl_map] at hy
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hy
    obtain ⟨i, hi, hg⟩ := List.mem_flatMap.1 hg
    have hi' := List.mem_range.1 hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact (length_slice_le _ _ _).trans (hq i (by omega))
    · exact (length_slice_le _ _ _).trans (ho i (by omega))
  have hlen : (flattenPairs (histS V P lam j x)).length = 2 * j := by
    rw [length_flattenPairs]
    simp [histS]
  constructor
  · unfold view1 controllerView
    refine (length_pack_le _ B fun y hy => ?_).trans (Nat.mul_le_mul_right _ ?_)
    · rcases List.mem_append.1 hy with hy | hy
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact hu
        · exact hh y hy
      · rw [List.mem_singleton] at hy
        subst hy
        exact (length_slice_le _ _ _).trans (hq j le_rfl)
    · rw [List.length_append, List.length_cons, hlen]
      simp
  · have e : view2 V P lam j x = TightPQRepetition.Main.pack (uS P lam x ::
        flattenPairs (histS V P lam j x) ++ [slice x (Hl V P lam) (V.qLen lam j),
          slice x (Hl V P lam + V.qLen lam j) (olen P lam j)]) := by
      unfold view2 controllerView
      congr 1
      simp [flattenPairs]
    rw [e]
    refine (length_pack_le _ B fun y hy => ?_).trans (Nat.mul_le_mul_right _ ?_)
    · rcases List.mem_append.1 hy with hy | hy
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact hu
        · exact hh y hy
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact (length_slice_le _ _ _).trans (hq j le_rfl)
        · exact (length_slice_le _ _ _).trans (ho j le_rfl)
    · rw [List.length_append, List.length_cons, hlen]
      simp

/-! ## The wiring of a round -/

noncomputable def owl (hP : (P lam).Valid) (j : ℕ) : Fin (olen P lam j) ↪ Fin (P lam).n :=
  ⟨((P lam).stepAt j).outW.get, List.nodup_iff_injective_get.1 (by
    unfold Strategy.stepAt
    rw [List.getD_eq_getElem?_getD]
    cases h : (P lam).steps[j]? with
    | none => exact List.nodup_nil
    | some s => exact (hP.2 s (List.mem_of_getElem? h)).2)⟩

lemma nodup_inW (hP : (P lam).Valid) (j : ℕ) : ((P lam).stepAt j).inW.Nodup := by
  unfold Strategy.stepAt
  rw [List.getD_eq_getElem?_getD]
  cases h : (P lam).steps[j]? with
  | none => exact List.nodup_nil
  | some s => exact (hP.2 s (List.mem_of_getElem? h)).1

noncomputable def sgl (j : ℕ) (i : Fin (Hl V P lam)) :
    Bool ⊕ (Fin (V.qLen lam j) ⊕ Fin (olen P lam j)) :=
  if h : (P lam).tape + qOff V lam j ≤ i.val ∧
      i.val < (P lam).tape + qOff V lam j + V.qLen lam j then
    .inr (.inl ⟨i.val - ((P lam).tape + qOff V lam j), by omega⟩)
  else if h' : (P lam).tape + qOff V lam (V.rounds lam) + oOff P lam j ≤ i.val ∧
      i.val < (P lam).tape + qOff V lam (V.rounds lam) + oOff P lam j + olen P lam j then
    .inr (.inr ⟨i.val - ((P lam).tape + qOff V lam (V.rounds lam) + oOff P lam j), by omega⟩)
  else .inl false

/-- The round `j` of `P` as a quantum algorithm on the plaintext memory. -/
structure StepData (j : ℕ) where
  B : QAlg 0 (Ml V P lam + V.qLen lam j) (Ml V P lam + (a lam j + 0))
  F1 : (ℕ → Bool) → List Bool
  F2 : (ℕ → Bool) → List Bool
  ow : Fin (olen P lam j) ↪ Fin (P lam).n
  ow_eq : List.ofFn ow = ((P lam).stepAt j).outW
  F1_eq : ∀ x : Bits, x.length = Hl V P lam + V.qLen lam j →
    F1 (inp x) = (List.range ((P lam).stepAt j).inW.length).map fun i =>
      ((P lam).toCore j (view1 V P lam j x)).getD i false
  F2_eq : ∀ x : Bits, x.length = Hl V P lam + V.qLen lam j + olen P lam j →
    F2 (inp x) = (List.range (a lam j)).map fun i =>
      ((P lam).toVerifier j (view2 V P lam j x)).getD i false
  B_eq : ∀ (Φ : Qubits ((P lam).n + Hl V P lam) → ℂ) (q : Qubits (V.qLen lam j)),
    B.plainChannel.apply (tm (vecMulVec Φ (star Φ)) (basisDensity q)) =
      ∑ κ : Qubits (Hl V P lam), ∑ c : Qubits (olen P lam j),
        tm (vecMulVec (Psim ((P lam).stepAt j).circ ((P lam).stepAt j).inW ow (sgl V P lam j) F1
              κ q c Φ)
            (star (Psim ((P lam).stepAt j).circ ((P lam).stepAt j).inW ow (sgl V P lam j) F1
              κ q c Φ)))
          (tm (basisDensity (ansm F2 (a lam j) κ q c)) (1 : Matrix (Qubits 0) (Qubits 0) ℂ))

/-- The bound on the size of a round algorithm, from bounds on its pieces. -/
def stepBound (s : Polynomial ℕ) (lam j B Ht n : ℕ) : ℕ :=
  2 * n + 5 * Ht + B + 3 * B + 3 * B +
    10 * ((Ht + B) + s.eval (lam + j + (2 * j + 3) * (2 * B + 1)) *
      (s.eval (lam + j + (2 * j + 3) * (2 * B + 1)) + 1) + 4) +
    10 * ((Ht + B + B) + s.eval (lam + j + (2 * j + 3) * (2 * B + 1)) *
      (s.eval (lam + j + (2 * j + 3) * (2 * B + 1)) + 1) + 4) + B + B

lemma exists_stepData (hP : (P lam).Valid) (s : Polynomial ℕ)
    (h1 : ∀ j n, ComputedBySize ((P lam).toCore j) n (s.eval (lam + j + n)))
    (h2 : ∀ j n, ComputedBySize ((P lam).toVerifier j) n (s.eval (lam + j + n)))
    (j B : ℕ) (ht : (P lam).tape ≤ B) (hq : ∀ i ≤ j, V.qLen lam i ≤ B)
    (ho : ∀ i ≤ j, olen P lam i ≤ B) (haB : a lam j ≤ B)
    (hc : ((P lam).stepAt j).circ.length ≤ B) (hw : ((P lam).stepAt j).inW.length ≤ B) :
    ∃ D : StepData V P a lam j,
      D.B.size ≤ stepBound s lam j B (Hl V P lam) (P lam).n := by
  let Lb := (2 * j + 3) * (2 * B + 1)
  obtain ⟨F1, n1, e1⟩ := exists_viewnet ((P lam).toCore j) (view1 V P lam j)
    (Hl V P lam + V.qLen lam j) ((P lam).stepAt j).inW.length Lb s (lam + j)
    (wired_view1 V P lam j _) (fun x _ => (length_view V P lam B j x ht hq ho).1) (h1 j)
  obtain ⟨F2, n2, e2⟩ := exists_viewnet ((P lam).toVerifier j) (view2 V P lam j)
    (Hl V P lam + V.qLen lam j + olen P lam j) (a lam j) Lb s (lam + j)
    (wired_view2 V P lam j _) (fun x _ => (length_view V P lam B j x ht hq ho).2) (h2 j)
  obtain ⟨Bq, hBs, hBe⟩ := exists_step ((P lam).stepAt j).circ ((P lam).stepAt j).inW
    (owl P lam hP j) (sgl V P lam j) F1 F2 (nodup_inW P lam hP j) _ _ n1 n2 (a lam j)
  refine ⟨⟨Bq, F1, F2, owl P lam hP j, List.ofFn_get _, e1, e2, hBe⟩, hBs.trans ?_⟩
  have a1 := hq j le_rfl
  have a2 := ho j le_rfl
  unfold stepBound
  simp only [Lb]
  omega

end Data

/-! ## The layout of the prover -/

section Layout

variable (Q : QFHE) (lam M : ℕ) (qlen a : ℕ → ℕ)
  (B : (j : ℕ) → QAlg 0 (M + qlen j) (M + (a j + 0)))

def Lm : ℕ → ℕ
  | 0 => M
  | _ + 1 => Q.evLen lam M

def lsm : ℕ → List ℕ
  | 0 => [qlen 0]
  | j + 1 => [qlen (j + 1), Q.skLen lam]

def kp1 (q sk : ℕ) : Fin sk ↪ Fin (q + (sk + 0)) :=
  (Fin.castAddEmb 0).trans (Fin.natAddEmb q)

lemma qk0 (q : ℕ) : ∀ (i : Fin q) (j : Fin 0), (Fin.castAddEmb 0 : Fin q ↪ Fin (q + 0)) i ≠
    (⟨fun x => x.elim0, fun x => x.elim0⟩ : Fin 0 ↪ Fin (q + 0)) j :=
  fun _ j => j.elim0

lemma qk1 (q sk : ℕ) : ∀ (i : Fin q) (j : Fin sk),
    (Fin.castAddEmb (sk + 0) : Fin q ↪ Fin (q + (sk + 0))) i ≠ kp1 q sk j := by
  intro i j h
  have : i.val = q + j.val := congrArg Fin.val h
  have := i.2
  omega

/-- The circuit evaluated homomorphically in round `j`: decrypt the memory, run round `j`. -/
noncomputable def Calg : (j : ℕ) → QAlg 0 (Lm Q lam M j + (lsm Q lam qlen j).sum)
    (M + (a j + 0))
  | 0 => compAlg (idAlg M) (B 0) (Fin.castAddEmb 0 : Fin (qlen 0) ↪ Fin (qlen 0 + 0))
      ⟨fun x => x.elim0, fun x => x.elim0⟩ (qk0 _)
  | j + 1 => compAlg (Q.decQ lam M) (B (j + 1))
      (Fin.castAddEmb (Q.skLen lam + 0) : Fin (qlen (j + 1)) ↪ Fin (qlen (j + 1) +
        (Q.skLen lam + 0)))
      (kp1 (qlen (j + 1)) (Q.skLen lam)) (qk1 _ _)

noncomputable def Eq_ (j : ℕ) := Q.encQ lam (Lm Q lam M j)

noncomputable def Fq (j : ℕ) :=
  Q.evalQ lam (Lm Q lam M j :: lsm Q lam qlen j) [M, a j] (Calg Q lam M qlen a B j)

/-- The length of the ciphertexts of the registers besides the memory. -/
def rct (j : ℕ) : ℕ := ((lsm Q lam qlen j).map (Q.ctLen lam)).sum

noncomputable def off (j : ℕ) : ℕ :=
  M + ((List.range j).map fun i => (Eq_ Q lam M i).w + (Fq Q lam M qlen a B i).w).sum

lemma off_succ (j : ℕ) : off Q lam M qlen a B (j + 1) =
    off Q lam M qlen a B j + ((Eq_ Q lam M j).w + (Fq Q lam M qlen a B j).w) := by
  unfold off
  rw [List.range_succ, List.map_append, List.sum_append]
  simp [Nat.add_assoc]

lemma off_mono : Monotone (off Q lam M qlen a B) :=
  monotone_nat_of_le_succ fun j => by rw [off_succ]; omega

noncomputable def eIn (j : ℕ) (u : Fin (Lm Q lam M j)) : Fin (Eq_ Q lam M j).w :=
  (Eq_ Q lam M j).inW (Fin.natAdd (Q.pkLen lam) u)

noncomputable def fMem (j : ℕ) (t : Fin (Q.ctLen lam (Lm Q lam M j))) :
    Fin (Fq Q lam M qlen a B j).w :=
  (Fq Q lam M qlen a B j).inW (Fin.natAdd (Q.pkLen lam) (Fin.castAdd (rct Q lam qlen j) t))

noncomputable def fOut (j : ℕ) (i : Fin (Q.evLen lam M)) : Fin (Fq Q lam M qlen a B j).w :=
  (Fq Q lam M qlen a B j).outW (Fin.castAdd (Q.evLen lam (a j) + 0) i)

lemma eIn_inj (j : ℕ) : Function.Injective (eIn Q lam M j) := fun _ _ h =>
  Fin.natAdd_injective _ _ ((Eq_ Q lam M j).inW.injective h)

lemma fMem_inj (j : ℕ) : Function.Injective (fMem Q lam M qlen a B j) := fun _ _ h =>
  Fin.castAdd_injective _ _ (Fin.natAdd_injective _ _ ((Fq Q lam M qlen a B j).inW.injective h))

lemma fOut_inj (j : ℕ) : Function.Injective (fOut Q lam M qlen a B j) := fun _ _ h =>
  Fin.castAdd_injective _ _ ((Fq Q lam M qlen a B j).outW.injective h)

/-- The position of the memory register before round `j`. -/
noncomputable def rn : (j : ℕ) → Fin (Lm Q lam M j) → ℕ
  | 0 => fun i => i.val
  | j + 1 => fun i =>
      place (fMem Q lam M qlen a B j)
        (fun t => place (eIn Q lam M j) (rn j) (off Q lam M qlen a B j) ((Eq_ Q lam M j).outW t))
        (off Q lam M qlen a B j + (Eq_ Q lam M j).w) (fOut Q lam M qlen a B j i)

noncomputable def s1n (j : ℕ) : Fin (Eq_ Q lam M j).w → ℕ :=
  place (eIn Q lam M j) (rn Q lam M qlen a B j) (off Q lam M qlen a B j)

noncomputable def s2n (j : ℕ) : Fin (Fq Q lam M qlen a B j).w → ℕ :=
  place (fMem Q lam M qlen a B j) (fun t => s1n Q lam M qlen a B j ((Eq_ Q lam M j).outW t))
    (off Q lam M qlen a B j + (Eq_ Q lam M j).w)

lemma s1_props (j : ℕ) (h1 : ∀ i, rn Q lam M qlen a B j i < off Q lam M qlen a B j)
    (h2 : Function.Injective (rn Q lam M qlen a B j)) :
    (∀ i, s1n Q lam M qlen a B j i < off Q lam M qlen a B j + (Eq_ Q lam M j).w) ∧
      Function.Injective (s1n Q lam M qlen a B j) :=
  ⟨place_lt _ _ _ h1, place_injective _ _ _ h1 h2⟩

lemma s2_props (j : ℕ) (h1 : ∀ i, rn Q lam M qlen a B j i < off Q lam M qlen a B j)
    (h2 : Function.Injective (rn Q lam M qlen a B j)) :
    (∀ i, s2n Q lam M qlen a B j i < off Q lam M qlen a B (j + 1)) ∧
      Function.Injective (s2n Q lam M qlen a B j) := by
  obtain ⟨a1, a2⟩ := s1_props Q lam M qlen a B j h1 h2
  have b1 : ∀ t, s1n Q lam M qlen a B j ((Eq_ Q lam M j).outW t) <
      off Q lam M qlen a B j + (Eq_ Q lam M j).w := fun t => a1 _
  have b2 : Function.Injective fun t => s1n Q lam M qlen a B j ((Eq_ Q lam M j).outW t) :=
    a2.comp (Eq_ Q lam M j).outW.injective
  refine ⟨fun i => ?_, place_injective _ _ _ b1 b2⟩
  have := place_lt (fMem Q lam M qlen a B j) _ _ b1 i
  rw [off_succ]
  unfold s2n
  omega

lemma rn_props (j : ℕ) : (∀ i, rn Q lam M qlen a B j i < off Q lam M qlen a B j) ∧
    Function.Injective (rn Q lam M qlen a B j) := by
  induction j with
  | zero =>
    refine ⟨fun i => ?_, fun x y h => Fin.ext h⟩
    have : i.val < M := i.2
    show i.val < _
    unfold off
    omega
  | succ j ih =>
    obtain ⟨c1, c2⟩ := s2_props Q lam M qlen a B j ih.1 ih.2
    exact ⟨fun i => c1 _, c2.comp (fOut_inj Q lam M qlen a B j)⟩

variable (m : ℕ)

noncomputable def Nl : ℕ := off Q lam M qlen a B m

noncomputable def s1 (j : ℕ) (hj : j < m) : Fin (Eq_ Q lam M j).w ↪ Fin (Nl Q lam M qlen a B m) :=
  mkE (s1n Q lam M qlen a B j)
    (s1_props Q lam M qlen a B j (rn_props Q lam M qlen a B j).1 (rn_props Q lam M qlen a B j).2).2
    (fun i => by
      have h1 := (s1_props Q lam M qlen a B j (rn_props Q lam M qlen a B j).1
        (rn_props Q lam M qlen a B j).2).1 i
      have h2 := off_mono Q lam M qlen a B (show j + 1 ≤ m by omega)
      rw [off_succ] at h2
      unfold Nl
      omega)

noncomputable def s2 (j : ℕ) (hj : j < m) :
    Fin (Fq Q lam M qlen a B j).w ↪ Fin (Nl Q lam M qlen a B m) :=
  mkE (s2n Q lam M qlen a B j)
    (s2_props Q lam M qlen a B j (rn_props Q lam M qlen a B j).1 (rn_props Q lam M qlen a B j).2).2
    (fun i => by
      have h1 := (s2_props Q lam M qlen a B j (rn_props Q lam M qlen a B j).1
        (rn_props Q lam M qlen a B j).2).1 i
      have h2 := off_mono Q lam M qlen a B (show j + 1 ≤ m by omega)
      unfold Nl
      omega)

noncomputable def rr (j : ℕ) (hj : j ≤ m) : Fin (Lm Q lam M j) ↪ Fin (Nl Q lam M qlen a B m) :=
  mkE (rn Q lam M qlen a B j) (rn_props Q lam M qlen a B j).2 (fun i => by
    have h1 := (rn_props Q lam M qlen a B j).1 i
    have h2 := off_mono Q lam M qlen a B hj
    unfold Nl
    omega)

noncomputable def pkE (j : ℕ) (hj : j < m) : Fin (Q.pkLen lam) ↪ Fin (Nl Q lam M qlen a B m) :=
  (⟨fun i => (Eq_ Q lam M j).inW (Fin.castAdd (Lm Q lam M j) i), fun _ _ h =>
    Fin.castAdd_injective _ _ ((Eq_ Q lam M j).inW.injective h)⟩ :
      Fin (Q.pkLen lam) ↪ Fin (Eq_ Q lam M j).w).trans (s1 Q lam M qlen a B m j hj)

noncomputable def pkF (j : ℕ) (hj : j < m) : Fin (Q.pkLen lam) ↪ Fin (Nl Q lam M qlen a B m) :=
  (⟨fun i => (Fq Q lam M qlen a B j).inW (Fin.castAdd
      (Q.ctLen lam (Lm Q lam M j) + rct Q lam qlen j) i), fun _ _ h =>
    Fin.castAdd_injective _ _ ((Fq Q lam M qlen a B j).inW.injective h)⟩ :
      Fin (Q.pkLen lam) ↪ Fin (Fq Q lam M qlen a B j).w).trans (s2 Q lam M qlen a B m j hj)

noncomputable def rcW (j : ℕ) (hj : j < m) :
    Fin (rct Q lam qlen j) ↪ Fin (Nl Q lam M qlen a B m) :=
  (⟨fun t => (Fq Q lam M qlen a B j).inW (Fin.natAdd (Q.pkLen lam)
      (Fin.natAdd (Q.ctLen lam (Lm Q lam M j)) t)), fun _ _ h =>
    Fin.natAdd_injective _ _ (Fin.natAdd_injective _ _
      ((Fq Q lam M qlen a B j).inW.injective h))⟩ :
      Fin (rct Q lam qlen j) ↪ Fin (Fq Q lam M qlen a B j).w).trans (s2 Q lam M qlen a B m j hj)

noncomputable def oW (j : ℕ) (hj : j < m) :
    Fin (Q.evLen lam M + (Q.evLen lam (a j) + 0)) ↪ Fin (Nl Q lam M qlen a B m) :=
  (Fq Q lam M qlen a B j).outW.trans (s2 Q lam M qlen a B m j hj)

noncomputable def stepL (j : ℕ) (hj : j < m) : RoundStep (Nl Q lam M qlen a B m) :=
  ⟨List.ofFn (pkE Q lam M qlen a B m j hj) ++ List.ofFn (pkF Q lam M qlen a B m j hj) ++
      List.ofFn (rcW Q lam M qlen a B m j hj),
    onWires (Eq_ Q lam M j).circ (s1 Q lam M qlen a B m j hj) ++
      onWires (Fq Q lam M qlen a B j).circ (s2 Q lam M qlen a B m j hj),
    ansW (oW Q lam M qlen a B m j hj)⟩

/-! ### Which wires are which -/

section Wires

variable (j : ℕ) (hj : j < m)

lemma pkE_val (i : Fin (Q.pkLen lam)) : (pkE Q lam M qlen a B m j hj i).val =
    off Q lam M qlen a B j + ((Eq_ Q lam M j).inW (Fin.castAdd (Lm Q lam M j) i)).val := by
  show s1n Q lam M qlen a B j ((Eq_ Q lam M j).inW (Fin.castAdd (Lm Q lam M j) i)) = _
  refine place_off _ _ _ _ fun u h => ?_
  have := congrArg Fin.val ((Eq_ Q lam M j).inW.injective h)
  simp only [Fin.val_natAdd, Fin.val_castAdd] at this
  have := i.2
  omega

lemma pkF_val (i : Fin (Q.pkLen lam)) : (pkF Q lam M qlen a B m j hj i).val =
    off Q lam M qlen a B j + (Eq_ Q lam M j).w + ((Fq Q lam M qlen a B j).inW (Fin.castAdd
      (Q.ctLen lam (Lm Q lam M j) + rct Q lam qlen j) i)).val := by
  show s2n Q lam M qlen a B j _ = _
  refine place_off _ _ _ _ fun u h => ?_
  have : Q.pkLen lam + u.val = i.val := congrArg Fin.val ((Fq Q lam M qlen a B j).inW.injective h)
  have := i.2
  omega

lemma rcW_val (t : Fin (rct Q lam qlen j)) : (rcW Q lam M qlen a B m j hj t).val =
    off Q lam M qlen a B j + (Eq_ Q lam M j).w + ((Fq Q lam M qlen a B j).inW (Fin.natAdd
      (Q.pkLen lam) (Fin.natAdd (Q.ctLen lam (Lm Q lam M j)) t))).val := by
  show s2n Q lam M qlen a B j _ = _
  refine place_off _ _ _ _ fun u h => ?_
  have : Q.pkLen lam + u.val = Q.pkLen lam + (Q.ctLen lam (Lm Q lam M j) + t.val) :=
    congrArg Fin.val ((Fq Q lam M qlen a B j).inW.injective h)
  have := u.2
  omega

lemma mem_inW (w : Fin (Nl Q lam M qlen a B m)) (h : w ∈ (stepL Q lam M qlen a B m j hj).inW) :
    off Q lam M qlen a B j ≤ w.val ∧ w.val < off Q lam M qlen a B (j + 1) := by
  rw [off_succ]
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h
      rw [pkE_val]
      have := ((Eq_ Q lam M j).inW (Fin.castAdd (Lm Q lam M j) i)).2
      omega
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h
      rw [pkF_val]
      have := ((Fq Q lam M qlen a B j).inW (Fin.castAdd
        (Q.ctLen lam (Lm Q lam M j) + rct Q lam qlen j) i)).2
      omega
  · obtain ⟨t, rfl⟩ := List.mem_ofFn.1 h
    rw [rcW_val]
    have := ((Fq Q lam M qlen a B j).inW (Fin.natAdd (Q.pkLen lam)
      (Fin.natAdd (Q.ctLen lam (Lm Q lam M j)) t))).2
    omega

lemma nodup_stepL : (stepL Q lam M qlen a B m j hj).inW.Nodup ∧
    (stepL Q lam M qlen a B m j hj).outW.Nodup := by
  refine ⟨?_, List.nodup_ofFn.2 (Function.Embedding.injective _)⟩
  have e1 : ∀ i t, pkE Q lam M qlen a B m j hj i ≠ pkF Q lam M qlen a B m j hj t := by
    intro i t h
    have := congrArg Fin.val h
    rw [pkE_val, pkF_val] at this
    have := ((Eq_ Q lam M j).inW (Fin.castAdd (Lm Q lam M j) i)).2
    omega
  have e2 : ∀ i t, pkE Q lam M qlen a B m j hj i ≠ rcW Q lam M qlen a B m j hj t := by
    intro i t h
    have := congrArg Fin.val h
    rw [pkE_val, rcW_val] at this
    have := ((Eq_ Q lam M j).inW (Fin.castAdd (Lm Q lam M j) i)).2
    omega
  have e3 : ∀ i t, pkF Q lam M qlen a B m j hj i ≠ rcW Q lam M qlen a B m j hj t := by
    intro i t h
    have h' : (s2 Q lam M qlen a B m j hj) _ = (s2 Q lam M qlen a B m j hj) _ := h
    have : i.val = Q.pkLen lam + (Q.ctLen lam (Lm Q lam M j) + t.val) :=
      congrArg Fin.val ((Fq Q lam M qlen a B j).inW.injective
        ((s2 Q lam M qlen a B m j hj).injective h'))
    have := i.2
    omega
  refine List.Nodup.append (List.Nodup.append (List.nodup_ofFn.2 (Function.Embedding.injective _))
    (List.nodup_ofFn.2 (Function.Embedding.injective _)) ?_)
    (List.nodup_ofFn.2 (Function.Embedding.injective _)) ?_
  · intro w h1 h2
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h1
    obtain ⟨t, ht⟩ := List.mem_ofFn.1 h2
    exact e1 i t ht.symm
  · intro w h1 h2
    obtain ⟨t, rfl⟩ := List.mem_ofFn.1 h2
    rcases List.mem_append.1 h1 with h1 | h1
    · obtain ⟨i, hi⟩ := List.mem_ofFn.1 h1
      exact e2 i t hi
    · obtain ⟨i, hi⟩ := List.mem_ofFn.1 h1
      exact e3 i t hi

/-- The message loaded in a round. -/
def msg {p r : ℕ} (pk : Qubits p) (d : Qubits r) : Bits := toBits pk ++ toBits pk ++ toBits d

/-- One round of the prover on the physical state. -/
theorem round_step (ψ : Qubits (Nl Q lam M qlen a B m) → ℂ)
    (hψ : Pinned (fun w => off Q lam M qlen a B j ≤ w.val) (fun _ => false) ψ)
    (pk : Qubits (Q.pkLen lam)) (d : Qubits (rct Q lam qlen j))
    (c : Qubits (Q.evLen lam (a j))) :
    let ψ' := outcomeProj (stepL Q lam M qlen a B m j hj).outW (toBits c) *ᵥ
      ((stepL Q lam M qlen a B m j hj).circ.unitary *ᵥ
        (loadX (stepL Q lam M qlen a B m j hj).inW (msg pk d) *ᵥ ψ))
    red (rr Q lam M qlen a B m (j + 1) hj) ψ' ψ' =
        blk (((Fq Q lam M qlen a B j).channel pk).apply
          (tm (((Eq_ Q lam M j).channel pk).apply
            (red (rr Q lam M qlen a B m j hj.le) ψ ψ)) (basisDensity d))) c ∧
      Pinned (fun w => off Q lam M qlen a B (j + 1) ≤ w.val) (fun _ => false) ψ' := by
  intro ψ'
  set σ1 := s1 Q lam M qlen a B m j hj with hσ1
  set σ2 := s2 Q lam M qlen a B m j hj with hσ2
  set w := (stepL Q lam M qlen a B m j hj).inW with hw
  set x := msg pk d with hx
  have v1 : ∀ i, (σ1 i).val = s1n Q lam M qlen a B j i := fun _ => rfl
  have v2 : ∀ i, (σ2 i).val = s2n Q lam M qlen a B j i := fun _ => rfl
  have rnp := rn_props Q lam M qlen a B j
  have s1p := s1_props Q lam M qlen a B j rnp.1 rnp.2
  have s2p := s2_props Q lam M qlen a B j rnp.1 rnp.2
  have hrr : ∀ i, (rr Q lam M qlen a B m j hj.le i) ∉ w := by
    intro i h
    have := (mem_inW Q lam M qlen a B m j hj _ h).1
    have h' : rn Q lam M qlen a B j i < off Q lam M qlen a B j := rnp.1 i
    exact absurd this (not_le.2 h')
  -- the loaded values
  have l1 : (List.ofFn (pkE Q lam M qlen a B m j hj)).length = (toBits pk).length := by
    simp [toBits]
  have l2 : (List.ofFn (pkF Q lam M qlen a B m j hj)).length = (toBits pk).length := by
    simp [toBits]
  have flip : ∀ z, flipMask w x z =
      (flipMask (List.ofFn (pkE Q lam M qlen a B m j hj)) (toBits pk) z ||
        flipMask (List.ofFn (pkF Q lam M qlen a B m j hj)) (toBits pk) z ||
        flipMask (List.ofFn (rcW Q lam M qlen a B m j hj)) (toBits d) z) := by
    intro z
    show flipMask (List.ofFn (pkE Q lam M qlen a B m j hj) ++
      List.ofFn (pkF Q lam M qlen a B m j hj) ++ List.ofFn (rcW Q lam M qlen a B m j hj))
      (toBits pk ++ toBits pk ++ toBits d) z = _
    rw [flipMask_append _ _ _ _ (by rw [List.length_append, List.length_append, l1, l2]),
      flipMask_append _ _ _ _ l1]
  have nE : ∀ z : Fin (Nl Q lam M qlen a B m), z.val < off Q lam M qlen a B j + (Eq_ Q lam M j).w →
      flipMask (List.ofFn (pkF Q lam M qlen a B m j hj)) (toBits pk) z = false ∧
      flipMask (List.ofFn (rcW Q lam M qlen a B m j hj)) (toBits d) z = false := by
    intro z hz
    constructor
    · refine flipMask_notMem _ _ _ fun h => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h
      rw [pkF_val] at hz
      omega
    · refine flipMask_notMem _ _ _ fun h => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h
      rw [rcW_val] at hz
      omega
  have fE : ∀ i : Fin (Q.pkLen lam), flipMask w x (pkE Q lam M qlen a B m j hj i) = pk i := by
    intro i
    have hz : (pkE Q lam M qlen a B m j hj i).val <
        off Q lam M qlen a B j + (Eq_ Q lam M j).w := by
      rw [pkE_val]
      have := ((Eq_ Q lam M j).inW (Fin.castAdd (Lm Q lam M j) i)).2
      omega
    rw [flip, (nE _ hz).1, (nE _ hz).2, flipMask_ofFn, Bool.or_false, Bool.or_false]
  have fF : ∀ i : Fin (Q.pkLen lam), flipMask w x (pkF Q lam M qlen a B m j hj i) = pk i := by
    intro i
    have h1 : flipMask (List.ofFn (pkE Q lam M qlen a B m j hj)) (toBits pk)
        (pkF Q lam M qlen a B m j hj i) = false := by
      refine flipMask_notMem _ _ _ fun h => ?_
      obtain ⟨t, ht⟩ := List.mem_ofFn.1 h
      have := congrArg Fin.val ht
      rw [pkE_val, pkF_val] at this
      have := ((Eq_ Q lam M j).inW (Fin.castAdd (Lm Q lam M j) t)).2
      omega
    have h2 : flipMask (List.ofFn (rcW Q lam M qlen a B m j hj)) (toBits d)
        (pkF Q lam M qlen a B m j hj i) = false := by
      refine flipMask_notMem _ _ _ fun h => ?_
      obtain ⟨t, ht⟩ := List.mem_ofFn.1 h
      have := congrArg Fin.val (σ2.injective ht)
      have e : Q.pkLen lam + (Q.ctLen lam (Lm Q lam M j) + t.val) = i.val :=
        congrArg Fin.val ((Fq Q lam M qlen a B j).inW.injective (σ2.injective ht))
      have := i.2
      omega
    rw [flip, h1, h2, flipMask_ofFn, Bool.false_or, Bool.or_false]
  have fR : ∀ t, flipMask w x (rcW Q lam M qlen a B m j hj t) = d t := by
    intro t
    have h1 : flipMask (List.ofFn (pkE Q lam M qlen a B m j hj)) (toBits pk)
        (rcW Q lam M qlen a B m j hj t) = false := by
      refine flipMask_notMem _ _ _ fun h => ?_
      obtain ⟨i, hi⟩ := List.mem_ofFn.1 h
      have := congrArg Fin.val hi
      rw [pkE_val, rcW_val] at this
      have := ((Eq_ Q lam M j).inW (Fin.castAdd (Lm Q lam M j) i)).2
      omega
    have h2 : flipMask (List.ofFn (pkF Q lam M qlen a B m j hj)) (toBits pk)
        (rcW Q lam M qlen a B m j hj t) = false := by
      refine flipMask_notMem _ _ _ fun h => ?_
      obtain ⟨i, hi⟩ := List.mem_ofFn.1 h
      have e : i.val = Q.pkLen lam + (Q.ctLen lam (Lm Q lam M j) + t.val) :=
        congrArg Fin.val ((Fq Q lam M qlen a B j).inW.injective (σ2.injective hi))
      have := i.2
      omega
    rw [flip, h1, h2, flipMask_ofFn, Bool.false_or, Bool.false_or]
  -- the state after loading
  set ψ1 := loadX w x *ᵥ ψ with hψ1
  have P1 : Pinned (fun z => off Q lam M qlen a B j ≤ z.val) (flipMask w x) ψ1 :=
    (hψ.loadX w x).mono (fun _ h => h) (fun _ _ => by simp)
  -- encryption of the memory
  set ra : Fin (Q.ctLen lam (Lm Q lam M j)) ↪ Fin (Nl Q lam M qlen a B m) :=
    (Eq_ Q lam M j).outW.trans σ1 with hra
  set ψ2 := (onWires (Eq_ Q lam M j).circ σ1).unitary *ᵥ ψ1 with hψ2
  have run1 : red ra ψ2 ψ2 =
      ((Eq_ Q lam M j).channel pk).apply (red (rr Q lam M qlen a B m j hj.le) ψ ψ) := by
    have hr : ∀ i, rr Q lam M qlen a B m j hj.le i =
        σ1 ((Eq_ Q lam M j).inW (Fin.natAdd (Q.pkLen lam) i)) := by
      intro i
      refine Fin.ext ?_
      show rn Q lam M qlen a B j i = s1n Q lam M qlen a B j (eIn Q lam M j i)
      exact (place_on _ (eIn_inj Q lam M j) _ _ i).symm
    have pin : ∀ v, ψ1 v ≠ 0 → ∀ i : Fin (Eq_ Q lam M j).w,
        (∀ t, (Eq_ Q lam M j).inW (Fin.natAdd (Q.pkLen lam) t) ≠ i) →
        v (σ1 i) = padV (Eq_ Q lam M j) pk i := by
      intro v hv i hi
      have hge : off Q lam M qlen a B j ≤ (σ1 i).val := by
        rw [v1]
        unfold s1n
        rw [place_off (eIn Q lam M j) _ _ _ hi]
        omega
      have hlt : (σ1 i).val < off Q lam M qlen a B j + (Eq_ Q lam M j).w := s1p.1 i
      rw [P1 v hv _ hge]
      by_cases h : ∃ t : Fin (Q.pkLen lam), (Eq_ Q lam M j).inW (Fin.castAdd (Lm Q lam M j) t) = i
      · obtain ⟨t, rfl⟩ := h
        have : σ1 ((Eq_ Q lam M j).inW (Fin.castAdd (Lm Q lam M j) t)) =
            pkE Q lam M qlen a B m j hj t := rfl
        rw [this, fE, ← initV_other _ pk (fun _ => false) _ hi, initV_inW, Fin.append_left]
      · have : flipMask w x (σ1 i) = false := by
          rw [flip, (nE _ hlt).1, (nE _ hlt).2, Bool.or_false, Bool.or_false]
          refine flipMask_notMem _ _ _ fun hm => ?_
          obtain ⟨t, ht⟩ := List.mem_ofFn.1 hm
          exact h ⟨t, σ1.injective ht⟩
        rw [this]
        unfold padV
        rw [dif_neg h]
    have := red_run (Eq_ Q lam M j) pk σ1 (rr Q lam M qlen a B m j hj.le) hr ra (fun _ => rfl)
      ψ1 ψ1 pin pin
    rw [this, hψ1, red_loadX _ _ _ hrr]
  -- homomorphic evaluation
  set rq : Fin (Q.ctLen lam (Lm Q lam M j) + rct Q lam qlen j) ↪ Fin (Nl Q lam M qlen a B m) :=
    ⟨fun t => σ2 ((Fq Q lam M qlen a B j).inW (Fin.natAdd (Q.pkLen lam) t)), fun _ _ h =>
      Fin.natAdd_injective _ _ ((Fq Q lam M qlen a B j).inW.injective (σ2.injective h))⟩ with hrq
  have lftq : lft rq = ra := by
    refine DFunLike.ext _ _ fun t => Fin.ext ?_
    show s2n Q lam M qlen a B j (fMem Q lam M qlen a B j t) =
      s1n Q lam M qlen a B j ((Eq_ Q lam M j).outW t)
    exact place_on _ (fMem_inj Q lam M qlen a B j) _ _ t
  have rgtq : ∀ t, rgt rq t = rcW Q lam M qlen a B m j hj t := fun _ => rfl
  have off12 : ∀ z : Fin (Fq Q lam M qlen a B j).w, (∀ t, fMem Q lam M qlen a B j t ≠ z) →
      ∀ i, σ1 i ≠ σ2 z := by
    intro z hz i h
    have h1 : (σ1 i).val < off Q lam M qlen a B j + (Eq_ Q lam M j).w := s1p.1 i
    have h2 : (σ2 z).val = off Q lam M qlen a B j + (Eq_ Q lam M j).w + z.val := by
      rw [v2]
      unfold s2n
      exact place_off _ _ _ _ hz
    rw [h] at h1
    omega
  have P2 : Pinned (fun z => off Q lam M qlen a B j ≤ z.val ∧ ∀ i, σ1 i ≠ z) (flipMask w x) ψ2 :=
    (P1.mono (fun _ h => h.1) (fun _ _ => rfl)).onWires _ σ1 (fun _ h i => h.2 i)
  have notMem : ∀ (z : Fin (Fq Q lam M qlen a B j).w) (t), z = (Fq Q lam M qlen a B j).inW
      (Fin.natAdd (Q.pkLen lam) (Fin.natAdd (Q.ctLen lam (Lm Q lam M j)) t)) →
      ∀ u, fMem Q lam M qlen a B j u ≠ z := by
    intro z t hz u h
    rw [hz] at h
    have : Q.pkLen lam + u.val = Q.pkLen lam + (Q.ctLen lam (Lm Q lam M j) + t.val) :=
      congrArg Fin.val ((Fq Q lam M qlen a B j).inW.injective h)
    have := u.2
    omega
  have pinq : ∀ v, ψ2 v ≠ 0 → v ∘ rgt rq = d := by
    intro v hv
    funext t
    have hz := notMem _ t rfl
    have hge : off Q lam M qlen a B j ≤ (rcW Q lam M qlen a B m j hj t).val := by
      rw [rcW_val]
      omega
    have := P2 v hv (rcW Q lam M qlen a B m j hj t) ⟨hge, off12 _ hz⟩
    show v (rgt rq t) = d t
    rw [rgtq, this, fR]
  have hq : red rq ψ2 ψ2 = tm (((Eq_ Q lam M j).channel pk).apply
      (red (rr Q lam M qlen a B m j hj.le) ψ ψ)) (basisDensity d) := by
    rw [red_pinned rq d ψ2 ψ2 pinq pinq, lftq, run1]
  set ψ3 := (onWires (Fq Q lam M qlen a B j).circ σ2).unitary *ᵥ ψ2 with hψ3
  have run2 : red (oW Q lam M qlen a B m j hj) ψ3 ψ3 =
      ((Fq Q lam M qlen a B j).channel pk).apply (red rq ψ2 ψ2) := by
    have pin : ∀ v, ψ2 v ≠ 0 → ∀ z : Fin (Fq Q lam M qlen a B j).w,
        (∀ t, (Fq Q lam M qlen a B j).inW (Fin.natAdd (Q.pkLen lam) t) ≠ z) →
        v (σ2 z) = padV (Fq Q lam M qlen a B j) pk z := by
      intro v hv z hz
      have hm : ∀ t, fMem Q lam M qlen a B j t ≠ z := fun t => hz _
      have h2 : (σ2 z).val = off Q lam M qlen a B j + (Eq_ Q lam M j).w + z.val := by
        rw [v2]
        unfold s2n
        exact place_off _ _ _ _ hm
      rw [P2 v hv (σ2 z) ⟨by omega, off12 _ hm⟩]
      by_cases h : ∃ t : Fin (Q.pkLen lam), (Fq Q lam M qlen a B j).inW
          (Fin.castAdd (Q.ctLen lam (Lm Q lam M j) + rct Q lam qlen j) t) = z
      · obtain ⟨t, rfl⟩ := h
        have : σ2 ((Fq Q lam M qlen a B j).inW
            (Fin.castAdd (Q.ctLen lam (Lm Q lam M j) + rct Q lam qlen j) t)) =
            pkF Q lam M qlen a B m j hj t := rfl
        rw [this, fF, ← initV_other _ pk (fun _ => false) _ hz]
        exact ((initV_inW _ _ _ _).trans (Fin.append_left _ _ _)).symm
      · have : flipMask w x (σ2 z) = false := by
          have h1 : flipMask (List.ofFn (pkE Q lam M qlen a B m j hj)) (toBits pk) (σ2 z) =
              false := by
            refine flipMask_notMem _ _ _ fun hm' => ?_
            obtain ⟨t, ht⟩ := List.mem_ofFn.1 hm'
            exact off12 z hm _ ht
          have h3 : flipMask (List.ofFn (pkF Q lam M qlen a B m j hj)) (toBits pk) (σ2 z) =
              false := by
            refine flipMask_notMem _ _ _ fun hm' => ?_
            obtain ⟨t, ht⟩ := List.mem_ofFn.1 hm'
            exact h ⟨t, σ2.injective ht⟩
          have h4 : flipMask (List.ofFn (rcW Q lam M qlen a B m j hj)) (toBits d) (σ2 z) =
              false := by
            refine flipMask_notMem _ _ _ fun hm' => ?_
            obtain ⟨t, ht⟩ := List.mem_ofFn.1 hm'
            exact hz _ (σ2.injective ht)
          rw [flip, h1, h3, h4]
          rfl
        rw [this]
        unfold padV
        split
        · rename_i he
          obtain ⟨t, ht⟩ := he
          exact absurd ⟨t, ht⟩ h
        · rfl
    exact red_run (Fq Q lam M qlen a B j) pk σ2 rq (fun _ => rfl) (oW Q lam M qlen a B m j hj)
      (fun _ => rfl) ψ2 ψ2 pin pin
  have hU : (stepL Q lam M qlen a B m j hj).circ.unitary *ᵥ ψ1 = ψ3 := by
    have : (stepL Q lam M qlen a B m j hj).circ.unitary =
        (onWires (Fq Q lam M qlen a B j).circ σ2).unitary *
          (onWires (Eq_ Q lam M j).circ σ1).unitary := unitary_append _ _
    rw [this, hψ3, hψ2]
    exact (Matrix.mulVec_mulVec _ _ _).symm
  have hψ' : ψ' = outcomeProj (ansW (oW Q lam M qlen a B m j hj)) (toBits c) *ᵥ ψ3 := by
    show outcomeProj _ _ *ᵥ ((stepL Q lam M qlen a B m j hj).circ.unitary *ᵥ ψ1) = _
    rw [hU]
    rfl
  constructor
  · have hr' : rr Q lam M qlen a B m (j + 1) hj = lft (oW Q lam M qlen a B m j hj) := by
      refine DFunLike.ext _ _ fun i => Fin.ext ?_
      rfl
    rw [hψ', hr']
    refine (red_outcome (oW Q lam M qlen a B m j hj) c ψ3 ψ3).trans ?_
    rw [run2]
    exact congrArg (fun X => blk (((Fq Q lam M qlen a B j).channel pk).apply X) c) hq
  · have hle : off Q lam M qlen a B j ≤ off Q lam M qlen a B (j + 1) :=
      off_mono Q lam M qlen a B (Nat.le_succ j)
    have Q1 : Pinned (fun z => off Q lam M qlen a B (j + 1) ≤ z.val) (fun _ => false) ψ1 := by
      refine P1.mono (fun z h => le_trans hle h) (fun z h => ?_)
      exact flipMask_notMem _ _ _ fun hm => by
        have := (mem_inW Q lam M qlen a B m j hj _ hm).2
        omega
    have Q2 := Q1.onWires (Eq_ Q lam M j).circ σ1 (fun z hz i h => by
      have h1 : (σ1 i).val < off Q lam M qlen a B j + (Eq_ Q lam M j).w := s1p.1 i
      rw [h] at h1
      rw [off_succ] at hz
      omega)
    have Q3 := Q2.onWires (Fq Q lam M qlen a B j).circ σ2 (fun z hz i h => by
      have h1 : (σ2 i).val < off Q lam M qlen a B (j + 1) := s2p.1 i
      rw [h] at h1
      omega)
    rw [hψ']
    exact Q3.outcome _ _

end Wires

end Layout

end TightPQRepetition.Main.Dev.L35Q
end

section
set_option autoImplicit false

/-! Lemma 3.5, quantum single copy: the prover on `V̂` and the round-by-round hybrid. -/

namespace TightPQRepetition.Main.Dev.L35Q

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Prob
  TightPQRepetition.Main.Dev.Rev TightPQRepetition.Main.Dev.Circ
  TightPQRepetition.Main.Dev.C541
open scoped Kronecker ComplexOrder MatrixOrder

/-! ## Small facts -/

lemma toBits_ofBits (n : ℕ) (b : Bits) (h : b.length = n) : toBits (ofBits n b) = b := by
  refine List.ext_getElem (by simp [toBits, h]) fun i h1 h2 => ?_
  simp only [toBits, List.getElem_ofFn, ofBits]
  exact List.getD_eq_getElem _ _ h2

lemma toBits_append' {a b : ℕ} (x : Qubits a) (y : Qubits b) :
    toBits (Fin.append x y) = toBits x ++ toBits y := List.ofFn_fin_append x y

lemma toBits_e0 : toBits (e0 : Qubits 0) = [] := by simp [toBits]

/-- `A ↦ A ⊗ B`. -/
def tmLL {a b : ℕ} (B : Matrix (Qubits b) (Qubits b) ℂ) :
    Matrix (Qubits a) (Qubits a) ℂ →ₗ[ℂ] Matrix (Qubits (a + b)) (Qubits (a + b)) ℂ where
  toFun A := tm A B
  map_add' X Y := by ext u v; simp [tm, add_mul]
  map_smul' c X := by ext u v; simp [tm, mul_assoc]

lemma red_lift {k N : ℕ} (r : Fin k ↪ Fin N) (φ : Qubits k → ℂ) :
    red r (lift r (fun _ => false) φ) (lift r (fun _ => false) φ) = vecMulVec φ (star φ) := by
  ext y y'
  have h : ∀ (z : Qubits k) (g : Compl r → Bool), lift r (fun _ => false) φ (glue r z g) =
      if g = fun _ => false then φ z else 0 := by
    intro z g
    unfold lift
    have e : (∀ a, a ∉ Set.range r → glue r z g a = false) ↔ g = fun _ => false := by
      constructor
      · intro H
        funext a
        have := H a.1 a.2
        rwa [glue_off r z g a.1 a.2] at this
      · intro H a ha
        rw [glue_off r z g a ha, H]
    have e2 : glue r z g ∘ r = z := glue_comp _ _ _
    rw [e2]
    exact if_congr e rfl rfl
  rw [red_apply_sum, Finset.sum_eq_single (fun _ => false)]
  · rw [h, h, if_pos rfl, if_pos rfl]
    rfl
  · intro g _ hg
    rw [h, if_neg hg, zero_mul]
  · simp

lemma nsq_lift {k N : ℕ} (r : Fin k ↪ Fin N) (φ : Qubits k → ℂ) :
    nsq (lift r (fun _ => false) φ) = nsq φ := by
  have h := congrArg (fun t => t ^ 2) (norm_lift r (fun _ => false) φ)
  simp only [norm_sq_eq_nsq] at h
  exact h

lemma pinned_lift {k N : ℕ} (r : Fin k ↪ Fin N) (φ : Qubits k → ℂ) (S : Fin N → Prop)
    (h : ∀ a, S a → a ∉ Set.range r) :
    Pinned S (fun _ => false) (lift r (fun _ => false) φ) := by
  intro v hv a ha
  unfold lift at hv
  split at hv
  · rename_i H
    exact H a (h a ha)
  · exact absurd rfl hv

lemma ev_smul {α : Type} [Fintype α] [DecidableEq α] (O X : Matrix α α ℂ) (c : ℝ) :
    ev O ((c : ℂ) • X) = c * ev O X := by
  unfold ev
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

lemma avgCoins_sum {ι : Type} (c : ℕ) (s : Finset ι) (f : ι → Bits → ℝ) :
    avgCoins c (fun r => ∑ i ∈ s, f i r) = ∑ i ∈ s, avgCoins c (f i) := by
  unfold avgCoins
  rw [Finset.sum_comm, Finset.mul_sum]

lemma avgCoins_le_avgCoins (c : ℕ) {f g : Bits → ℝ} (h : ∀ r : Bits, r.length = c → f r ≤ g r) :
    avgCoins c f ≤ avgCoins c g := by
  unfold avgCoins
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => h _ (toBits_length r))
    (by positivity)

section Sem

variable (Q : QFHE) (V : Verifier) (P : ℕ → Strategy) (a : ℕ → ℕ → ℕ) (lam : ℕ)
  (D : (j : ℕ) → StepData V P a lam j)

/-- The round algorithms. -/
noncomputable abbrev Bd (j : ℕ) : QAlg 0 (Ml V P lam + V.qLen lam j)
    (Ml V P lam + (a lam j + 0)) := (D j).B

noncomputable abbrev mm : ℕ := V.rounds lam

noncomputable abbrev NN : ℕ :=
  Nl Q lam (Ml V P lam) (V.qLen lam) (a lam) (Bd V P a lam D) (mm V lam)

/-- The tape written into the history slots. -/
noncomputable def kap (u : Bits) (hist : List (Bits × Bits)) : Qubits (Hl V P lam) :=
  ofBits (Hl V P lam) (u ++ (padTo (qOff V lam (V.rounds lam)) (hist.map Prod.fst).flatten ++
    (hist.map Prod.snd).flatten))

noncomputable def Phi0 : Qubits (Ml V P lam) → ℂ :=
  fun m => ∑ u : Qubits (P lam).tape, (((Real.sqrt 2) ^ (P lam).tape : ℝ) : ℂ)⁻¹ *
    (if sndBits m = kap V P lam (toBits u) [] then (P lam).init.ofLp (fstBits m) else 0)

noncomputable def psi0 : Qubits (NN Q V P a lam D) → ℂ :=
  lift (rr Q lam (Ml V P lam) (V.qLen lam) (a lam) (Bd V P a lam D) (mm V lam) 0 (Nat.zero_le _))
    (fun _ => false) (Phi0 V P lam)

noncomputable def stepsL : List (RoundStep (NN Q V P a lam D)) :=
  List.ofFn fun j : Fin (mm V lam) =>
    stepL Q lam (Ml V P lam) (V.qLen lam) (a lam) (Bd V P a lam D) (mm V lam) j.val j.2

/-- The message loaded into the core in round `j`, from the message of `V̂`. -/
noncomputable def toC (j : ℕ) (hq : Bits) : Bits :=
  ((unpack hq).getD 0 [] ++ (unpack hq).getD 0 [] ++ (unpack hq).getD 1 [] ++
    (unpack hq).getD 2 []).take (2 * Q.pkLen lam + rct Q lam (V.qLen lam) j)

noncomputable def phat : Strategy where
  n := NN Q V P a lam D
  init := WithLp.toLp 2 (psi0 Q V P a lam D)
  steps := stepsL Q V P a lam D
  tape := 0
  toCore j v := if j < V.rounds lam then toC Q V lam j ((unpack v).getD (2 * j + 1) []) else []
  toVerifier j v :=
    if j < V.rounds lam then ((unpack v).getD (2 * j + 2) []).take (Q.evLen lam (a lam j))
    else []

lemma stepAt_phat (j : ℕ) (hj : j < mm V lam) :
    (phat Q V P a lam D).stepAt j =
      stepL Q lam (Ml V P lam) (V.qLen lam) (a lam) (Bd V P a lam D) (mm V lam) j hj := by
  show (stepsL Q V P a lam D).getD j default = _
  unfold stepsL
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_ofFn]

lemma outLen_phat (j : ℕ) (hj : j < mm V lam) :
    (phat Q V P a lam D).outLen j = Q.evLen lam (a lam j) := by
  unfold Strategy.outLen
  rw [stepAt_phat Q V P a lam D j hj]
  show (ansW _).length = _
  unfold ansW
  rw [List.length_ofFn]

/-! ### The recursion on the real side -/

/-- The verdict from the plaintext answers. -/
def vdf (rq : Bits) (h : List Bits) : Bool :=
  V.verdict lam rq ((List.range h.length).map fun i =>
    (V.query lam rq i (h.take i), h.getD i []))

noncomputable def nextK (j : ℕ) (hj : j < mm V lam) (rq b : Bits) (h : List Bits) (skp : Bits)
    (ψ : Qubits (NN Q V P a lam D) → ℂ) (c : Qubits (Q.evLen lam (a lam j))) :
    Qubits (NN Q V P a lam D) → ℂ :=
  let s := stepL Q lam (Ml V P lam) (V.qLen lam) (a lam) (Bd V P a lam D) (mm V lam) j hj
  outcomeProj s.outW (toBits c) *ᵥ (s.circ.unitary *ᵥ
    (loadX s.inW (toC Q V lam j
      (hatMessage Q.toEncScheme V lam j b (V.query lam rq j h) skp)) *ᵥ ψ))

noncomputable def RV (rq : Bits) : ℕ → ℕ → (Qubits (NN Q V P a lam D) → ℂ) → List Bits →
    Bits → ℝ
  | 0, _, ψ, h, _ => (if vdf V lam rq h then 1 else 0) * nsq ψ
  | k + 1, j, ψ, h, skp =>
    if hj : j < mm V lam then
      avgCoins (blockLen Q.toEncScheme V lam j) fun b =>
        ∑ c : Qubits (Q.evLen lam (a lam j)),
          RV rq k (j + 1) (nextK Q V P a lam D j hj rq b h skp ψ c)
            (h ++ [Q.dec lam (Q.gen lam (genPart Q.toEncScheme lam b)).2 (toBits c)])
            (Q.gen lam (genPart Q.toEncScheme lam b)).2
    else 0

/-- The length of the blocks of rounds `j, …, j + k - 1`. -/
def rem (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => rem j k + blockLen Q.toEncScheme V lam (j + k)

lemma rem_succ (j k : ℕ) :
    rem Q V lam j (k + 1) = blockLen Q.toEncScheme V lam j + rem Q V lam (j + 1) k := by
  induction k with
  | zero => simp [rem]
  | succ k ih =>
    rw [rem, ih, rem]
    have : j + (k + 1) = j + 1 + k := by omega
    rw [this]
    omega

lemma rem_zero (k : ℕ) : rem Q V lam 0 k = blocksBefore Q.toEncScheme V lam k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rem, ih, Nat.zero_add]
    unfold blocksBefore
    rw [List.range_succ, List.map_append, List.sum_append]
    simp

lemma blocksBefore_succ (j : ℕ) : blocksBefore Q.toEncScheme V lam (j + 1) =
    blocksBefore Q.toEncScheme V lam j + blockLen Q.toEncScheme V lam j := by
  unfold blocksBefore
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

lemma blockAt_here (j : ℕ) (pre b rest : Bits)
    (h1 : pre.length = blocksBefore Q.toEncScheme V lam j)
    (h2 : b.length = blockLen Q.toEncScheme V lam j) :
    blockAt Q.toEncScheme V lam j (pre ++ b ++ rest) = b := by
  unfold blockAt
  rw [List.append_assoc, List.drop_left' h1, List.take_left' h2]

/-- The verifier `V̂` on coins `rq ++ blocks`. -/
lemma hat_query (j : ℕ) (rq pre b rest : Bits) (as : List Bits)
    (hrq : rq.length = V.coins lam)
    (h1 : pre.length = blocksBefore Q.toEncScheme V lam j)
    (h2 : b.length = blockLen Q.toEncScheme V lam j) (skp : Bits)
    (hs : j ≠ 0 → (hatKeys Q.toEncScheme V lam (rq ++ (pre ++ b ++ rest)) (j - 1)).2 = skp)
    (h : List Bits)
    (hp : plainAnswers Q.toEncScheme V lam (rq ++ (pre ++ b ++ rest)) as = h) :
    (hatV Q.toEncScheme V).query lam (rq ++ (pre ++ b ++ rest)) j as =
      hatMessage Q.toEncScheme V lam j b (V.query lam rq j h) skp := by
  show hatMessage _ _ _ _ _ _ _ = _
  have e1 : hatBlocks V lam (rq ++ (pre ++ b ++ rest)) = pre ++ b ++ rest := by
    unfold hatBlocks
    exact List.drop_left' hrq
  have e2 : hatQueryCoins V lam (rq ++ (pre ++ b ++ rest)) = rq := by
    unfold hatQueryCoins
    exact List.take_left' hrq
  rw [e1, e2, hp, blockAt_here Q V lam j pre b rest h1 h2]
  by_cases h0 : j = 0
  · unfold hatMessage
    simp only [if_pos h0]
  · rw [hs h0]

lemma length_flattenPairs' (l : List (Bits × Bits)) (j : ℕ) (h : l.length = j) :
    (flattenPairs l).length = 2 * j := by rw [length_flattenPairs, h]

lemma getD_view (u q : Bits) (hist : List (Bits × Bits)) (j : ℕ) (h : hist.length = j) :
    (unpack (TightPQRepetition.Main.pack (controllerView u hist ++ [q]))).getD (2 * j + 1) [] =
      q := by
  rw [L37.unpack_pack]
  have : (controllerView u hist).length = 2 * j + 1 := by
    unfold controllerView
    rw [List.length_cons, length_flattenPairs' hist j h]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), this]
  simp

lemma getD_view' (u q c : Bits) (hist : List (Bits × Bits)) (j : ℕ) (h : hist.length = j) :
    (unpack (TightPQRepetition.Main.pack (controllerView u (hist ++ [(q, c)])))).getD
      (2 * j + 2) [] = c := by
  rw [L37.unpack_pack]
  have e : controllerView u (hist ++ [(q, c)]) = controllerView u hist ++ [q, c] := by
    simp [controllerView, flattenPairs]
  have : (controllerView u hist).length = 2 * j + 1 := by
    unfold controllerView
    rw [List.length_cons, length_flattenPairs' hist j h]
  rw [e, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), this]
  have : 2 * j + 2 - (2 * j + 1) = 1 := by omega
  rw [this]
  rfl

/-- The leaf function of the runs against `V̂`. -/
noncomputable def leafH (r : Bits) (st : RunState (NN Q V P a lam D)) : ℝ :=
  open Classical in
  if (hatV Q.toEncScheme V).verdict lam r (transcriptOf st) = true then ‖st.ket‖ ^ 2 else 0

lemma leaf_eq (rq blocks : Bits) (hrq : rq.length = V.coins lam)
    (st : RunState (NN Q V P a lam D)) (hl : st.hist.length = st.answers.length) :
    leafH Q V P a lam D (rq ++ blocks) st =
      (if vdf V lam rq (plainAnswers Q.toEncScheme V lam (rq ++ blocks) st.answers) then 1 else 0)
        * nsq st.ket.ofLp := by
  have e1 : (transcriptOf st).map Prod.snd = st.answers := by
    unfold transcriptOf
    rw [List.map_snd_zip]
    simp [hl]
  have e2 : (transcriptOf st).length = st.answers.length := by
    unfold transcriptOf
    simp [hl]
  have e3 : hatQueryCoins V lam (rq ++ blocks) = rq := by
    unfold hatQueryCoins
    exact List.take_left' hrq
  have e4 : (plainAnswers Q.toEncScheme V lam (rq ++ blocks) st.answers).length =
      st.answers.length := by
    unfold plainAnswers
    simp
  have e5 : (hatV Q.toEncScheme V).verdict lam (rq ++ blocks) (transcriptOf st) =
      vdf V lam rq (plainAnswers Q.toEncScheme V lam (rq ++ blocks) st.answers) := by
    unfold vdf
    rw [e4]
    show V.verdict _ _ _ = _
    rw [e1, e2, e3]
  unfold leafH
  rw [e5, norm_sq_eq_nsq]
  split_ifs <;> simp

/-- The runs against `V̂`, averaged over the blocks, are given by `RV`. -/
theorem hat_runs (rq : Bits) (hrq : rq.length = V.coins lam) :
    ∀ (k j : ℕ), j + k = mm V lam → ∀ (pre : Bits) (st : RunState (NN Q V P a lam D))
      (h : List Bits) (skp : Bits), pre.length = blocksBefore Q.toEncScheme V lam j →
      st.hist.length = j → st.answers.length = j →
      (∀ rest, plainAnswers Q.toEncScheme V lam (rq ++ (pre ++ rest)) st.answers = h) →
      (j ≠ 0 → ∀ rest, (hatKeys Q.toEncScheme V lam (rq ++ (pre ++ rest)) (j - 1)).2 = skp) →
      avgCoins (rem Q V lam j k) (fun rest =>
        tree (phat Q V P a lam D) ((hatV Q.toEncScheme V).query lam (rq ++ (pre ++ rest))) [] k st
          (leafH Q V P a lam D (rq ++ (pre ++ rest)))) =
      RV Q V P a lam D rq k j st.ket.ofLp h skp := by
  intro k
  induction k with
  | zero =>
    intro j _ pre st h skp _ h2 h3 h4 _
    have : ∀ rest, tree (phat Q V P a lam D)
        ((hatV Q.toEncScheme V).query lam (rq ++ (pre ++ rest))) [] 0 st
        (leafH Q V P a lam D (rq ++ (pre ++ rest))) =
        (if vdf V lam rq h then 1 else 0) * nsq st.ket.ofLp := by
      intro rest
      show leafH Q V P a lam D (rq ++ (pre ++ rest)) st = _
      rw [leaf_eq Q V P a lam D rq (pre ++ rest) hrq st (h2.trans h3.symm), h4]
    simp only [this]
    exact Dev.C541.avgCoins_const _ _
  | succ k ih =>
    intro j hjk pre st h skp h1 h2 h3 h4 h5
    have hj : j < mm V lam := by omega
    rw [rem_succ, avgCoins_append, RV, dif_pos hj]
    refine avgCoins_congr _ fun b hb => ?_
    set sk' := (Q.gen lam (genPart Q.toEncScheme lam b)).2 with hsk'
    -- one round of the run
    have step : ∀ (rest : Bits) (c : Qubits (Q.evLen lam (a lam j))),
        (phat Q V P a lam D).runStep ((hatV Q.toEncScheme V).query lam (rq ++ (pre ++ (b ++ rest))))
          [] st (toBits c) =
        { ket := WithLp.toLp 2 (nextK Q V P a lam D j hj rq b h skp st.ket.ofLp c)
          hist := st.hist ++ [(hatMessage Q.toEncScheme V lam j b (V.query lam rq j h) skp,
            toBits c)]
          answers := st.answers ++ [toBits c] } := by
      intro rest c
      have hq : (hatV Q.toEncScheme V).query lam (rq ++ (pre ++ (b ++ rest))) j st.answers =
          hatMessage Q.toEncScheme V lam j b (V.query lam rq j h) skp := by
        have := hat_query Q V lam j rq pre b rest st.answers hrq h1 hb skp
          (fun h0 => by rw [List.append_assoc]; exact h5 h0 _) h
          (by rw [List.append_assoc]; exact h4 _)
        rwa [List.append_assoc] at this
      unfold Strategy.runStep
      simp only [h2, hq]
      have eC : (phat Q V P a lam D).toCore j (TightPQRepetition.Main.pack (controllerView [] st.hist ++
          [hatMessage Q.toEncScheme V lam j b (V.query lam rq j h) skp])) =
          toC Q V lam j (hatMessage Q.toEncScheme V lam j b (V.query lam rq j h) skp) := by
        show (if j < V.rounds lam then _ else _) = _
        rw [if_pos hj, getD_view _ _ _ _ h2]
      have eV : (phat Q V P a lam D).toVerifier j (TightPQRepetition.Main.pack (controllerView []
          (st.hist ++ [(hatMessage Q.toEncScheme V lam j b (V.query lam rq j h) skp, toBits c)])))
          = toBits c := by
        show (if j < V.rounds lam then _ else _) = _
        rw [if_pos hj, getD_view' _ _ _ _ _ h2]
        exact List.take_of_length_le (by simp [toBits])
      rw [eC, eV, stepAt_phat Q V P a lam D j hj]
      congr 1
      unfold nextK RoundStep.op act
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rfl
    have hlen : (phat Q V P a lam D).outLen st.hist.length = Q.evLen lam (a lam j) := by
      rw [h2, outLen_phat Q V P a lam D j hj]
    have unfoldT : ∀ rest : Bits, tree (phat Q V P a lam D)
        ((hatV Q.toEncScheme V).query lam (rq ++ (pre ++ (b ++ rest)))) [] (k + 1) st
          (leafH Q V P a lam D (rq ++ (pre ++ (b ++ rest)))) =
        ∑ c : Qubits (Q.evLen lam (a lam j)), tree (phat Q V P a lam D)
          ((hatV Q.toEncScheme V).query lam (rq ++ ((pre ++ b) ++ rest))) [] k
          { ket := WithLp.toLp 2 (nextK Q V P a lam D j hj rq b h skp st.ket.ofLp c)
            hist := st.hist ++ [(hatMessage Q.toEncScheme V lam j b (V.query lam rq j h) skp,
              toBits c)]
            answers := st.answers ++ [toBits c] }
          (leafH Q V P a lam D (rq ++ ((pre ++ b) ++ rest))) := by
      intro rest
      refine (sum_toBits_congr hlen (fun x => tree (phat Q V P a lam D)
        ((hatV Q.toEncScheme V).query lam (rq ++ (pre ++ (b ++ rest)))) [] k
        ((phat Q V P a lam D).runStep ((hatV Q.toEncScheme V).query lam
          (rq ++ (pre ++ (b ++ rest)))) [] st x)
        (leafH Q V P a lam D (rq ++ (pre ++ (b ++ rest)))))).trans
        (Finset.sum_congr rfl fun c _ => ?_)
      rw [step, List.append_assoc pre b rest]
    simp only [unfoldT]
    rw [avgCoins_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hpre : (pre ++ b).length = blocksBefore Q.toEncScheme V lam (j + 1) := by
      rw [List.length_append, h1, hb, blocksBefore_succ]
    have hkey : ∀ rest, (hatKeys Q.toEncScheme V lam (rq ++ (pre ++ b ++ rest)) j).2 = sk' := by
      intro rest
      unfold hatKeys
      have e1 : hatBlocks V lam (rq ++ (pre ++ b ++ rest)) = pre ++ b ++ rest := by
        unfold hatBlocks
        exact List.drop_left' hrq
      rw [e1, blockAt_here Q V lam j pre b rest h1 hb]
    refine ih (j + 1) (by omega) (pre ++ b) _ _ sk' hpre (by simp [h2]) (by simp [h3]) ?_ ?_
    · intro rest
      show plainAnswers Q.toEncScheme V lam (rq ++ (pre ++ b ++ rest)) (st.answers ++ [toBits c]) = _
      have old : plainAnswers Q.toEncScheme V lam (rq ++ (pre ++ b ++ rest)) st.answers = h := by
        rw [List.append_assoc]; exact h4 _
      unfold plainAnswers at old ⊢
      rw [List.zipIdx_append, List.map_append, old]
      simp only [List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, Nat.zero_add, h3]
      rw [hkey]
    · intro _ rest
      rw [Nat.add_sub_cancel]
      exact hkey rest

/-! ### The hybrid -/

noncomputable def dm : (j : ℕ) → Bits →
    Matrix (Qubits (Lm Q lam (Ml V P lam) j)) (Qubits (Lm Q lam (Ml V P lam) j)) ℂ →
    Matrix (Qubits (Ml V P lam)) (Qubits (Ml V P lam)) ℂ
  | 0, _, ρ => ρ
  | _ + 1, sk, ρ => (Q.decCh lam (ofBits _ sk) (Ml V P lam)).apply ρ

/-- The plaintexts of the registers besides the memory. -/
def plainv (qlen : ℕ → ℕ) : (j : ℕ) → (q : Bits) → (skp : Bits) → Qubits (lsm Q lam qlen j).sum
  | 0, q, _ => Fin.append (ofBits (qlen 0) q) e0
  | j + 1, q, skp =>
      Fin.append (ofBits (qlen (j + 1)) q) (Fin.append (ofBits (Q.skLen lam) skp) e0)

/-- Their ciphertexts. -/
def cipherv (qlen : ℕ → ℕ) (pk : Bits) : (j : ℕ) → (q skp e s : Bits) →
    Qubits (rct Q lam qlen j)
  | 0, q, _, e, _ =>
      Fin.append (ofBits (Q.ctLen lam (qlen 0))
        (Q.enc lam pk (toBits (ofBits (qlen 0) q)) e)) e0
  | j + 1, q, skp, e, s =>
      Fin.append (ofBits (Q.ctLen lam (qlen (j + 1)))
          (Q.enc lam pk (toBits (ofBits (qlen (j + 1)) q)) e))
        (Fin.append (ofBits (Q.ctLen lam (Q.skLen lam))
          (Q.enc lam pk (toBits (ofBits (Q.skLen lam) skp)) s)) e0)

noncomputable def scL (j : ℕ) : ℕ := if j = 0 then 0 else Q.encCoins lam (Q.skLen lam)

lemma comp_zero (M q0 o : ℕ) (B : QAlg 0 (M + q0) o) (ρ : Matrix (Qubits M) (Qubits M) ℂ)
    (p : Qubits (q0 + 0)) (q : Qubits q0)
    (hp : p ∘ (Fin.castAddEmb 0 : Fin q0 ↪ Fin (q0 + 0)) = q) :
    (compAlg (idAlg M) B (Fin.castAddEmb 0 : Fin q0 ↪ Fin (q0 + 0))
        ⟨fun x => x.elim0, fun x => x.elim0⟩ (qk0 _)).plainChannel.apply (tm ρ (basisDensity p)) =
      B.plainChannel.apply (tm ρ (basisDensity q)) := by
  refine (compAlg_apply _ _ _ _ _ ρ p).trans ?_
  rw [idAlg_apply, hp]

lemma comp_succ (sk L M q1 o : ℕ) (A : QAlg sk L M) (B : QAlg 0 (M + q1) o)
    (ρ : Matrix (Qubits L) (Qubits L) ℂ) (p : Qubits (q1 + (sk + 0))) (q : Qubits q1)
    (k : Qubits sk) (hp : p ∘ (Fin.castAddEmb (sk + 0) : Fin q1 ↪ Fin (q1 + (sk + 0))) = q)
    (hk : p ∘ kp1 q1 sk = k) :
    (compAlg A B (Fin.castAddEmb (sk + 0) : Fin q1 ↪ Fin (q1 + (sk + 0))) (kp1 q1 sk)
        (qk1 _ _)).plainChannel.apply (tm ρ (basisDensity p)) =
      B.plainChannel.apply (tm ((A.channel k).apply ρ) (basisDensity q)) := by
  refine (compAlg_apply _ _ _ _ _ ρ p).trans ?_
  rw [hp, hk]

lemma comp_identity (j : ℕ) (q skp : Bits)
    (ρ : Matrix (Qubits (Lm Q lam (Ml V P lam) j)) (Qubits (Lm Q lam (Ml V P lam) j)) ℂ) :
    (Calg Q lam (Ml V P lam) (V.qLen lam) (a lam) (Bd V P a lam D) j).plainChannel.apply
        (tm ρ (basisDensity (plainv Q lam (V.qLen lam) j q skp))) =
      (D j).B.plainChannel.apply
        (tm (dm Q V P lam j skp ρ) (basisDensity (ofBits (V.qLen lam j) q))) := by
  cases j with
  | zero =>
    exact comp_zero (Ml V P lam) (V.qLen lam 0) _ (D 0).B ρ _ _
      (funext fun i => Fin.append_left _ _ i)
  | succ j =>
    refine comp_succ (Q.skLen lam) (Q.evLen lam (Ml V P lam)) (Ml V P lam) (V.qLen lam (j + 1)) _
      (Q.decQ lam (Ml V P lam)) (D (j + 1)).B ρ _ _ _ (funext fun i => Fin.append_left _ _ i)
      (funext fun i => ?_)
    show Fin.append (ofBits (V.qLen lam (j + 1)) q) (Fin.append (ofBits (Q.skLen lam) skp) e0)
      (Fin.natAdd (V.qLen lam (j + 1)) (Fin.castAdd 0 i)) = _
    rw [Fin.append_right, Fin.append_left]

variable {Q V P a lam}

/-- Averaging the ciphertexts of the registers besides the memory gives the encryption channel. -/
lemma avg_cipher (hQ : Q.IsValid) (pk : Qubits (Q.pkLen lam)) (qlen : ℕ → ℕ) (j : ℕ)
    (q skp : Bits) (G : Matrix (Qubits (rct Q lam qlen j))
      (Qubits (rct Q lam qlen j)) ℂ →ₗ[ℂ] ℂ) :
    avgCoins (Q.encCoins lam (qlen j)) (fun e => avgCoins (scL Q lam j) fun s =>
        (G (basisDensity (cipherv Q lam qlen (toBits pk) j q skp e s))).re) =
      (G ((Kraus.parUp (Q.ctLen lam) (Q.encCh lam pk) (lsm Q lam qlen j)).apply
        (basisDensity (plainv Q lam qlen j q skp)))).re := by
  have one : ∀ (n : ℕ) (m : Qubits n),
      (Q.encCh lam pk n).apply (basisDensity m) = avgM (Q.encCoins lam n) (fun r =>
        basisDensity (ofBits (Q.ctLen lam n) (Q.enc lam (toBits pk) (toBits m) r))) :=
    fun n m => hQ.2.2.2.1.1 lam n pk m
  have unitb : (basisDensity (e0 : Qubits 0)) = (1 : Matrix (Qubits 0) (Qubits 0) ℂ) := basis_e0
  cases j with
  | zero =>
    have h0 : scL Q lam 0 = 0 := if_pos rfl
    have e1 : (Kraus.parUp (Q.ctLen lam) (Q.encCh lam pk) (lsm Q lam qlen 0)).apply
        (basisDensity (plainv Q lam qlen 0 q skp)) =
        avgM (Q.encCoins lam (qlen 0)) (fun r =>
          basisDensity (cipherv Q lam qlen (toBits pk) 0 q skp r [])) := by
      show (Kraus.par (Q.encCh lam pk (qlen 0)) Kraus.unit).apply
        (basisDensity (Fin.append (ofBits (qlen 0) q) e0)) = _
      rw [← tm_basis, par_apply, unit_apply, one, unitb]
      have := avgM_map (Q.encCoins lam (qlen 0)) (fun r =>
          basisDensity (ofBits (Q.ctLen lam (qlen 0))
            (Q.enc lam (toBits pk) (toBits (ofBits (qlen 0) q)) r)))
        (tmLL (1 : Matrix (Qubits 0) (Qubits 0) ℂ))
      refine this.trans ?_
      congr 1
      funext r
      show tm _ 1 = basisDensity (Fin.append _ e0)
      rw [← tm_basis, unitb]
    rw [e1, ← avgCoins_re]
    refine avgCoins_congr _ fun e _ => ?_
    rw [h0]
    unfold avgCoins
    simp only [pow_zero, inv_one, one_mul, Fintype.sum_unique]
    rfl
  | succ j =>
    have h0 : scL Q lam (j + 1) = Q.encCoins lam (Q.skLen lam) := if_neg (Nat.succ_ne_zero j)
    set c1 : Bits → Qubits (Q.ctLen lam (qlen (j + 1))) := fun r =>
      ofBits _ (Q.enc lam (toBits pk) (toBits (ofBits (qlen (j + 1)) q)) r) with hc1
    set c2 : Bits → Qubits (Q.ctLen lam (Q.skLen lam)) := fun s =>
      ofBits _ (Q.enc lam (toBits pk) (toBits (ofBits (Q.skLen lam) skp)) s) with hc2
    have ec : ∀ e s, basisDensity (cipherv Q lam qlen (toBits pk) (j + 1) q skp e s) =
        tm (basisDensity (c1 e)) (tm (basisDensity (c2 s)) 1) := by
      intro e s
      show basisDensity (Fin.append (c1 e) (Fin.append (c2 s) e0)) = _
      rw [← tm_basis, ← tm_basis, unitb]
      exact rfl
    have e1 : (Kraus.parUp (Q.ctLen lam) (Q.encCh lam pk) (lsm Q lam qlen (j + 1))).apply
        (basisDensity (plainv Q lam qlen (j + 1) q skp)) =
        tm (avgM (Q.encCoins lam (qlen (j + 1))) fun r => basisDensity (c1 r))
          (tm (avgM (Q.encCoins lam (Q.skLen lam)) fun s => basisDensity (c2 s)) 1) := by
      show (Kraus.par (Q.encCh lam pk (qlen (j + 1))) (Kraus.par (Q.encCh lam pk (Q.skLen lam))
        Kraus.unit)).apply (basisDensity (Fin.append (ofBits (qlen (j + 1)) q)
          (Fin.append (ofBits (Q.skLen lam) skp) e0))) = _
      rw [← tm_basis, ← tm_basis, par_apply, par_apply, unit_apply, one, one, unitb]
      exact rfl
    rw [e1]
    set S2 := avgM (Q.encCoins lam (Q.skLen lam)) (fun s => basisDensity (c2 s)) with hS2
    have outer := avgM_map (Q.encCoins lam (qlen (j + 1))) (fun r => basisDensity (c1 r))
      (tmLL (tm S2 (1 : Matrix (Qubits 0) (Qubits 0) ℂ)))
    change tm (avgM _ fun r => basisDensity (c1 r)) (tm S2 1) =
      avgM _ (fun r => tm (basisDensity (c1 r)) (tm S2 1)) at outer
    refine Eq.trans ?_ (congrArg (fun X => (G X).re) outer).symm
    refine (avgCoins_congr _ fun e _ => ?_).trans (avgCoins_re (Q.encCoins lam (qlen (j + 1)))
      (fun r => tm (basisDensity (c1 r)) (tm S2 1)) G)
    have inner := avgM_map (Q.encCoins lam (Q.skLen lam)) (fun s => basisDensity (c2 s))
      ((tmRL (basisDensity (c1 e))).comp (tmLL (1 : Matrix (Qubits 0) (Qubits 0) ℂ)))
    change tm (basisDensity (c1 e)) (tm S2 1) =
      avgM _ (fun s => tm (basisDensity (c1 e)) (tm (basisDensity (c2 s)) 1)) at inner
    refine Eq.trans ?_ (congrArg (fun X => (G X).re) inner).symm
    rw [h0]
    refine (avgCoins_congr _ fun s _ => ?_).trans (avgCoins_re (Q.encCoins lam (Q.skLen lam))
      (fun s => tm (basisDensity (c1 e)) (tm (basisDensity (c2 s)) 1)) G)
    exact congrArg (fun X => (G X).re) (ec e s)

end Sem

end TightPQRepetition.Main.Dev.L35Q
end

section
set_option autoImplicit false

/-! Lemma 3.5, quantum single copy: the hybrid and the comparison with `P`. -/

namespace TightPQRepetition.Main.Dev.L35Q

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Prob
  TightPQRepetition.Main.Dev.Rev TightPQRepetition.Main.Dev.Circ
  TightPQRepetition.Main.Dev.C541
open scoped Kronecker ComplexOrder MatrixOrder

lemma abs_avg_sub_le (c : ℕ) (f g : Bits → ℝ) (B : ℝ)
    (h : ∀ r : Bits, r.length = c → |f r - g r| ≤ B) : |avgCoins c f - avgCoins c g| ≤ B := by
  rw [abs_sub_le_iff]
  constructor
  · have h1 : avgCoins c f ≤ avgCoins c (fun r => B + g r) :=
      avgCoins_le_avgCoins c fun r hr => by
        have := (abs_sub_le_iff.1 (h r hr)).1
        linarith
    rw [Dev.Prob.avgCoins_add, Dev.C541.avgCoins_const] at h1
    linarith
  · have h1 : avgCoins c g ≤ avgCoins c (fun r => B + f r) :=
      avgCoins_le_avgCoins c fun r hr => by
        have := (abs_sub_le_iff.1 (h r hr)).2
        linarith
    rw [Dev.Prob.avgCoins_add, Dev.C541.avgCoins_const] at h1
    linarith

section Hyb

variable {Q : QFHE} {V : Verifier} {P : ℕ → Strategy} {a : ℕ → ℕ → ℕ} {lam : ℕ}
  {D : (j : ℕ) → StepData V P a lam j}

/-- The next query, as a string of qubits. -/
noncomputable def qqv (V : Verifier) (lam : ℕ) (rq : Bits) (j : ℕ) (h : List Bits) :
    Qubits (V.qLen lam j) := ofBits (V.qLen lam j) (V.query lam rq j h)

/-- The ideal observables. -/
noncomputable def WW (D : (j : ℕ) → StepData V P a lam j) (rq : Bits) (k : ℕ) (h : List Bits) :
    Matrix (Qubits (Ml V P lam)) (Qubits (Ml V P lam)) ℂ :=
  Wm (Ml V P lam) (V.qLen lam) (a lam) (Bd V P a lam D) (qqv V lam rq) (vdf V lam rq) k h

lemma toC_eq (hQ : Q.IsValid) (qlen : ℕ → ℕ) (j : ℕ) (g q skp e s p1 p2 p3 : Bits)
    (hg : g.length = Q.genCoins lam) (hq : q.length = qlen j)
    (hs : j ≠ 0 → skp.length = Q.skLen lam)
    (e1 : p1 = (Q.gen lam g).1) (e2 : p2 = Q.enc lam (Q.gen lam g).1 q e)
    (e3 : p3 = if j = 0 then [] else Q.enc lam (Q.gen lam g).1 skp s) :
    (p1 ++ p1 ++ p2 ++ p3).take (2 * Q.pkLen lam + rct Q lam qlen j) =
      msg (ofBits (Q.pkLen lam) (Q.gen lam g).1)
        (cipherv Q lam qlen (Q.gen lam g).1 j q skp e s) := by
  have hpk : (Q.gen lam g).1.length = Q.pkLen lam := (hQ.1.2.2.2.2.1 lam g).1
  have hct : ∀ m r, (Q.enc lam (Q.gen lam g).1 m r).length = Q.ctLen lam m.length :=
    fun m r => hQ.1.2.2.2.2.2.1 lam _ m r
  have hq' : toBits (ofBits (qlen j) q) = q := toBits_ofBits _ _ hq
  have c1 : (Q.enc lam (Q.gen lam g).1 q e).length = Q.ctLen lam (qlen j) := by rw [hct, hq]
  have key : toBits (cipherv Q lam qlen (Q.gen lam g).1 j q skp e s) = p2 ++ p3 ∧
      (p2 ++ p3).length = rct Q lam qlen j := by
    cases j with
    | zero =>
      rw [if_pos rfl] at e3
      subst e2 e3
      constructor
      · show toBits (Fin.append (ofBits (Q.ctLen lam (qlen 0))
          (Q.enc lam (Q.gen lam g).1 (toBits (ofBits (qlen 0) q)) e)) e0) = _
        rw [toBits_append', toBits_e0, hq', toBits_ofBits _ _ c1]
      · rw [List.append_nil, c1]
        simp [rct, lsm]
    | succ j =>
      have hs' := hs (Nat.succ_ne_zero j)
      rw [if_neg (Nat.succ_ne_zero j)] at e3
      subst e2 e3
      have c2 : (Q.enc lam (Q.gen lam g).1 skp s).length = Q.ctLen lam (Q.skLen lam) := by
        rw [hct, hs']
      constructor
      · show toBits (Fin.append (ofBits (Q.ctLen lam (qlen (j + 1)))
            (Q.enc lam (Q.gen lam g).1 (toBits (ofBits (qlen (j + 1)) q)) e))
          (Fin.append (ofBits (Q.ctLen lam (Q.skLen lam))
            (Q.enc lam (Q.gen lam g).1 (toBits (ofBits (Q.skLen lam) skp)) s)) e0)) = _
        rw [toBits_append', toBits_append', toBits_e0, hq', toBits_ofBits _ _ hs',
          toBits_ofBits _ _ c1, toBits_ofBits _ _ c2, List.append_nil]
      · rw [List.length_append, c1, c2]
        simp [rct, lsm]
  unfold msg
  rw [toBits_ofBits _ _ hpk, key.1, e1]
  have : (Q.gen lam g).1 ++ (Q.gen lam g).1 ++ p2 ++ p3 =
      (Q.gen lam g).1 ++ (Q.gen lam g).1 ++ (p2 ++ p3) := by rw [List.append_assoc]
  rw [this]
  refine List.take_of_length_le ?_
  rw [List.length_append, List.length_append, hpk, key.2]
  omega

/-- The channel of the friendliness hypothesis in round `j`. -/
def CloseAt (D : (j : ℕ) → StepData V P a lam j) (Q : QFHE) (j : ℕ)
    (r : Qubits (Q.genCoins lam)) (μ : ℝ) : Prop :=
  DiamondClose
    ((Kraus.parDown (Q.evLen lam) (Q.decCh lam (ofBits _ (Q.gen lam (toBits r)).2))
        [Ml V P lam, a lam j]).comp
      ((Kraus.measureSecond (Q.evLen lam (Ml V P lam)) (Q.evLen lam (a lam j))).comp
        (((Q.evalQ lam (Lm Q lam (Ml V P lam) j :: lsm Q lam (V.qLen lam) j)
              [Ml V P lam, a lam j]
              (Calg Q lam (Ml V P lam) (V.qLen lam) (a lam) (Bd V P a lam D) j)).channel
            (ofBits _ (Q.gen lam (toBits r)).1)).comp
          (Kraus.parUp (Q.ctLen lam) (Q.encCh lam (ofBits _ (Q.gen lam (toBits r)).1))
            (Lm Q lam (Ml V P lam) j :: lsm Q lam (V.qLen lam) j)))))
    ((Kraus.measureSecond (Ml V P lam) (a lam j)).comp
      (Calg Q lam (Ml V P lam) (V.qLen lam) (a lam) (Bd V P a lam D) j).plainChannel) μ


noncomputable def Tl {e1 e2 M : ℕ} (K : Kraus (Qubits e1) (Qubits M))
    (W : Qubits e2 → Matrix (Qubits M) (Qubits M) ℂ) :
    Matrix (Qubits (e1 + (e2 + 0))) (Qubits (e1 + (e2 + 0))) ℂ →ₗ[ℂ] ℂ :=
  ∑ c : Qubits e2, trL (W c) ∘ₗ applyL K ∘ₗ blkL c

lemma Tl_apply {e1 e2 M : ℕ} (K : Kraus (Qubits e1) (Qubits M))
    (W : Qubits e2 → Matrix (Qubits M) (Qubits M) ℂ)
    (X : Matrix (Qubits (e1 + (e2 + 0))) (Qubits (e1 + (e2 + 0))) ℂ) :
    Tl K W X = ∑ c : Qubits e2, (W c * K.apply (blk X c)).trace := by
  unfold Tl
  rw [LinearMap.sum_apply]
  rfl

/-- Decrypting after measuring, against ideal observables. -/
lemma ev_down {e1 e2 M A : ℕ} (K1 : Kraus (Qubits e1) (Qubits M))
    (K2 : Kraus (Qubits e2) (Qubits A)) (f : Qubits e2 → Qubits A)
    (h2 : ∀ c, K2.apply (basisDensity c) = basisDensity (f c))
    (W : Qubits A → Matrix (Qubits M) (Qubits M) ℂ)
    (X : Matrix (Qubits (e1 + (e2 + 0))) (Qubits (e1 + (e2 + 0))) ℂ) :
    (bigO W * (Kraus.par K1 (Kraus.par K2 Kraus.unit)).apply
        ((Kraus.measureSecond e1 e2).apply X)).trace =
      Tl K1 (fun c => W (f c)) X := by
  rw [measure_eq_sum, apply_sum, Matrix.mul_sum, Matrix.trace_sum, Tl_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [par_apply, par_apply, unit_apply, h2, trace_bigO_tm]

/-- The round-by-round hybrid. -/
theorem hybrid (hQ : Q.IsValid)
    (hVq : ∀ r j as, (V.query lam r j as).length = V.qLen lam j) (rq : Bits) (μ : ℝ)
    (hμ : 0 ≤ μ) (hclose : ∀ j < mm V lam, ∀ r : Qubits (Q.genCoins lam), CloseAt D Q j r μ) :
    ∀ (k j : ℕ) (hjk : j + k = mm V lam) (ψ : Qubits (NN Q V P a lam D) → ℂ) (h : List Bits)
      (skp : Bits), h.length = j →
      Pinned (fun w => off Q lam (Ml V P lam) (V.qLen lam) (a lam) (Bd V P a lam D) j ≤ w.val)
        (fun _ => false) ψ →
      (j ≠ 0 → ∃ g : Bits, g.length = Q.genCoins lam ∧ skp = (Q.gen lam g).2) →
      |RV Q V P a lam D rq k j ψ h skp -
          ev (WW D rq k h) (dm Q V P lam j skp
            (red (rr Q lam (Ml V P lam) (V.qLen lam) (a lam) (Bd V P a lam D) (mm V lam) j
              (by omega)) ψ ψ))| ≤ k * μ * nsq ψ := by
  intro k
  induction k with
  | zero =>
    intro j hjk ψ h skp _ _ _
    have tr : ∀ (j : ℕ) (X : Matrix (Qubits (Lm Q lam (Ml V P lam) j))
        (Qubits (Lm Q lam (Ml V P lam) j)) ℂ), (dm Q V P lam j skp X).trace = X.trace := by
      intro j X
      cases j with
      | zero => rfl
      | succ j => exact channel_trace _ _ X
    have e : ev (WW D rq 0 h) (dm Q V P lam j skp
        (red (rr Q lam (Ml V P lam) (V.qLen lam) (a lam) (Bd V P a lam D) (mm V lam) j
          (by omega)) ψ ψ)) = RV Q V P a lam D rq 0 j ψ h skp := by
      unfold ev WW Wm
      rw [RV]
      split_ifs
      · rw [Matrix.one_mul, tr, red_trace, Complex.ofReal_re, one_mul]
      · rw [Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re, zero_mul]
    rw [e, sub_self, abs_zero]
    simp
  | succ k ih =>
    intro j hjk ψ h skp hh hψ hskp
    have hj : j < mm V lam := by omega
    subst hh
    set ρ := red (rr Q lam (Ml V P lam) (V.qLen lam) (a lam) (Bd V P a lam D) (mm V lam) h.length
      (by omega)) ψ ψ with hρ
    set q := V.query lam rq h.length h with hqdef
    have hq : q.length = V.qLen lam h.length := hVq _ _ _
    set σ := dm Q V P lam h.length skp ρ with hσ
    set W' : Qubits (a lam h.length) → Matrix (Qubits (Ml V P lam)) (Qubits (Ml V P lam)) ℂ :=
      fun c => WW D rq k (h ++ [toBits c]) with hW'
    set C := Calg Q lam (Ml V P lam) (V.qLen lam) (a lam) (Bd V P a lam D) h.length with hC
    set ρin := tm ρ (basisDensity (plainv Q lam (V.qLen lam) h.length q skp)) with hρin
    set T : ℝ := ev (bigO W') (((Kraus.measureSecond (Ml V P lam) (a lam h.length)).comp
      C.plainChannel).apply ρin) with hT
    have target : ev (WW D rq (k + 1) h) σ = T := by
      rw [hT, comp_apply]
      unfold ev WW
      congr 1
      rw [Wm_step, trace_bigO_measure]
      refine Finset.sum_congr rfl fun c _ => ?_
      have := comp_identity Q V P a lam D h.length q skp ρ
      rw [← hC, ← hρin, ← hσ] at this
      rw [this]
      rfl
    have hobs : Obs (bigO W') := bigO_obs W' fun c => Wm_obs _ _ _ _ _ _ _ _
    have hρpsd : ρ.PosSemidef := red_posSemidef _ _
    have htr : ρin.trace.re = nsq ψ := by
      rw [hρin, tm_trace, basis_trace, mul_one, hρ, red_trace, Complex.ofReal_re]
    rw [target, RV, dif_pos hj]
    have split : ∀ f : Bits → ℝ, avgCoins (blockLen Q.toEncScheme V lam h.length) f =
        avgCoins (Q.genCoins lam) (fun g => avgCoins (Q.encCoins lam (V.qLen lam h.length))
          (fun e => avgCoins (scL Q lam h.length) (fun s => f (g ++ e ++ s)))) := by
      intro f
      show avgCoins (Q.genCoins lam + Q.encCoins lam (V.qLen lam h.length) +
        scL Q lam h.length) f = _
      rw [avgCoins_append, avgCoins_append]
    rw [split, ← Dev.C541.avgCoins_const (Q.genCoins lam) T]
    refine abs_avg_sub_le _ _ _ _ fun g hg => ?_
    set r : Qubits (Q.genCoins lam) := ofBits _ g with hr
    have hrg : toBits r = g := toBits_ofBits _ _ hg
    set pk : Qubits (Q.pkLen lam) := ofBits _ (Q.gen lam g).1 with hpk
    set sk : Qubits (Q.skLen lam) := ofBits _ (Q.gen lam g).2 with hsk
    have hsklen : (Q.gen lam g).2.length = Q.skLen lam := (hQ.1.2.2.2.2.1 lam g).2
    set d : Bits → Bits → Qubits (rct Q lam (V.qLen lam) h.length) := fun e s =>
      cipherv Q lam (V.qLen lam) (Q.gen lam g).1 h.length q skp e s with hd
    set X : Bits → Bits → _ := fun e s =>
      ((Fq Q lam (Ml V P lam) (V.qLen lam) (a lam) (Bd V P a lam D) h.length).channel pk).apply
        (tm (((Eq_ Q lam (Ml V P lam) h.length).channel pk).apply ρ) (basisDensity (d e s)))
      with hX
    set f : Qubits (Q.evLen lam (a lam h.length)) → Qubits (a lam h.length) := fun c =>
      ofBits _ (Q.dec lam (toBits sk) (toBits c)) with hf
    set Y : Bits → Bits → ℝ := fun e s =>
      (Tl (Q.decCh lam sk (Ml V P lam)) (fun c => W' (f c)) (X e s)).re with hY
    have hdec : ∀ c : Qubits (Q.evLen lam (a lam h.length)),
        toBits (f c) = Q.dec lam (Q.gen lam g).2 (toBits c) := by
      intro c
      have := (hQ.2.2.2.1.2.1 lam (a lam h.length) sk c).1
      rw [hf]
      dsimp only
      rw [toBits_ofBits _ _ this, hsk, toBits_ofBits _ _ hsklen]
    -- one fixed choice of the encryption coins
    have one : ∀ e s : Bits, e.length = Q.encCoins lam (V.qLen lam h.length) →
        s.length = scL Q lam h.length →
        |(∑ c : Qubits (Q.evLen lam (a lam h.length)),
            RV Q V P a lam D rq k (h.length + 1)
              (nextK Q V P a lam D h.length hj rq (g ++ e ++ s) h skp ψ c)
              (h ++ [Q.dec lam (Q.gen lam (genPart Q.toEncScheme lam (g ++ e ++ s))).2 (toBits c)])
              (Q.gen lam (genPart Q.toEncScheme lam (g ++ e ++ s))).2) - Y e s| ≤
          k * μ * nsq ψ := by
      intro e s he hs
      have gp : genPart Q.toEncScheme lam (g ++ e ++ s) = g := by
        unfold genPart
        rw [List.append_assoc]
        exact List.take_left' hg
      have ep : encPart Q.toEncScheme V lam h.length (g ++ e ++ s) = e := by
        unfold encPart
        rw [List.append_assoc, List.drop_left' hg]
        exact List.take_left' he
      have sp : skEncPart Q.toEncScheme V lam h.length (g ++ e ++ s) = s := by
        unfold skEncPart
        exact List.drop_left' (by rw [List.length_append, hg, he])
      have hmsg : toC Q V lam h.length
          (hatMessage Q.toEncScheme V lam h.length (g ++ e ++ s) q skp) = msg pk (d e s) := by
        unfold toC hatMessage
        rw [L37.unpack_pack, gp, ep, sp]
        refine toC_eq hQ (V.qLen lam) h.length g q skp e s _ _ _ hg hq (fun h0 => ?_) rfl rfl rfl
        obtain ⟨g', _, e'⟩ := hskp h0
        rw [e']
        exact (hQ.1.2.2.2.2.1 lam g').2
      have hn : ∀ c, nextK Q V P a lam D h.length hj rq (g ++ e ++ s) h skp ψ c =
          outcomeProj (stepL Q lam (Ml V P lam) (V.qLen lam) (a lam) (Bd V P a lam D) (mm V lam)
              h.length hj).outW (toBits c) *ᵥ
            ((stepL Q lam (Ml V P lam) (V.qLen lam) (a lam) (Bd V P a lam D) (mm V lam)
              h.length hj).circ.unitary *ᵥ
              (loadX (stepL Q lam (Ml V P lam) (V.qLen lam) (a lam) (Bd V P a lam D) (mm V lam)
                h.length hj).inW (msg pk (d e s)) *ᵥ ψ)) := by
        intro c
        unfold nextK
        rw [← hqdef, hmsg]
      have rs := fun c => round_step Q lam (Ml V P lam) (V.qLen lam) (a lam) (Bd V P a lam D)
        (mm V lam) h.length hj ψ hψ pk (d e s) c
      have hsum : ∑ c : Qubits (Q.evLen lam (a lam h.length)),
          nsq (nextK Q V P a lam D h.length hj rq (g ++ e ++ s) h skp ψ c) = nsq ψ := by
        simp only [hn]
        refine (nsq_outcome _ _).trans ?_
        rw [nsq_unitary (circuit_unitary _), nsq_unitary (loadX_unitary _ _)]
      rw [gp]
      have hYs : Y e s = ∑ c : Qubits (Q.evLen lam (a lam h.length)),
          ev (WW D rq k (h ++ [Q.dec lam (Q.gen lam g).2 (toBits c)]))
            (dm Q V P lam (h.length + 1) (Q.gen lam g).2
              (red (rr Q lam (Ml V P lam) (V.qLen lam) (a lam) (Bd V P a lam D) (mm V lam)
                (h.length + 1) (by omega))
                (nextK Q V P a lam D h.length hj rq (g ++ e ++ s) h skp ψ c)
                (nextK Q V P a lam D h.length hj rq (g ++ e ++ s) h skp ψ c))) := by
        rw [hY]
        dsimp only
        refine (congrArg Complex.re (Tl_apply (Q.decCh lam sk (Ml V P lam)) (fun c => W' (f c))
          (X e s))).trans ?_
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        have e1 := (rs c).1
        rw [← hn, ← hρ] at e1
        rw [hW']
        dsimp only
        rw [hdec, e1]
        rfl
      rw [hYs, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [← hsum, Finset.mul_sum]
      refine Finset.sum_le_sum fun c _ => ?_
      refine ih (h.length + 1) (by omega) _ _ _ (by simp) ?_ (fun _ => ⟨g, hg, rfl⟩)
      rw [hn]
      exact (rs c).2
    -- averaging the ciphertexts
    have avgY : avgCoins (Q.encCoins lam (V.qLen lam h.length))
        (fun e => avgCoins (scL Q lam h.length) (fun s => Y e s)) =
        ev (bigO W') (((Kraus.parDown (Q.evLen lam) (Q.decCh lam sk)
            [Ml V P lam, a lam h.length]).comp
          ((Kraus.measureSecond (Q.evLen lam (Ml V P lam)) (Q.evLen lam (a lam h.length))).comp
            (((Q.evalQ lam (Lm Q lam (Ml V P lam) h.length :: lsm Q lam (V.qLen lam) h.length)
                  [Ml V P lam, a lam h.length] C).channel pk).comp
              (Kraus.parUp (Q.ctLen lam) (Q.encCh lam pk)
                (Lm Q lam (Ml V P lam) h.length :: lsm Q lam (V.qLen lam) h.length))))).apply
          ρin) := by
      set G : Matrix (Qubits (rct Q lam (V.qLen lam) h.length))
          (Qubits (rct Q lam (V.qLen lam) h.length)) ℂ →ₗ[ℂ] ℂ :=
        (Tl (Q.decCh lam sk (Ml V P lam)) (fun c => W' (f c))) ∘ₗ
          applyL ((Fq Q lam (Ml V P lam) (V.qLen lam) (a lam) (Bd V P a lam D) h.length).channel
            pk) ∘ₗ
          tmRL (((Eq_ Q lam (Ml V P lam) h.length).channel pk).apply ρ) with hG
      have hYG : ∀ e s, Y e s = (G (basisDensity (d e s))).re := fun _ _ => rfl
      simp only [hYG, hd]
      have hpkb : toBits pk = (Q.gen lam g).1 := toBits_ofBits _ _ (hQ.1.2.2.2.2.1 lam g).1
      have := avg_cipher hQ pk (V.qLen lam) h.length q skp G
      rw [hpkb] at this
      rw [this]
      have up : (Kraus.parUp (Q.ctLen lam) (Q.encCh lam pk)
          (Lm Q lam (Ml V P lam) h.length :: lsm Q lam (V.qLen lam) h.length)).apply ρin =
          tm (((Eq_ Q lam (Ml V P lam) h.length).channel pk).apply ρ)
            ((Kraus.parUp (Q.ctLen lam) (Q.encCh lam pk) (lsm Q lam (V.qLen lam) h.length)).apply
              (basisDensity (plainv Q lam (V.qLen lam) h.length q skp))) :=
        par_apply (Q.encCh lam pk (Lm Q lam (Ml V P lam) h.length))
          (Kraus.parUp (Q.ctLen lam) (Q.encCh lam pk) (lsm Q lam (V.qLen lam) h.length)) ρ _
      unfold ev
      erw [comp_apply, comp_apply, comp_apply, up]
      refine congrArg Complex.re ?_
      exact (ev_down (Q.decCh lam sk (Ml V P lam)) (Q.decCh lam sk (a lam h.length)) f
        (fun c => (hQ.2.2.2.1.2.1 lam (a lam h.length) sk c).2) W' _).symm
    have close : |avgCoins (Q.encCoins lam (V.qLen lam h.length))
        (fun e => avgCoins (scL Q lam h.length) (fun s => Y e s)) - T| ≤ μ * nsq ψ := by
      rw [avgY, hT, ← htr]
      have hc := hclose h.length hj r
      unfold CloseAt at hc
      rw [hrg, ← hpk, ← hsk, ← hC] at hc
      exact diamond_obs _ _ μ hc ρin (tm_posSemidef hρpsd (basis_posSemidef _)) _ hobs
    have first : |avgCoins (Q.encCoins lam (V.qLen lam h.length)) (fun e =>
        avgCoins (scL Q lam h.length) (fun s =>
          ∑ c : Qubits (Q.evLen lam (a lam h.length)),
            RV Q V P a lam D rq k (h.length + 1)
              (nextK Q V P a lam D h.length hj rq (g ++ e ++ s) h skp ψ c)
              (h ++ [Q.dec lam (Q.gen lam (genPart Q.toEncScheme lam (g ++ e ++ s))).2 (toBits c)])
              (Q.gen lam (genPart Q.toEncScheme lam (g ++ e ++ s))).2)) -
        avgCoins (Q.encCoins lam (V.qLen lam h.length))
          (fun e => avgCoins (scL Q lam h.length) (fun s => Y e s))| ≤ k * μ * nsq ψ :=
      abs_avg_sub_le _ _ _ _ fun e he => abs_avg_sub_le _ _ _ _ fun s hs => one e s he hs
    refine (abs_sub_le _ (avgCoins (Q.encCoins lam (V.qLen lam h.length))
      (fun e => avgCoins (scL Q lam h.length) (fun s => Y e s))) _).trans ?_
    refine (add_le_add first close).trans (le_of_eq ?_)
    push_cast
    ring

end Hyb

end TightPQRepetition.Main.Dev.L35Q
end

section
set_option autoImplicit false

/-! Lemma 3.5, quantum single copy: comparison of the ideal observables with the runs of `P`. -/

namespace TightPQRepetition.Main.Dev.L35Q

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Prob
  TightPQRepetition.Main.Dev.Rev TightPQRepetition.Main.Dev.Circ
  TightPQRepetition.Main.Dev.C541
open scoped Kronecker ComplexOrder MatrixOrder

/-! ## Vectors with one classical history value -/

def emb {n h : ℕ} (φ : Qubits n → ℂ) (κ : Qubits h) : Qubits (n + h) → ℂ :=
  fun m => if sndBits m = κ then φ (fstBits m) else 0

def slc {n h : ℕ} (Φ : Qubits (n + h) → ℂ) (κ : Qubits h) : Qubits n → ℂ :=
  fun z => Φ (Fin.append z κ)

lemma slc_emb {n h : ℕ} (φ : Qubits n → ℂ) (κ κ' : Qubits h) :
    slc (emb φ κ) κ' = if κ' = κ then φ else 0 := by
  funext z
  unfold slc emb
  rw [fst_append, snd_append]
  split <;> rfl

lemma nsq_slices {n h : ℕ} (Φ : Qubits (n + h) → ℂ) : nsq Φ = ∑ κ : Qubits h, nsq (slc Φ κ) := by
  unfold nsq slc
  rw [sum_append, Finset.sum_comm]

lemma nsq_zero' {n : ℕ} : nsq (0 : Qubits n → ℂ) = 0 := by simp [nsq]

lemma nsq_emb {n h : ℕ} (φ : Qubits n → ℂ) (κ : Qubits h) : nsq (emb φ κ) = nsq φ := by
  rw [nsq_slices, Finset.sum_eq_single κ]
  · rw [slc_emb, if_pos rfl]
  · intro κ' _ h'
    rw [slc_emb, if_neg h', nsq_zero']
  · simp

lemma emb_smul {n h : ℕ} (c : ℂ) (φ : Qubits n → ℂ) (κ : Qubits h) :
    emb (c • φ) κ = c • emb φ κ := by
  funext m
  show emb (c • φ) κ m = c * emb φ κ m
  unfold emb
  split_ifs
  · rfl
  · rw [mul_zero]

lemma nsq_smul {n : ℕ} (c : ℂ) (φ : Qubits n → ℂ) : nsq (c • φ) = ‖c‖ ^ 2 * nsq φ := by
  unfold nsq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]

lemma Am_slc {n h qlen : ℕ} (U : QCircuit n) (wIn : List (Fin n)) (F1 : (ℕ → Bool) → List Bool)
    (κ : Qubits h) (q : Qubits qlen) (Φ : Qubits (n + h) → ℂ) :
    Am U wIn F1 κ q Φ = U.unitary *ᵥ (loadX wIn (Xm F1 κ q) *ᵥ slc Φ κ) := rfl

lemma Psim_emb_ne {n h qlen ocl : ℕ} (U : QCircuit n) (wIn : List (Fin n)) (ow : Fin ocl ↪ Fin n)
    (sg : Fin h → Bool ⊕ (Fin qlen ⊕ Fin ocl)) (F1 : (ℕ → Bool) → List Bool) (κ κ' : Qubits h)
    (q : Qubits qlen) (c : Qubits ocl) (φ : Qubits n → ℂ) (hne : κ' ≠ κ) :
    Psim U wIn ow sg F1 κ' q c (emb φ κ) = 0 := by
  funext m
  unfold Psim
  rw [Am_slc, slc_emb, if_neg hne]
  simp [Matrix.mulVec_zero]

lemma Psim_slc {n h qlen ocl : ℕ} (U : QCircuit n) (wIn : List (Fin n)) (ow : Fin ocl ↪ Fin n)
    (sg : Fin h → Bool ⊕ (Fin qlen ⊕ Fin ocl)) (F1 : (ℕ → Bool) → List Bool) (κ : Qubits h)
    (q : Qubits qlen) (c : Qubits ocl) (Φ : Qubits (n + h) → ℂ) :
    Psim U wIn ow sg F1 κ q c Φ = Psim U wIn ow sg F1 κ q c (emb (slc Φ κ) κ) := by
  funext m
  unfold Psim
  rw [Am_slc, Am_slc U wIn F1 κ q (emb _ κ), slc_emb, if_pos rfl]

lemma Psim_emb {n h qlen ocl : ℕ} (U : QCircuit n) (wIn : List (Fin n)) (ow : Fin ocl ↪ Fin n)
    (sg : Fin h → Bool ⊕ (Fin qlen ⊕ Fin ocl)) (F1 : (ℕ → Bool) → List Bool) (κ : Qubits h)
    (q : Qubits qlen) (c : Qubits ocl) (φ : Qubits n → ℂ) :
    Psim U wIn ow sg F1 κ q c (emb φ κ) =
      emb (fun z => if z ∘ ow = c then (U.unitary *ᵥ (loadX wIn (Xm F1 κ q) *ᵥ φ)) z else 0)
        (updm sg κ q c) := by
  funext m
  unfold Psim emb
  have e : (fun z => (if sndBits (Fin.append z κ) = κ then φ (fstBits (Fin.append z κ)) else 0)) =
      φ := by
    funext z
    rw [snd_append, if_pos rfl, fst_append]
  unfold Am
  rw [e]
  by_cases h1 : sndBits m = updm sg κ q c <;> by_cases h2 : fstBits m ∘ ow = c <;> simp [h1, h2]

lemma blk_tm {a b : ℕ} (A : Matrix (Qubits a) (Qubits a) ℂ) (d c : Qubits b) :
    blk (tm A (tm (basisDensity d) (1 : Matrix (Qubits 0) (Qubits 0) ℂ))) c =
      if c = d then A else 0 := by
  ext y y'
  unfold blk jn
  rw [Matrix.of_apply, tm_append, tm_append, basis_apply, Matrix.one_apply, if_pos rfl, mul_one]
  by_cases h : c = d
  · subst h; simp
  · rw [if_neg h, if_neg, mul_zero]
    · rfl
    · rintro ⟨h1, _⟩; exact h h1.symm

/-! ## The values of the ideal observables on pure states -/

section Val

variable {Q : QFHE} {V : Verifier} {P : ℕ → Strategy} {a : ℕ → ℕ → ℕ} {lam : ℕ}
  (D : (j : ℕ) → StepData V P a lam j) (rq : Bits)

noncomputable def val (k : ℕ) (h : List Bits) (Φ : Qubits (Ml V P lam) → ℂ) : ℝ :=
  ev (WW D rq k h) (vecMulVec Φ (star Φ))

lemma val_zero_vec (k : ℕ) (h : List Bits) : val D rq k h 0 = 0 := by
  unfold val ev
  rw [Matrix.zero_vecMulVec, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]

lemma val_smul (k : ℕ) (h : List Bits) (c : ℂ) (Φ : Qubits (Ml V P lam) → ℂ) :
    val D rq k h (c • Φ) = ‖c‖ ^ 2 * val D rq k h Φ := by
  have e : vecMulVec (c • Φ) (star (c • Φ)) = ((‖c‖ ^ 2 : ℝ) : ℂ) • vecMulVec Φ (star Φ) := by
    ext y z
    simp only [Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul,
      star_mul']
    have : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      exact Complex.mul_conj' c
    rw [← this]
    ring
  unfold val
  rw [e, ev_smul]

lemma val_0 (h : List Bits) (Φ : Qubits (Ml V P lam) → ℂ) :
    val D rq 0 h Φ = (if vdf V lam rq h then 1 else 0) * nsq Φ := by
  have tr : (vecMulVec Φ (star Φ)).trace = (nsq Φ : ℂ) := by
    unfold Matrix.trace nsq
    push_cast
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Matrix.diag_apply, vecMulVec_apply, Pi.star_apply]
    exact Complex.mul_conj' _
  unfold val ev WW Wm
  split_ifs
  · rw [Matrix.one_mul, tr, Complex.ofReal_re, one_mul]
  · rw [Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re, zero_mul]

lemma val_blk (k : ℕ) (h : List Bits) (Φ : Qubits (Ml V P lam) → ℂ) :
    val D rq (k + 1) h Φ =
      ∑ κ : Qubits (Hl V P lam), ∑ c : Qubits (olen P lam h.length),
        val D rq k (h ++ [toBits (ansm (D h.length).F2 (a lam h.length) κ
            (qqv V lam rq h.length h) c)])
          (Psim ((P lam).stepAt h.length).circ ((P lam).stepAt h.length).inW (D h.length).ow
            (sgl V P lam h.length) (D h.length).F1 κ (qqv V lam rq h.length h) c Φ) := by
  set j := h.length with hj
  set q := qqv V lam rq j h with hq
  set Ψ := fun (κ : Qubits (Hl V P lam)) (c : Qubits (olen P lam j)) =>
    Psim ((P lam).stepAt j).circ ((P lam).stepAt j).inW (D j).ow (sgl V P lam j) (D j).F1 κ q c Φ
    with hΨ
  set W : Qubits (a lam j) → Matrix (Qubits (Ml V P lam)) (Qubits (Ml V P lam)) ℂ :=
    fun c' => WW D rq k (h ++ [toBits c']) with hW
  have step : (WW D rq (k + 1) h * vecMulVec Φ (star Φ)).trace =
      ∑ c' : Qubits (a lam j), (W c' *
        blk ((D j).B.plainChannel.apply (tm (vecMulVec Φ (star Φ)) (basisDensity q))) c').trace :=
    Wm_step (Ml V P lam) (V.qLen lam) (a lam) (Bd V P a lam D) (qqv V lam rq) (vdf V lam rq) k h _
  have beq : (D j).B.plainChannel.apply (tm (vecMulVec Φ (star Φ)) (basisDensity q)) =
      ∑ κ : Qubits (Hl V P lam), ∑ c : Qubits (olen P lam j),
        tm (vecMulVec (Ψ κ c) (star (Ψ κ c)))
          (tm (basisDensity (ansm (D j).F2 (a lam j) κ q c))
            (1 : Matrix (Qubits 0) (Qubits 0) ℂ)) := (D j).B_eq Φ q
  have key : (WW D rq (k + 1) h * vecMulVec Φ (star Φ)).trace =
      ∑ κ : Qubits (Hl V P lam), ∑ c : Qubits (olen P lam j),
        (W (ansm (D j).F2 (a lam j) κ q c) * vecMulVec (Ψ κ c) (star (Ψ κ c))).trace := by
    rw [step, beq]
    have : ∀ c' : Qubits (a lam j), (W c' * blk (∑ κ : Qubits (Hl V P lam),
          ∑ c : Qubits (olen P lam j), tm (vecMulVec (Ψ κ c) (star (Ψ κ c)))
            (tm (basisDensity (ansm (D j).F2 (a lam j) κ q c))
              (1 : Matrix (Qubits 0) (Qubits 0) ℂ))) c').trace =
        ∑ κ : Qubits (Hl V P lam), ∑ c : Qubits (olen P lam j),
          if c' = ansm (D j).F2 (a lam j) κ q c then
            (W c' * vecMulVec (Ψ κ c) (star (Ψ κ c))).trace else 0 := by
      intro c'
      change (trL (W c')) ((blkL c') (∑ κ : Qubits (Hl V P lam),
          ∑ c : Qubits (olen P lam j), tm (vecMulVec (Ψ κ c) (star (Ψ κ c)))
            (tm (basisDensity (ansm (D j).F2 (a lam j) κ q c))
              (1 : Matrix (Qubits 0) (Qubits 0) ℂ)))) = _
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun κ _ => ?_
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      change (W c' * blk (tm (vecMulVec (Ψ κ c) (star (Ψ κ c)))
        (tm (basisDensity (ansm (D j).F2 (a lam j) κ q c))
          (1 : Matrix (Qubits 0) (Qubits 0) ℂ))) c').trace = _
      rw [blk_tm]
      split_ifs
      · rfl
      · rw [Matrix.mul_zero, Matrix.trace_zero]
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  unfold val ev
  rw [key, Complex.re_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [Complex.re_sum]

lemma val_split (k : ℕ) (h : List Bits) (Φ : Qubits (Ml V P lam) → ℂ) :
    val D rq k h Φ = ∑ κ : Qubits (Hl V P lam), val D rq k h (emb (slc Φ κ) κ) := by
  cases k with
  | zero =>
    simp only [val_0, nsq_emb]
    rw [← Finset.mul_sum, ← nsq_slices]
  | succ k =>
    rw [val_blk]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [val_blk, Finset.sum_eq_single κ]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Psim_slc]
    · intro κ' _ hne
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [Psim_emb_ne _ _ _ _ _ _ _ _ _ _ hne, val_zero_vec]
    · simp

lemma val_emb_succ (k : ℕ) (h : List Bits) (κ : Qubits (Hl V P lam))
    (φ : Qubits (P lam).n → ℂ) :
    val D rq (k + 1) h (emb φ κ) =
      ∑ c : Qubits (olen P lam h.length),
        val D rq k (h ++ [toBits (ansm (D h.length).F2 (a lam h.length) κ
            (qqv V lam rq h.length h) c)])
          (emb (fun z => if z ∘ (D h.length).ow = c then
              (((P lam).stepAt h.length).circ.unitary *ᵥ
                (loadX ((P lam).stepAt h.length).inW
                  (Xm (D h.length).F1 κ (qqv V lam rq h.length h)) *ᵥ φ)) z else 0)
            (updm (sgl V P lam h.length) κ (qqv V lam rq h.length h) c)) := by
  rw [val_blk, Finset.sum_eq_single κ]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [Psim_emb]
  · intro κ' _ hne
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Psim_emb_ne _ _ _ _ _ _ _ _ _ _ hne, val_zero_vec]
  · simp

end Val

/-! ## The history register -/

lemma padTo_getD (n : ℕ) (x : Bits) (r : ℕ) :
    (padTo n x).getD r false = if r < n then x.getD r false else false := by
  unfold padTo
  rw [L37.getD_take, L37.getD_append_split]
  by_cases h : r < n
  · simp only [h, decide_true, Bool.true_and, if_true]
    split_ifs with h'
    · rfl
    · rw [List.getD_eq_default x _ (by omega)]
      unfold zeros
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split <;> rfl
  · simp [h]

lemma toBits_ofBits_padTo (n : ℕ) (b : Bits) : toBits (ofBits n b) = padTo n b := by
  refine List.ext_getElem (by simp [toBits, L35.length_padTo]) fun i h1 h2 => ?_
  have hi : i < n := by simpa [toBits] using h1
  rw [← List.getD_eq_getElem _ false h2, padTo_getD, if_pos hi]
  simp [toBits, ofBits]

lemma padTo_app (n : ℕ) (x : Bits) (h : x.length ≤ n) : padTo n x = x ++ zeros (n - x.length) := by
  unfold padTo zeros
  rw [List.take_append, List.take_of_length_le h, List.take_replicate,
    Nat.min_eq_left (Nat.sub_le _ _)]

lemma slice_flatten (L : List Bits) (i : ℕ) (hi : i < L.length) (tail : Bits) :
    slice (L.flatten ++ tail) ((L.take i).map List.length).sum L[i].length = L[i] := by
  have e : L.flatten = (L.take i).flatten ++ (L[i] ++ (L.drop (i + 1)).flatten) := by
    conv_lhs => rw [← List.take_append_drop i L]
    rw [List.flatten_append, List.drop_eq_getElem_cons hi, List.flatten_cons]
  unfold slice
  rw [e, List.append_assoc, List.drop_left' (by rw [List.length_flatten]), List.append_assoc,
    List.take_left' rfl]

lemma slice_append_right (u x : Bits) (off len n : ℕ) (hu : u.length = n) :
    slice (u ++ x) (n + off) len = slice x off len := by
  unfold slice
  rw [← List.drop_drop, List.drop_left' hu]

lemma slice_here (u m v : Bits) (n len : ℕ) (hu : u.length = n) (hm : m.length = len) :
    slice (u ++ (m ++ v)) n len = m := by
  unfold slice
  rw [List.drop_left' hu, List.take_left' hm]

section Hist

variable (V : Verifier) (P : ℕ → Strategy) (lam : ℕ)

lemma qOff_succ (j : ℕ) : qOff V lam (j + 1) = qOff V lam j + V.qLen lam j := by
  unfold qOff
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

lemma oOff_succ (j : ℕ) : oOff P lam (j + 1) = oOff P lam j + olen P lam j := by
  unfold oOff
  rw [List.range_succ, List.map_append, List.sum_append]
  simp

lemma qOff_mono : Monotone (qOff V lam) :=
  monotone_nat_of_le_succ fun j => by rw [qOff_succ]; omega

lemma oOff_mono : Monotone (oOff P lam) :=
  monotone_nat_of_le_succ fun j => by rw [oOff_succ]; omega

/-- A legitimate history of `j` rounds. -/
structure HistOK (j : ℕ) (hist : List (Bits × Bits)) : Prop where
  q : hist.map (fun p => p.1.length) = (List.range j).map (V.qLen lam)
  c : hist.map (fun p => p.2.length) = (List.range j).map (olen P lam)

variable {V P lam}

lemma HistOK.len {j : ℕ} {hist : List (Bits × Bits)} (h : HistOK V P lam j hist) :
    hist.length = j := by
  have := congrArg List.length h.q
  simpa using this

lemma HistOK.snoc {j : ℕ} {hist : List (Bits × Bits)} (h : HistOK V P lam j hist) (q c : Bits)
    (hq : q.length = V.qLen lam j) (hc : c.length = olen P lam j) :
    HistOK V P lam (j + 1) (hist ++ [(q, c)]) := by
  constructor
  · rw [List.map_append, List.range_succ, List.map_append, h.q]
    simp [hq]
  · rw [List.map_append, List.range_succ, List.map_append, h.c]
    simp [hc]

lemma HistOK.qsum {j : ℕ} {hist : List (Bits × Bits)} (h : HistOK V P lam j hist) (i : ℕ)
    (hi : i ≤ j) : (((hist.map Prod.fst).take i).map List.length).sum = qOff V lam i := by
  rw [List.map_take, List.map_map]
  have : hist.map (List.length ∘ Prod.fst) = (List.range j).map (V.qLen lam) := h.q
  rw [this, ← List.map_take, List.take_range, Nat.min_eq_left hi]
  rfl

lemma HistOK.csum {j : ℕ} {hist : List (Bits × Bits)} (h : HistOK V P lam j hist) (i : ℕ)
    (hi : i ≤ j) : (((hist.map Prod.snd).take i).map List.length).sum = oOff P lam i := by
  rw [List.map_take, List.map_map]
  have : hist.map (List.length ∘ Prod.snd) = (List.range j).map (olen P lam) := h.c
  rw [this, ← List.map_take, List.take_range, Nat.min_eq_left hi]
  rfl

lemma HistOK.qlen {j : ℕ} {hist : List (Bits × Bits)} (h : HistOK V P lam j hist) :
    (hist.map Prod.fst).flatten.length = qOff V lam j := by
  rw [List.length_flatten, ← h.qsum j le_rfl, List.take_of_length_le (by simp [h.len])]

lemma HistOK.clen {j : ℕ} {hist : List (Bits × Bits)} (h : HistOK V P lam j hist) :
    (hist.map Prod.snd).flatten.length = oOff P lam j := by
  rw [List.length_flatten, ← h.csum j le_rfl, List.take_of_length_le (by simp [h.len])]

variable (V P lam)

lemma kap_toBits (u : Bits) (hist : List (Bits × Bits)) (j : ℕ) (h : HistOK V P lam j hist)
    (hj : j ≤ V.rounds lam) (hu : u.length = (P lam).tape) :
    toBits (kap V P lam u hist) = u ++ (padTo (qOff V lam (V.rounds lam))
      (hist.map Prod.fst).flatten ++ ((hist.map Prod.snd).flatten ++
        zeros (oOff P lam (V.rounds lam) - oOff P lam j))) := by
  unfold kap
  rw [toBits_ofBits_padTo]
  have hc := h.clen
  have ho := oOff_mono P lam hj
  set A := padTo (qOff V lam (V.rounds lam)) (hist.map Prod.fst).flatten with hA
  have hAl : A.length = qOff V lam (V.rounds lam) := L35.length_padTo _ _
  set C := (hist.map Prod.snd).flatten with hC
  set Z := zeros (oOff P lam (V.rounds lam) - oOff P lam j) with hZ
  have hZl : Z.length = oOff P lam (V.rounds lam) - oOff P lam j := by simp [Z, zeros]
  have len : (u ++ (A ++ (C ++ Z))).length = Hl V P lam := by
    simp only [List.length_append, hu, hAl, hc, hZl, Hl]
    omega
  have hl : (u ++ (A ++ C)).length ≤ Hl V P lam := by
    simp only [List.length_append, hu, hAl, hc, Hl]
    omega
  have e : u ++ (A ++ (C ++ Z)) = u ++ (A ++ C) ++ Z := by simp only [List.append_assoc]
  rw [e]
  unfold padTo
  rw [List.take_append, List.take_of_length_le hl]
  congr 1
  have e2 : Hl V P lam - (u ++ (A ++ C)).length = Z.length := by
    rw [e, List.length_append] at len
    omega
  unfold zeros
  rw [List.take_replicate, hZ]
  unfold zeros
  congr 1
  rw [e2, hZl]
  have : Z.length ≤ Hl V P lam := by
    rw [e, List.length_append] at len
    omega
  omega

/-- The pieces read off the history register. -/
lemma read_hist (u : Bits) (hist : List (Bits × Bits)) (j : ℕ) (h : HistOK V P lam j hist)
    (hj : j ≤ V.rounds lam) (hu : u.length = (P lam).tape) (rest : Bits) :
    uS P lam (toBits (kap V P lam u hist) ++ rest) = u ∧
      histS V P lam j (toBits (kap V P lam u hist) ++ rest) = hist := by
  rw [kap_toBits V P lam u hist j h hj hu]
  have hq := h.qlen
  have hc := h.clen
  set qs := (hist.map Prod.fst).flatten with hqs
  set cs := (hist.map Prod.snd).flatten with hcs
  set Z := zeros (oOff P lam (V.rounds lam) - oOff P lam j) with hZ
  have hqm := qOff_mono V lam hj
  have ep : padTo (qOff V lam (V.rounds lam)) qs =
      qs ++ zeros (qOff V lam (V.rounds lam) - qs.length) :=
    padTo_app _ _ (by omega)
  constructor
  · unfold uS slice
    rw [List.drop_zero, List.append_assoc, List.take_left' hu]
  · unfold histS
    have hlen := h.len
    refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
    have hij : i < j := by omega
    rw [List.getElem_map, List.getElem_range]
    have hi1 : i < (hist.map Prod.fst).length := by simpa using h2
    have hi2 : i < (hist.map Prod.snd).length := by simpa using h2
    have l1 : (hist[i].1).length = V.qLen lam i := by
      have := List.getElem_of_eq h.q (i := i) (by simpa using h2)
      simpa using this
    have l2 : (hist[i].2).length = olen P lam i := by
      have := List.getElem_of_eq h.c (i := i) (by simpa using h2)
      simpa using this
    refine Prod.ext ?_ ?_
    · show qS V P lam i _ = hist[i].1
      unfold qS
      rw [List.append_assoc, slice_append_right _ _ _ _ _ hu, ep]
      have e : (qs ++ zeros (qOff V lam (V.rounds lam) - qs.length) ++ (cs ++ Z)) ++ rest =
          (hist.map Prod.fst).flatten ++
            (zeros (qOff V lam (V.rounds lam) - qs.length) ++ (cs ++ Z) ++ rest) := by
        simp only [hqs, List.append_assoc]
      rw [e]
      have := slice_flatten (hist.map Prod.fst) i hi1
        (zeros (qOff V lam (V.rounds lam) - qs.length) ++ (cs ++ Z) ++ rest)
      rw [h.qsum i hij.le, List.getElem_map, l1] at this
      exact this
    · show cS V P lam i _ = hist[i].2
      unfold cS
      have hpl : (padTo (qOff V lam (V.rounds lam)) qs).length = qOff V lam (V.rounds lam) :=
        L35.length_padTo _ _
      rw [List.append_assoc, Nat.add_assoc, slice_append_right _ _ _ _ _ hu, List.append_assoc,
        slice_append_right _ _ _ _ _ hpl]
      have e : (cs ++ Z) ++ rest = (hist.map Prod.snd).flatten ++ (Z ++ rest) := by
        simp only [hcs, List.append_assoc]
      rw [e]
      have := slice_flatten (hist.map Prod.snd) i hi2 (Z ++ rest)
      rw [h.csum i hij.le, List.getElem_map, l2] at this
      exact this

lemma length_kap_toBits (u : Bits) (hist : List (Bits × Bits)) :
    (toBits (kap V P lam u hist)).length = Hl V P lam := by simp [toBits]

lemma view1_eq (u : Bits) (hist : List (Bits × Bits)) (j : ℕ) (h : HistOK V P lam j hist)
    (hj : j ≤ V.rounds lam) (hu : u.length = (P lam).tape) (q : Bits)
    (hq : q.length = V.qLen lam j) :
    view1 V P lam j (toBits (kap V P lam u hist) ++ q) =
      TightPQRepetition.Main.pack (controllerView u hist ++ [q]) := by
  obtain ⟨r1, r2⟩ := read_hist V P lam u hist j h hj hu q
  unfold view1
  rw [r1, r2]
  have : slice (toBits (kap V P lam u hist) ++ q) (Hl V P lam) (V.qLen lam j) = q := by
    have := slice_here (toBits (kap V P lam u hist)) q [] (Hl V P lam) (V.qLen lam j)
      (length_kap_toBits V P lam u hist) hq
    rwa [List.append_nil] at this
  rw [this]

lemma view2_eq (u : Bits) (hist : List (Bits × Bits)) (j : ℕ) (h : HistOK V P lam j hist)
    (hj : j ≤ V.rounds lam) (hu : u.length = (P lam).tape) (q c : Bits)
    (hq : q.length = V.qLen lam j) (hc : c.length = olen P lam j) :
    view2 V P lam j (toBits (kap V P lam u hist) ++ q ++ c) =
      TightPQRepetition.Main.pack (controllerView u (hist ++ [(q, c)])) := by
  rw [List.append_assoc]
  obtain ⟨r1, r2⟩ := read_hist V P lam u hist j h hj hu (q ++ c)
  unfold view2
  rw [r1, r2]
  have hk := length_kap_toBits V P lam u hist
  have e1 : slice (toBits (kap V P lam u hist) ++ (q ++ c)) (Hl V P lam) (V.qLen lam j) = q :=
    slice_here _ q c _ _ hk hq
  have e2 : slice (toBits (kap V P lam u hist) ++ (q ++ c)) (Hl V P lam + V.qLen lam j)
      (olen P lam j) = c := by
    rw [slice_append_right _ _ _ _ _ hk]
    have := slice_here q c [] (V.qLen lam j) (olen P lam j) hq hc
    rw [List.append_nil] at this
    unfold slice at this ⊢
    exact this
  rw [e1, e2]

lemma ofBits_getD (n : ℕ) (b : Bits) (i : Fin n) : ofBits n b i = b.getD i.val false := rfl

lemma updm_kap (u : Bits) (hist : List (Bits × Bits)) (j : ℕ) (h : HistOK V P lam j hist)
    (hj : j < V.rounds lam) (hu : u.length = (P lam).tape) (q : Qubits (V.qLen lam j))
    (c : Qubits (olen P lam j)) :
    updm (sgl V P lam j) (kap V P lam u hist) q c =
      kap V P lam u (hist ++ [(toBits q, toBits c)]) := by
  funext i
  have h' := h.snoc (toBits q) (toBits c) (by simp [toBits]) (by simp [toBits])
  have hq := h.qlen
  have hc := h.clen
  have hq' := h'.qlen
  have hqm := qOff_mono V lam (show j + 1 ≤ V.rounds lam by omega)
  have hom := oOff_mono P lam (show j + 1 ≤ V.rounds lam by omega)
  rw [qOff_succ] at hqm
  rw [oOff_succ] at hom
  unfold updm kap
  rw [ofBits_getD, ofBits_getD]
  set t := (P lam).tape with ht
  set Qt := qOff V lam (V.rounds lam) with hQt
  have e1 : ((hist ++ [(toBits q, toBits c)]).map Prod.fst).flatten =
      (hist.map Prod.fst).flatten ++ toBits q := by simp
  have e2 : ((hist ++ [(toBits q, toBits c)]).map Prod.snd).flatten =
      (hist.map Prod.snd).flatten ++ toBits c := by simp
  rw [e1, e2]
  set qs := (hist.map Prod.fst).flatten with hqs
  set cs := (hist.map Prod.snd).flatten with hcs
  set r := i.val with hr
  have getq : ∀ m, (toBits q).getD m false =
      if hm : m < V.qLen lam j then q ⟨m, hm⟩ else false := by
    intro m
    split_ifs with hm
    · rw [List.getD_eq_getElem _ _ (by simpa [toBits] using hm)]
      simp [toBits]
    · rw [List.getD_eq_default _ _ (by simp [toBits]; omega)]
  have getc : ∀ m, (toBits c).getD m false =
      if hm : m < olen P lam j then c ⟨m, hm⟩ else false := by
    intro m
    split_ifs with hm
    · rw [List.getD_eq_getElem _ _ (by simpa [toBits] using hm)]
      simp [toBits]
    · rw [List.getD_eq_default _ _ (by simp [toBits]; omega)]
  have pl : ∀ x : Bits, (padTo Qt x).length = Qt := fun x => L35.length_padTo _ _
  unfold sgl
  simp only [← ht, ← hQt, ← hr]
  by_cases h1 : r < t
  · rw [dif_neg (by omega), dif_neg (by omega)]
    simp only [Sum.elim_inl, id_eq, Bool.xor_false]
    rw [L37.getD_append_split, L37.getD_append_split u, if_pos (by omega), if_pos (by omega)]
  have split : ∀ x y : Bits, (u ++ (padTo Qt x ++ y)).getD r false =
      if r - t < Qt then x.getD (r - t) false else y.getD (r - t - Qt) false := by
    intro x y
    rw [L37.getD_append_split, if_neg (by omega), hu, L37.getD_append_split, pl]
    by_cases h2 : r - t < Qt
    · rw [if_pos h2, if_pos h2, padTo_getD, if_pos h2]
    · rw [if_neg h2, if_neg h2]
  rw [split, split]
  by_cases h2 : r - t < Qt
  · rw [if_pos h2, if_pos h2, L37.getD_append_split qs, hq]
    by_cases h3 : t + qOff V lam j ≤ r ∧ r < t + qOff V lam j + V.qLen lam j
    · rw [dif_pos h3]
      simp only [Sum.elim_inr, Sum.elim_inl]
      rw [if_neg (by omega), getq, dif_pos (by omega),
        List.getD_eq_default qs _ (by omega), Bool.false_xor]
      congr 1
      exact Fin.ext (by simp only []; omega)
    · rw [dif_neg h3, dif_neg (by omega)]
      simp only [Sum.elim_inl, id_eq, Bool.xor_false]
      split_ifs with h4
      · rfl
      · rw [List.getD_eq_default qs _ (by omega), getq, dif_neg (by omega)]
  · rw [if_neg h2, if_neg h2, dif_neg (by omega), L37.getD_append_split cs, hc]
    by_cases h3 : t + Qt + oOff P lam j ≤ r ∧ r < t + Qt + oOff P lam j + olen P lam j
    · rw [dif_pos h3]
      simp only [Sum.elim_inr]
      rw [if_neg (by omega), getc, dif_pos (by omega),
        List.getD_eq_default cs _ (by omega), Bool.false_xor]
      congr 1
      exact Fin.ext (by simp only []; omega)
    · rw [dif_neg h3]
      simp only [Sum.elim_inl, id_eq, Bool.xor_false]
      split_ifs with h4
      · rfl
      · rw [List.getD_eq_default cs _ (by omega), getc, dif_neg (by omega)]

lemma kap_nil_inj (u u' : Qubits (P lam).tape)
    (h : kap V P lam (toBits u) [] = kap V P lam (toBits u') []) : u = u' := by
  funext i
  have hi : i.val < Hl V P lam := by
    have := i.2
    unfold Hl
    omega
  have := congrFun h ⟨i.val, hi⟩
  unfold kap at this
  rw [ofBits_getD, ofBits_getD] at this
  have g : ∀ (w : Qubits (P lam).tape) (y : Bits), (toBits w ++ y).getD i.val false = w i := by
    intro w y
    rw [L37.getD_append_split, if_pos (by simp [toBits]),
      List.getD_eq_getElem _ _ (by simp [toBits])]
    simp [toBits]
  rwa [g, g] at this

end Hist

/-! ## The runs of `P` -/

section Runs

variable {Q : QFHE} {V : Verifier} {P : ℕ → Strategy} {a : ℕ → ℕ → ℕ} {lam : ℕ}
  (D : (j : ℕ) → StepData V P a lam j) (rq : Bits)

noncomputable def leafP (V : Verifier) (P : ℕ → Strategy) (lam : ℕ) (rq : Bits)
    (st : RunState (P lam).n) : ℝ :=
  open Classical in
  if V.verdict lam rq (transcriptOf st) = true then ‖st.ket‖ ^ 2 else 0

lemma val_runs (hP : (P lam).Valid)
    (hVq : ∀ r j as, (V.query lam r j as).length = V.qLen lam j)
    (ha : (P lam).HasAnswerLen (a lam)) (u : Bits) (hu : u.length = (P lam).tape) :
    ∀ (k j : ℕ), j + k = V.rounds lam → ∀ st : RunState (P lam).n,
      HistOK V P lam j st.hist → st.answers.length = j →
      st.hist.map Prod.fst = (List.range j).map (fun i => V.query lam rq i (st.answers.take i)) →
      val D rq k st.answers (emb st.ket.ofLp (kap V P lam u st.hist)) =
        tree (P lam) (V.query lam rq) u k st (leafP V P lam rq) := by
  intro k
  induction k with
  | zero =>
    intro j _ st hh hal hqs
    rw [val_0, nsq_emb]
    show _ = leafP V P lam rq st
    have e : transcriptOf st = (List.range st.answers.length).map fun i =>
        (V.query lam rq i (st.answers.take i), st.answers.getD i []) := by
      unfold transcriptOf
      rw [hqs, hal]
      refine List.ext_getElem (by simp [hal]) fun i h1 h2 => ?_
      have hi : i < j := by simpa using h2
      rw [List.getElem_zip, List.getElem_map, List.getElem_map, List.getElem_range,
        List.getD_eq_getElem _ _ (by omega)]
    unfold leafP vdf
    rw [← e, norm_sq_eq_nsq]
    split_ifs <;> simp
  | succ k ih =>
    intro j hjk st hh hal hqs
    have hj : j < V.rounds lam := by omega
    have hl : st.hist.length = j := hh.len
    have key : ∀ (h : List Bits), h = st.answers → ∀ (j' : ℕ), h.length = j' → j' = j →
        True := fun _ _ _ _ _ => trivial
    clear key
    rw [val_emb_succ]
    subst hal
    set q := qqv V lam rq st.answers.length st.answers with hq
    set κ := kap V P lam u st.hist with hκ
    have hqb : toBits q = V.query lam rq st.answers.length st.answers :=
      toBits_ofBits _ _ (hVq _ _ _)
    have hqlen : (toBits q).length = V.qLen lam st.answers.length := by simp [toBits]
    have holen : olen P lam st.answers.length = (P lam).outLen st.hist.length := by
      rw [hl]
      rfl
    show _ = ∑ c : Qubits ((P lam).outLen st.hist.length),
      tree (P lam) (V.query lam rq) u k ((P lam).runStep (V.query lam rq) u st (toBits c))
        (leafP V P lam rq)
    rw [← sum_toBits_congr holen (fun x => tree (P lam) (V.query lam rq) u k
      ((P lam).runStep (V.query lam rq) u st x) (leafP V P lam rq))]
    refine Finset.sum_congr rfl fun c _ => ?_
    set hist' := st.hist ++ [(toBits q, toBits c)] with hhist'
    have hclen : (toBits c).length = olen P lam st.answers.length := by simp [toBits]
    have hh' : HistOK V P lam (st.answers.length + 1) hist' := hh.snoc _ _ hqlen hclen
    set x := (P lam).toCore st.answers.length
      (TightPQRepetition.Main.pack (controllerView u st.hist ++ [toBits q])) with hx
    set ans := (P lam).toVerifier st.answers.length
      (TightPQRepetition.Main.pack (controllerView u hist')) with hans
    set s := (P lam).stepAt st.answers.length with hs
    have hload : loadX s.inW (Xm (D st.answers.length).F1 κ q) = loadX s.inW x := by
      unfold Xm
      rw [(D st.answers.length).F1_eq (toBits κ ++ toBits q)
        (by rw [List.length_append, hqlen, hκ, length_kap_toBits])]
      rw [hκ, view1_eq V P lam u st.hist _ hh hj.le hu _ hqlen]
      exact loadX_getD _ _
    have hansm : toBits (ansm (D st.answers.length).F2 (a lam st.answers.length) κ q c) = ans := by
      unfold ansm
      rw [(D st.answers.length).F2_eq (toBits κ ++ toBits q ++ toBits c)
        (by rw [List.length_append, List.length_append, hqlen, hclen, hκ, length_kap_toBits])]
      rw [hκ, view2_eq V P lam u st.hist _ hh hj.le hu _ _ hqlen hclen, ← hhist', ← hans]
      have hlen : ans.length = a lam st.answers.length := ha _ _
      have e : (List.range (a lam st.answers.length)).map (fun i => ans.getD i false) = ans := by
        refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
        rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ h2]
      rw [e]
      exact toBits_ofBits _ _ hlen
    have hupd : updm (sgl V P lam st.answers.length) κ q c = kap V P lam u hist' :=
      updm_kap V P lam u st.hist _ hh hj hu q c
    have hstep : (P lam).runStep (V.query lam rq) u st (toBits c) =
        { ket := act (outcomeProj s.outW (toBits c) * s.op x) st.ket
          hist := hist'
          answers := st.answers ++ [ans] } := by
      unfold Strategy.runStep
      simp only [hl, ← hqb, ← hx, ← hs, ← hhist', ← hans]
    have hket : (fun z => if z ∘ (D st.answers.length).ow = c then
          (s.circ.unitary *ᵥ (loadX s.inW (Xm (D st.answers.length).F1 κ q) *ᵥ st.ket.ofLp)) z
          else 0) = (act (outcomeProj s.outW (toBits c) * s.op x) st.ket).ofLp := by
      have ow : s.outW = List.ofFn (D st.answers.length).ow := (D st.answers.length).ow_eq.symm
      funext z
      have e : (act (outcomeProj s.outW (toBits c) * s.op x) st.ket).ofLp =
          outcomeProj s.outW (toBits c) *ᵥ (s.circ.unitary *ᵥ (loadX s.inW x *ᵥ st.ket.ofLp)) := by
        unfold act RoundStep.op
        simp only [Matrix.mulVec_mulVec]
      rw [e, ow, outcome_mulVec, hload]
    rw [hstep, hansm, hket, hupd]
    have := ih (st.answers.length + 1) (by omega)
      { ket := act (outcomeProj s.outW (toBits c) * s.op x) st.ket
        hist := hist'
        answers := st.answers ++ [ans] } hh' (by simp) (by
      show hist'.map Prod.fst = _
      rw [hhist', List.map_append, hqs, List.range_succ, List.map_append]
      congr 1
      · refine List.map_congr_left fun i hi => ?_
        have := List.mem_range.1 hi
        rw [List.take_append_of_le_length this.le]
      · simp only [List.map_cons, List.map_nil]
        rw [List.take_left' rfl, hqb])
    exact this

noncomputable def cst (t : ℕ) : ℂ := (((Real.sqrt 2) ^ t : ℝ) : ℂ)⁻¹

lemma norm_cst (t : ℕ) : ‖cst t‖ ^ 2 = ((2 : ℝ) ^ t)⁻¹ := by
  unfold cst
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow, ← pow_mul,
    mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]

lemma slc_Phi0 (κ : Qubits (Hl V P lam)) :
    slc (Phi0 V P lam) κ = ∑ u : Qubits (P lam).tape,
      if κ = kap V P lam (toBits u) [] then cst (P lam).tape • (P lam).init.ofLp else 0 := by
  funext z
  unfold slc Phi0
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [snd_append, fst_append]
  split_ifs <;> simp [cst]

lemma val_Phi0 (k : ℕ) (h : List Bits) :
    val D rq k h (Phi0 V P lam) = avgCoins (P lam).tape (fun u =>
      val D rq k h (emb (P lam).init.ofLp (kap V P lam u []))) := by
  set K : Qubits (P lam).tape → Qubits (Hl V P lam) := fun u => kap V P lam (toBits u) []
    with hK
  have hinj : Function.Injective K := fun u u' e => kap_nil_inj V P lam u u' e
  set f := fun κ => val D rq k h (emb (slc (Phi0 V P lam) κ) κ) with hf
  have off : ∀ κ, κ ∉ Finset.univ.image K → f κ = 0 := by
    intro κ hκ
    have : slc (Phi0 V P lam) κ = 0 := by
      rw [slc_Phi0]
      refine Finset.sum_eq_zero fun u _ => if_neg fun e => hκ ?_
      exact Finset.mem_image.2 ⟨u, Finset.mem_univ _, e.symm⟩
    have e0 : emb (0 : Qubits (P lam).n → ℂ) κ = 0 := by
      funext m
      simp [emb]
    show val D rq k h (emb (slc (Phi0 V P lam) κ) κ) = 0
    rw [this, e0, val_zero_vec]
  have on : ∀ u, f (K u) = ((2 : ℝ) ^ (P lam).tape)⁻¹ *
      val D rq k h (emb (P lam).init.ofLp (K u)) := by
    intro u
    have : slc (Phi0 V P lam) (K u) = cst (P lam).tape • (P lam).init.ofLp := by
      rw [slc_Phi0, Finset.sum_eq_single u]
      · exact if_pos rfl
      · intro u' _ hu'
        exact if_neg fun e => hu' (hinj e).symm
      · simp
    show val D rq k h (emb (slc (Phi0 V P lam) (K u)) (K u)) = _
    rw [this, emb_smul, val_smul, norm_cst]
  rw [val_split]
  show ∑ κ, f κ = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image K)) (fun κ _ hκ => off κ hκ),
    Finset.sum_image (fun u _ u' _ e => hinj e)]
  unfold avgCoins
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => on u

lemma nsq_init (hP : (P lam).Valid) : nsq (P lam).init.ofLp = 1 := by
  rw [← norm_sq_eq_nsq]
  have : ‖(P lam).init‖ = 1 := hP.1
  rw [this, one_pow]

lemma nsq_Phi0 (hP : (P lam).Valid) : nsq (Phi0 V P lam) = 1 := by
  set K : Qubits (P lam).tape → Qubits (Hl V P lam) := fun u => kap V P lam (toBits u) []
    with hK
  have hinj : Function.Injective K := fun u u' e => kap_nil_inj V P lam u u' e
  rw [nsq_slices]
  have off : ∀ κ, κ ∉ Finset.univ.image K → nsq (slc (Phi0 V P lam) κ) = 0 := by
    intro κ hκ
    have : slc (Phi0 V P lam) κ = 0 := by
      rw [slc_Phi0]
      refine Finset.sum_eq_zero fun u _ => if_neg fun e => hκ ?_
      exact Finset.mem_image.2 ⟨u, Finset.mem_univ _, e.symm⟩
    rw [this, nsq_zero']
  have on : ∀ u, nsq (slc (Phi0 V P lam) (K u)) = ((2 : ℝ) ^ (P lam).tape)⁻¹ := by
    intro u
    have : slc (Phi0 V P lam) (K u) = cst (P lam).tape • (P lam).init.ofLp := by
      rw [slc_Phi0, Finset.sum_eq_single u]
      · exact if_pos rfl
      · intro u' _ hu'
        exact if_neg fun e => hu' (hinj e).symm
      · simp
    rw [this, nsq_smul, norm_cst, nsq_init hP, mul_one]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image K)) (fun κ _ hκ => off κ hκ),
    Finset.sum_image (fun u _ u' _ e => hinj e)]
  simp only [on]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp

/-- The acceptance probability of `P` is the value of the ideal observables. -/
lemma accept_P (D : (lam : ℕ) → (j : ℕ) → StepData V P a lam j) (hP : (P lam).Valid)
    (hVq : ∀ r j as, (V.query lam r j as).length = V.qLen lam j)
    (ha : (P lam).HasAnswerLen (a lam)) :
    (P lam).acceptProb V lam = avgCoins (V.coins lam) (fun rq =>
      val (D lam) rq (V.rounds lam) [] (Phi0 V P lam)) := by
  unfold Strategy.acceptProb Strategy.eventProb
  refine avgCoins_congr _ fun rq _ => ?_
  rw [val_Phi0]
  refine avgCoins_congr _ fun u hu => ?_
  have h1 := val_runs (D lam) rq hP hVq ha u hu (V.rounds lam) 0 (by omega) ⟨(P lam).init, [], []⟩
    ⟨rfl, rfl⟩ rfl rfl
  refine Eq.trans ?_ h1.symm
  rw [← sum_eq_tree]
  refine Finset.sum_congr rfl fun f _ => ?_
  unfold leafP Strategy.runAgainst
  by_cases h : V.verdict lam rq (transcriptOf ((P lam).run (V.query lam rq) u
      ((P lam).outcomeList f))) = true
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

end Runs

end TightPQRepetition.Main.Dev.L35Q
end

section
set_option autoImplicit false

/-! Lemma 3.5, quantum single copy: sizes, efficiency, and the conclusion. -/

namespace TightPQRepetition.Main.Dev.L35Q

open QAlgorithms Matrix TightPQRepetition.Main TightPQRepetition.Main.Dev.Prob
  TightPQRepetition.Main.Dev.Rev TightPQRepetition.Main.Dev.Circ
  TightPQRepetition.Main.Dev.C541
open scoped Kronecker ComplexOrder MatrixOrder

lemma avgCoins_zero' (f : Bits → ℝ) : avgCoins 0 f = f [] := by
  unfold avgCoins
  rw [pow_zero, inv_one, one_mul, Fintype.sum_unique]
  rfl

lemma poly_mono (s : ℕ → ℕ) (hs : PolyBound s) :
    ∃ U : Polynomial ℕ, ∀ n m, n ≤ m → s n ≤ U.eval m := by
  obtain ⟨U, hU⟩ := hs
  exact ⟨U, fun n m h => (hU n).trans (eval_mono U h)⟩

lemma stepBound_mono (s : Polynomial ℕ) (lam j j' B Ht Ht' n n' : ℕ) (hj : j ≤ j') (hH : Ht ≤ Ht')
    (hn : n ≤ n') : stepBound s lam j B Ht n ≤ stepBound s lam j' B Ht' n' := by
  have h : s.eval (lam + j + (2 * j + 3) * (2 * B + 1)) ≤
      s.eval (lam + j' + (2 * j' + 3) * (2 * B + 1)) :=
    eval_mono s (Nat.add_le_add (Nat.add_le_add_left hj _)
      (Nat.mul_le_mul_right _ (by omega)))
  have h2 := Nat.mul_le_mul h (Nat.add_le_add_right h 1)
  unfold stepBound
  omega

/-- All the size bounds used. -/
structure Bnds (Q : QFHE) (V : Verifier) (P : ℕ → Strategy) (a : ℕ → ℕ → ℕ) where
  s : Polynomial ℕ
  h1 : ∀ lam j n, ComputedBySize ((P lam).toCore j) n (s.eval (lam + j + n))
  h2 : ∀ lam j n, ComputedBySize ((P lam).toVerifier j) n (s.eval (lam + j + n))
  R : Polynomial ℕ
  hR : ∀ lam, V.rounds lam ≤ R.eval lam
  B : Polynomial ℕ
  hsize : ∀ lam, (P lam).size ≤ B.eval lam
  hq : ∀ lam j, j < V.rounds lam → V.qLen lam j ≤ B.eval lam
  ha : ∀ lam j, a lam j ≤ B.eval lam
  U : Polynomial ℕ
  hct : ∀ lam L, Q.ctLen lam L ≤ U.eval (lam + L)
  henc : ∀ lam L, (Q.encQ lam L).size ≤ U.eval (lam + L)
  hevl : ∀ lam L, Q.evLen lam L ≤ U.eval (lam + L)
  hdec : ∀ lam L, (Q.decQ lam L).size ≤ U.eval (lam + L)
  hevq : ∀ lam ins outs (C : QAlg 0 ins.sum outs.sum),
    (Q.evalQ lam ins outs C).size ≤
      U.eval (lam + ins.length + outs.length + ins.sum + outs.sum + C.size)
  K : Polynomial ℕ
  hpk : ∀ lam, Q.pkLen lam ≤ K.eval lam
  hsk : ∀ lam, Q.skLen lam ≤ K.eval lam

lemma exists_bnds (Q : QFHE) (hQ : Q.IsValid) (V : Verifier) (hV : V.IsEfficient)
    (P : ℕ → Strategy) (hP : IsQPT P) (a : ℕ → ℕ → ℕ)
    (ha : ∀ lam, (P lam).HasAnswerLen (a lam)) : Nonempty (Bnds Q V P a) := by
  obtain ⟨pA, hA⟩ := L35.qpt_len hP
  obtain ⟨_, ⟨sz, hsz⟩, ⟨sc, hsc, hcore⟩, ⟨sv, hsv, hver⟩, _⟩ := hP
  obtain ⟨S1, hS1⟩ := hsc
  obtain ⟨S2, hS2⟩ := hsv
  obtain ⟨⟨R, hR⟩, _, ⟨sq, ⟨pq, hpq⟩, hq⟩, _⟩ := hV
  obtain ⟨⟨⟨kp, hkp⟩, ⟨ks, hks⟩, _, ⟨se, hse, hence⟩, _⟩, ⟨sQ, hsQ, hQ1, hQ2⟩, _⟩ := hQ
  obtain ⟨U1, hU1⟩ := poly_mono se hse
  obtain ⟨U2, hU2⟩ := poly_mono sQ hsQ
  have u1 : ∀ n, U1.eval n ≤ (U1 + U2).eval n := fun n => by
    rw [Polynomial.eval_add]; omega
  have u2 : ∀ n, U2.eval n ≤ (U1 + U2).eval n := fun n => by
    rw [Polynomial.eval_add]; omega
  refine ⟨{ s := S1 + S2, h1 := ?_, h2 := ?_, R := R, hR := hR, B := sz + pA + pq,
            hsize := ?_, hq := ?_, ha := ?_, U := U1 + U2, hct := ?_, henc := ?_, hevl := ?_,
            hdec := ?_, hevq := ?_, K := kp + ks, hpk := ?_, hsk := ?_ }⟩
  · intro lam j n
    refine computedBySize_mono (hcore lam j n) ((hS1 _).trans ?_)
    rw [Polynomial.eval_add]; omega
  · intro lam j n
    refine computedBySize_mono (hver lam j n) ((hS2 _).trans ?_)
    rw [Polynomial.eval_add]; omega
  · intro lam
    have : (P lam).size ≤ sz.eval lam := hsz lam
    simp only [Polynomial.eval_add]
    omega
  · intro lam j hj
    have := (hq lam j hj).trans (hpq lam)
    simp only [Polynomial.eval_add]
    omega
  · intro lam j
    have := (hA lam j []).2
    rw [ha lam j []] at this
    simp only [Polynomial.eval_add]
    omega
  · intro lam L
    exact (hence lam L).2.trans ((hU1 _ _ le_rfl).trans (u1 _))
  · intro lam L
    exact (hQ1 lam L).1.trans ((hU2 _ _ le_rfl).trans (u2 _))
  · intro lam L
    exact (hQ1 lam L).2.1.trans ((hU2 _ _ le_rfl).trans (u2 _))
  · intro lam L
    exact (hQ1 lam L).2.2.trans ((hU2 _ _ le_rfl).trans (u2 _))
  · intro lam ins outs C
    exact (hQ2 lam ins outs C).trans ((hU2 _ _ le_rfl).trans (u2 _))
  · intro lam
    have := hkp lam
    rw [Polynomial.eval_add]; omega
  · intro lam
    have := hks lam
    rw [Polynomial.eval_add]; omega

section Sizes

variable {Q : QFHE} {V : Verifier} {P : ℕ → Strategy} {a : ℕ → ℕ → ℕ} (b : Bnds Q V P a)

open Polynomial

noncomputable def pH : Polynomial ℕ := b.B + 2 * b.R * b.B

noncomputable def pM : Polynomial ℕ := b.B + pH b

noncomputable def pSB : Polynomial ℕ :=
  let E := b.s.comp (X + b.R + (2 * b.R + 3) * (2 * b.B + 1))
  2 * b.B + 5 * pH b + b.B + 3 * b.B + 3 * b.B +
    10 * ((pH b + b.B) + E * (E + 1) + 4) +
    10 * ((pH b + b.B + b.B) + E * (E + 1) + 4) + b.B + b.B

lemma pSB_eval (lam : ℕ) : (pSB b).eval lam =
    stepBound b.s lam (b.R.eval lam) (b.B.eval lam) ((pH b).eval lam) (b.B.eval lam) := by
  simp only [pSB, stepBound, eval_add, eval_mul, eval_comp, eval_X, eval_one, eval_ofNat]

noncomputable def pL : Polynomial ℕ := pM b + b.U.comp (X + pM b)

noncomputable def pC : Polynomial ℕ :=
  pL b + (b.B + b.K) + (pM b + b.U.comp (X + pM b)) + pSB b

noncomputable def pF : Polynomial ℕ :=
  b.U.comp (X + 3 + 2 + (pL b + (b.B + b.K)) + (pM b + b.B) + pC b)

noncomputable def pE : Polynomial ℕ := b.U.comp (X + pL b)

noncomputable def pRC : Polynomial ℕ := b.U.comp (X + b.B) + b.U.comp (X + b.K)

noncomputable def pN : Polynomial ℕ := pM b + b.R * (pE b + pF b)

noncomputable def pStep : Polynomial ℕ :=
  2 * b.K + pRC b + (pE b + pF b) + b.U.comp (X + b.B)

lemma n_le (lam : ℕ) : (P lam).n ≤ b.B.eval lam := by
  refine le_trans ?_ (b.hsize lam)
  unfold Strategy.size
  omega

lemma tape_le (lam : ℕ) : (P lam).tape ≤ b.B.eval lam := by
  refine le_trans ?_ (b.hsize lam)
  unfold Strategy.size
  omega

lemma stepAt_le (lam j : ℕ) : ((P lam).stepAt j).inW.length ≤ b.B.eval lam ∧
    ((P lam).stepAt j).circ.length ≤ b.B.eval lam ∧ olen P lam j ≤ b.B.eval lam := by
  have key : ((P lam).stepAt j).inW.length + ((P lam).stepAt j).circ.size +
      ((P lam).stepAt j).outW.length ≤ (P lam).size := by
    unfold Strategy.stepAt
    rw [List.getD_eq_getElem?_getD]
    cases h : (P lam).steps[j]? with
    | none => exact Nat.zero_le _
    | some s =>
      have : s.inW.length + s.circ.size + s.outW.length ≤ ((P lam).steps.map fun s =>
          s.inW.length + s.circ.size + s.outW.length).sum :=
        List.le_sum_of_mem (List.mem_map.2 ⟨s, List.mem_of_getElem? h, rfl⟩)
      unfold Strategy.size
      rw [Option.getD_some]
      omega
  have := key.trans (b.hsize lam)
  have e : ((P lam).stepAt j).circ.size = ((P lam).stepAt j).circ.length := rfl
  have e' : olen P lam j = ((P lam).stepAt j).outW.length := rfl
  omega

lemma qOff_le (lam : ℕ) : qOff V lam (V.rounds lam) ≤ b.R.eval lam * b.B.eval lam := by
  unfold qOff
  refine (List.sum_le_card_nsmul _ (b.B.eval lam) fun x hx => ?_).trans ?_
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    exact b.hq lam j (List.mem_range.1 hj)
  · rw [List.length_map, List.length_range, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (b.hR lam)

lemma oOff_le (lam : ℕ) : oOff P lam (V.rounds lam) ≤ b.R.eval lam * b.B.eval lam := by
  unfold oOff
  refine (List.sum_le_card_nsmul _ (b.B.eval lam) fun x hx => ?_).trans ?_
  · obtain ⟨j, _, rfl⟩ := List.mem_map.1 hx
    exact (stepAt_le b lam j).2.2
  · rw [List.length_map, List.length_range, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (b.hR lam)

lemma Hl_le (lam : ℕ) : Hl V P lam ≤ (pH b).eval lam := by
  have h1 := qOff_le b lam
  have h2 := oOff_le b lam
  have h3 := tape_le b lam
  unfold Hl pH
  simp only [eval_add, eval_mul, eval_ofNat, Nat.mul_assoc]
  omega

lemma Ml_le (lam : ℕ) : Ml V P lam ≤ (pM b).eval lam := by
  have h1 := n_le b lam
  have h2 := Hl_le b lam
  unfold Ml pM
  rw [eval_add]
  omega

lemma exists_D (hP : ∀ lam, (P lam).Valid) :
    ∃ D : (lam : ℕ) → (j : ℕ) → StepData V P a lam j,
      ∀ lam j, j < V.rounds lam → (D lam j).B.size ≤ (pSB b).eval lam := by
  have key : ∀ lam j, ∃ D : StepData V P a lam j,
      j < V.rounds lam → D.B.size ≤ (pSB b).eval lam := by
    intro lam j
    have ht := tape_le b lam
    have mk : ∀ B : ℕ, b.B.eval lam ≤ B → (∀ i ≤ j, V.qLen lam i ≤ B) →
        ∃ D : StepData V P a lam j,
          D.B.size ≤ stepBound b.s lam j B (Hl V P lam) (P lam).n := by
      intro B hB hq
      exact exists_stepData V P a lam (hP lam) b.s (b.h1 lam) (b.h2 lam) j B (ht.trans hB) hq
        (fun i _ => (stepAt_le b lam i).2.2.trans hB) ((b.ha lam j).trans hB)
        ((stepAt_le b lam j).2.1.trans hB) ((stepAt_le b lam j).1.trans hB)
    by_cases hj : j < V.rounds lam
    · obtain ⟨D, hD⟩ := mk (b.B.eval lam) le_rfl (fun i hi => b.hq lam i (by omega))
      refine ⟨D, fun _ => hD.trans ?_⟩
      rw [pSB_eval]
      exact stepBound_mono _ _ _ _ _ _ _ _ _ (hj.le.trans (b.hR lam)) (Hl_le b lam) (n_le b lam)
    · obtain ⟨D, _⟩ := mk (b.B.eval lam + ((List.range (j + 1)).map (V.qLen lam)).sum)
        (Nat.le_add_right _ _) (fun i hi => le_trans (List.le_sum_of_mem
          (List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩)) (Nat.le_add_left _ _))
      exact ⟨D, fun h => absurd h hj⟩
  choose D hD using key
  exact ⟨D, hD⟩

variable (D : (lam : ℕ) → (j : ℕ) → StepData V P a lam j)
  (hD : ∀ lam j, j < V.rounds lam → (D lam j).B.size ≤ (pSB b).eval lam)

lemma Lm_le (lam j : ℕ) : Lm Q lam (Ml V P lam) j ≤ (pL b).eval lam := by
  have hM := Ml_le b lam
  unfold pL
  rw [eval_add, eval_comp, eval_add, eval_X]
  cases j with
  | zero =>
    show Ml V P lam ≤ _
    omega
  | succ j =>
    show Q.evLen lam (Ml V P lam) ≤ _
    have := (b.hevl lam (Ml V P lam)).trans (eval_mono b.U (Nat.add_le_add_left hM lam))
    omega

lemma lsm_le (lam j : ℕ) (hj : j < V.rounds lam) :
    (lsm Q lam (V.qLen lam) j).sum ≤ (b.B + b.K).eval lam ∧
      (lsm Q lam (V.qLen lam) j).length ≤ 2 ∧
      rct Q lam (V.qLen lam) j ≤ (pRC b).eval lam := by
  have h1 := b.hq lam j hj
  have h2 := b.hsk lam
  have c1 := (b.hct lam (V.qLen lam j)).trans (eval_mono b.U (Nat.add_le_add_left h1 lam))
  have c2 := (b.hct lam (Q.skLen lam)).trans (eval_mono b.U (Nat.add_le_add_left h2 lam))
  unfold rct pRC
  simp only [eval_add, eval_comp, eval_X]
  cases j with
  | zero =>
    simp only [lsm, List.sum_cons, List.sum_nil, List.map_cons, List.map_nil, List.length_cons,
      List.length_nil]
    omega
  | succ j =>
    simp only [lsm, List.sum_cons, List.sum_nil, List.map_cons, List.map_nil, List.length_cons,
      List.length_nil]
    omega

include hD in
lemma Calg_le (lam j : ℕ) (hj : j < V.rounds lam) :
    (Calg Q lam (Ml V P lam) (V.qLen lam) (a lam) (Bd V P a lam (D lam)) j).size ≤
      (pC b).eval lam := by
  have hM := Ml_le b lam
  have hq := b.hq lam j hj
  have hsk := b.hsk lam
  have hB := hD lam j hj
  have hL := Lm_le b lam j
  have hdec := (b.hdec lam (Ml V P lam)).trans (eval_mono b.U (Nat.add_le_add_left hM lam))
  unfold pC
  simp only [eval_add, eval_comp, eval_X]
  cases j with
  | zero =>
    have e : (Calg Q lam (Ml V P lam) (V.qLen lam) (a lam) (Bd V P a lam (D lam)) 0).size =
        Ml V P lam + (V.qLen lam 0 + 0) + (Ml V P lam + 0 + (D lam 0).B.w) +
          (0 + (D lam 0).B.circ.size) := compAlg_size _ _ _ _ _
    have e2 : (D lam 0).B.size = (D lam 0).B.w + (D lam 0).B.circ.size := rfl
    rw [e]
    change Ml V P lam ≤ _ at hL
    omega
  | succ j =>
    have e : (Calg Q lam (Ml V P lam) (V.qLen lam) (a lam) (Bd V P a lam (D lam)) (j + 1)).size =
        Q.evLen lam (Ml V P lam) + (V.qLen lam (j + 1) + (Q.skLen lam + 0)) +
          ((Q.decQ lam (Ml V P lam)).w + (D lam (j + 1)).B.w) +
          ((Q.decQ lam (Ml V P lam)).circ.size + (D lam (j + 1)).B.circ.size) :=
      compAlg_size _ _ _ _ _
    have e2 : (D lam (j + 1)).B.size = (D lam (j + 1)).B.w + (D lam (j + 1)).B.circ.size := rfl
    have e3 : (Q.decQ lam (Ml V P lam)).size =
        (Q.decQ lam (Ml V P lam)).w + (Q.decQ lam (Ml V P lam)).circ.size := rfl
    rw [e]
    change Q.evLen lam (Ml V P lam) ≤ _ at hL
    omega

include hD in
lemma Fq_le (lam j : ℕ) (hj : j < V.rounds lam) :
    (Fq Q lam (Ml V P lam) (V.qLen lam) (a lam) (Bd V P a lam (D lam)) j).size ≤
      (pF b).eval lam := by
  refine (b.hevq lam _ _ _).trans ?_
  unfold pF
  rw [eval_comp]
  refine eval_mono _ ?_
  have h1 := Lm_le b lam j
  have h2 := lsm_le b lam j hj
  have h3 := Ml_le b lam
  have h4 := b.ha lam j
  have h5 := Calg_le b D hD lam j hj
  have h6 := h2.1
  rw [eval_add] at h6
  simp only [eval_add, eval_X, eval_ofNat, List.length_cons, List.length_nil, List.sum_cons,
    List.sum_nil]
  omega

lemma Eq_le (lam j : ℕ) : (Eq_ Q lam (Ml V P lam) j).size ≤ (pE b).eval lam := by
  refine (b.henc lam _).trans ?_
  unfold pE
  rw [eval_comp, eval_add, eval_X]
  exact eval_mono _ (Nat.add_le_add_left (Lm_le b lam j) _)

include hD in
lemma NN_le (lam : ℕ) : NN Q V P a lam (D lam) ≤ (pN b).eval lam := by
  unfold NN Nl off pN
  rw [eval_add, eval_mul]
  refine Nat.add_le_add (Ml_le b lam) ?_
  refine (List.sum_le_card_nsmul _ ((pE b + pF b).eval lam) fun x hx => ?_).trans ?_
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    have h1 := Eq_le b lam j
    have h2 := Fq_le b D hD lam j (List.mem_range.1 hj)
    unfold QAlg.size at h1 h2
    rw [eval_add]
    omega
  · rw [List.length_map, List.length_range, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (b.hR lam)

include hD in
lemma stepSize_le (lam j : ℕ) (hj : j < V.rounds lam) :
    let s := stepL Q lam (Ml V P lam) (V.qLen lam) (a lam) (Bd V P a lam (D lam))
      (mm V lam) j hj
    s.inW.length + s.circ.size + s.outW.length ≤ (pStep b).eval lam := by
  intro s
  have h1 : s.inW.length = Q.pkLen lam + Q.pkLen lam + rct Q lam (V.qLen lam) j := by
    show (List.ofFn _ ++ List.ofFn _ ++ List.ofFn _).length = _
    simp only [List.length_append, List.length_ofFn]
  have h2 : s.circ.size = (Eq_ Q lam (Ml V P lam) j).circ.length +
      (Fq Q lam (Ml V P lam) (V.qLen lam) (a lam) (Bd V P a lam (D lam)) j).circ.length := by
    have e : ∀ {n : ℕ} (c d : QCircuit n), (c ++ d : QCircuit n).length = c.length + d.length :=
      fun c d => List.length_append
    refine (e _ _).trans ?_
    simp only [onWires, List.length_map]
  have h3 : s.outW.length = Q.evLen lam (a lam j) := by
    show (ansW _).length = _
    unfold ansW
    rw [List.length_ofFn]
  have e1 := Eq_le b lam j
  have e2 := Fq_le b D hD lam j hj
  have e3 : (Eq_ Q lam (Ml V P lam) j).size = (Eq_ Q lam (Ml V P lam) j).w +
      (Eq_ Q lam (Ml V P lam) j).circ.length := rfl
  have e4 : (Fq Q lam (Ml V P lam) (V.qLen lam) (a lam) (Bd V P a lam (D lam)) j).size =
      (Fq Q lam (Ml V P lam) (V.qLen lam) (a lam) (Bd V P a lam (D lam)) j).w +
      (Fq Q lam (Ml V P lam) (V.qLen lam) (a lam) (Bd V P a lam (D lam)) j).circ.length := rfl
  have e5 := (lsm_le b lam j hj).2.2
  have e6 := b.hpk lam
  have e7 := (b.hevl lam (a lam j)).trans (eval_mono b.U (Nat.add_le_add_left (b.ha lam j) lam))
  rw [h1, h2, h3]
  unfold pStep
  simp only [eval_add, eval_mul, eval_ofNat, eval_comp, eval_X]
  omega

include hD in
lemma phat_qpt (hP : ∀ lam, (P lam).Valid) :
    IsQPT (fun lam => phat Q V P a lam (D lam)) := by
  refine ⟨fun lam => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · show ‖WithLp.toLp 2 (psi0 Q V P a lam (D lam))‖ = 1
    have h : nsq (psi0 Q V P a lam (D lam)) = 1 := by
      exact (nsq_lift _ _).trans (nsq_Phi0 (hP lam))
    have h2 : ‖WithLp.toLp 2 (psi0 Q V P a lam (D lam))‖ ^ 2 = 1 := by
      rw [norm_sq_eq_nsq]
      exact h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [h2, one_pow])
  · intro s hs
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hs
    exact nodup_stepL _ _ _ _ _ _ _ _ _
  · have size : ∀ lam, (phat Q V P a lam (D lam)).size ≤
        (pN b + b.R + b.R * pStep b).eval lam := by
      intro lam
      have h1 := NN_le b D hD lam
      have h2 := b.hR lam
      have h3 : ((stepsL Q V P a lam (D lam)).map fun s =>
          s.inW.length + s.circ.size + s.outW.length).sum ≤
            b.R.eval lam * (pStep b).eval lam := by
        refine (List.sum_le_card_nsmul _ ((pStep b).eval lam) fun x hx => ?_).trans ?_
        · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
          obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hs
          exact stepSize_le b D hD lam j.val j.2
        · rw [List.length_map, smul_eq_mul]
          refine Nat.mul_le_mul_right _ ?_
          unfold stepsL
          rw [List.length_ofFn]
          exact h2
      have h4 : (stepsL Q V P a lam (D lam)).length = V.rounds lam := by
        unfold stepsL
        rw [List.length_ofFn]
      show NN Q V P a lam (D lam) + 0 + (stepsL Q V P a lam (D lam)).length +
        ((stepsL Q V P a lam (D lam)).map fun s =>
          s.inW.length + s.circ.size + s.outW.length).sum ≤ _
      simp only [eval_add, eval_mul]
      omega
    exact ⟨_, size⟩
  · refine L35.efficient₂_of_PS _ ?_
    have hv := L35.ps_input
    have hj : L37.PB L35.Ix.z (fun i => i.j) := L35.pb_j
    have hit : L37.PS L35.IxD L35.Ix.z (fun i x => (unpack x.1).getD (2 * i.j + 1) []) :=
      L37.PS.item L35.pb_dom hv (k := fun i => 2 * i.j + 1)
        (L37.PB.add (L37.PB.mul (L37.PB.const _ 2) hj) (L37.PB.const _ 1))
    have g : ∀ k : ℕ, L37.PS L35.IxD L35.Ix.z (fun i x =>
        (unpack ((unpack x.1).getD (2 * i.j + 1) [])).getD k []) := fun k =>
      L37.PS.item L35.pb_dom hit (k := fun _ => k) (L37.PB.const _ k)
    have all := L37.PS.take (L37.PS.append (L37.PS.append (L37.PS.append (g 0) (g 0)) (g 1)) (g 2))
      (fun i => 2 * Q.pkLen i.lam + rct Q i.lam (V.qLen i.lam) i.j)
    exact L37.PS.ite (L37.PBl.const (D := L35.IxD) (z := L35.Ix.z)
      (fun i => decide (i.j < V.rounds i.lam))) all L37.PS.nil |>.congr fun i x => by
        show (if i.j < V.rounds i.lam then _ else _) = _
        simp only [decide_eq_true_eq]
        rfl
  · refine L35.efficient₂_of_PS _ ?_
    have hv := L35.ps_input
    have hj : L37.PB L35.Ix.z (fun i => i.j) := L35.pb_j
    have hit : L37.PS L35.IxD L35.Ix.z (fun i x => (unpack x.1).getD (2 * i.j + 2) []) :=
      L37.PS.item L35.pb_dom hv (k := fun i => 2 * i.j + 2)
        (L37.PB.add (L37.PB.mul (L37.PB.const _ 2) hj) (L37.PB.const _ 2))
    have all := L37.PS.take hit (fun i => Q.evLen i.lam (a i.lam i.j))
    exact L37.PS.ite (L37.PBl.const (D := L35.IxD) (z := L35.Ix.z)
      (fun i => decide (i.j < V.rounds i.lam))) all L37.PS.nil |>.congr fun i x => by
        show (if i.j < V.rounds i.lam then _ else _) = _
        simp only [decide_eq_true_eq]
  · refine ⟨fun lam => (2 * b.K + pRC b + b.U.comp (X + b.B)).eval lam, ⟨_, fun _ => le_rfl⟩,
      fun lam j v => ?_⟩
    simp only [eval_add, eval_mul, eval_ofNat, eval_comp, eval_X]
    constructor
    · show (if j < V.rounds lam then _ else _ : Bits).length ≤ _
      split
      · rename_i hj
        unfold toC
        refine (List.length_take_le _ _).trans ?_
        have h1 := (lsm_le b lam j hj).2.2
        have h2 := b.hpk lam
        omega
      · exact Nat.zero_le _
    · show (if j < V.rounds lam then _ else _ : Bits).length ≤ _
      split
      · refine (List.length_take_le _ _).trans ?_
        have := (b.hevl lam (a lam j)).trans (eval_mono b.U (Nat.add_le_add_left (b.ha lam j) lam))
        omega
      · exact Nat.zero_le _

end Sizes

end TightPQRepetition.Main.Dev.L35Q

namespace TightPQRepetition.Main

open QAlgorithms Matrix TightPQRepetition.Main.Dev.Prob TightPQRepetition.Main.Dev.Rev
  TightPQRepetition.Main.Dev.Circ TightPQRepetition.Main.Dev.C541
  TightPQRepetition.Main.Dev.L35Q

theorem chk_single_copy_completeness (V : Verifier) (hV : V.IsEfficient) (Q : QFHE)
    (hQ : Q.IsValid) (P : ℕ → Strategy) (hP : IsQPT P) (a : ℕ → ℕ → ℕ)
    (ha : ∀ lam, (P lam).HasAnswerLen (a lam)) :
    ∃ Phat : ℕ → Strategy, IsQPT Phat ∧ SameUpToNegl P V Phat (hatV Q.toEncScheme V) := by
  obtain ⟨b⟩ := exists_bnds Q hQ V hV P hP a ha
  have hPv : ∀ lam, (P lam).Valid := hP.1
  obtain ⟨D, hD⟩ := exists_D b hPv
  have hVq : ∀ lam r j as, (V.query lam r j as).length = V.qLen lam j := hV.2.2.2.1
  refine ⟨fun lam => phat Q V P a lam (D lam), phat_qpt b D hD hPv, ?_⟩
  -- the friendliness error
  have hfr := hQ.2.2.2.1.2.2.2
  obtain ⟨μ, hμ, hclose⟩ := hfr (fun lam => (pC b + 5).eval lam) ⟨pC b + 5, fun _ => le_rfl⟩
  refine ⟨fun lam => V.rounds lam * μ lam, ?_, fun lam => ?_⟩
  · exact negligible_mul μ (fun n => (V.rounds n : ℝ)) hμ (fun n => by positivity) b.R _
      (fun n => mul_nonneg (by positivity) (hμ.1 n)) (fun n => le_rfl)
      (fun n => by exact_mod_cast b.hR n)
  have hcl : ∀ j < mm V lam, ∀ r : Qubits (Q.genCoins lam), CloseAt (D lam) Q j r (μ lam) := by
    intro j hj r
    refine hclose lam (Lm Q lam (Ml V P lam) j :: lsm Q lam (V.qLen lam) j) (Ml V P lam)
      (a lam j) (Calg Q lam (Ml V P lam) (V.qLen lam) (a lam) (Bd V P a lam (D lam)) j) ?_ r
    have h1 := Calg_le b D hD lam j hj
    have h2 := (lsm_le b lam j hj).2.1
    refine le_trans (Nat.add_le_add_right (Nat.add_le_add h1 (Nat.succ_le_succ h2)) 2)
      (le_of_eq ?_)
    rw [Polynomial.eval_add, Polynomial.eval_ofNat]
    rfl
  rw [accept_P D (hPv lam) (hVq lam) (ha lam)]
  have hhat : (phat Q V P a lam (D lam)).acceptProb (hatV Q.toEncScheme V) lam =
      avgCoins (V.coins lam) (fun rq =>
        RV Q V P a lam (D lam) rq (V.rounds lam) 0 (psi0 Q V P a lam (D lam)) [] []) := by
    unfold Strategy.acceptProb Strategy.eventProb
    have hcoins : (hatV Q.toEncScheme V).coins lam =
        V.coins lam + rem Q V lam 0 (V.rounds lam) := by
      rw [rem_zero]
      rfl
    rw [hcoins, avgCoins_append]
    refine avgCoins_congr _ fun rq hrq => ?_
    have h := hat_runs Q V P a lam (D lam) rq hrq (V.rounds lam) 0 (by simp) []
      ⟨(phat Q V P a lam (D lam)).init, [], []⟩ [] [] rfl rfl rfl (fun _ => rfl)
      (fun h => absurd rfl h)
    refine Eq.trans (avgCoins_congr _ fun rest _ => ?_) h
    show avgCoins 0 _ = _
    rw [avgCoins_zero', List.nil_append]
    refine Eq.trans ?_ (sum_eq_tree _ _ _ _ _)
    refine Finset.sum_congr rfl fun f _ => ?_
    unfold leafH Strategy.runAgainst
    by_cases hv : (hatV Q.toEncScheme V).verdict lam (rq ++ rest) (transcriptOf
        ((phat Q V P a lam (D lam)).run ((hatV Q.toEncScheme V).query lam (rq ++ rest)) []
          ((phat Q V P a lam (D lam)).outcomeList f))) = true
    · rw [if_pos hv]
      exact (if_pos hv).symm
    · rw [if_neg hv]
      exact (if_neg hv).symm
  rw [hhat]
  refine abs_avg_sub_le _ _ _ _ fun rq _ => ?_
  have hpin : Pinned (fun w => off Q lam (Ml V P lam) (V.qLen lam) (a lam)
      (Bd V P a lam (D lam)) 0 ≤ w.val) (fun _ => false) (psi0 Q V P a lam (D lam)) := by
    unfold psi0
    refine pinned_lift _ _ _ fun w hw hr => ?_
    obtain ⟨i, rfl⟩ := hr
    have h1 : i.val < Ml V P lam := i.2
    have h2 : Ml V P lam ≤ off Q lam (Ml V P lam) (V.qLen lam) (a lam)
        (Bd V P a lam (D lam)) 0 := by
      unfold off
      omega
    have h3 : (rr Q lam (Ml V P lam) (V.qLen lam) (a lam) (Bd V P a lam (D lam)) (mm V lam) 0
        (Nat.zero_le _) i).val = i.val := rfl
    omega
  have hyb := hybrid (Q := Q) (V := V) (P := P) (a := a) (lam := lam) (D := D lam) hQ (hVq lam)
    rq (μ lam) (hμ.1 lam) hcl (V.rounds lam) 0 (by simp) (psi0 Q V P a lam (D lam)) [] [] rfl hpin
    (fun h => absurd rfl h)
  have hred : red (rr Q lam (Ml V P lam) (V.qLen lam) (a lam) (Bd V P a lam (D lam)) (mm V lam)
        0 (Nat.zero_le _)) (psi0 Q V P a lam (D lam)) (psi0 Q V P a lam (D lam)) =
      vecMulVec (Phi0 V P lam) (star (Phi0 V P lam)) := red_lift _ _
  have hn : nsq (psi0 Q V P a lam (D lam)) = 1 := by
    exact (nsq_lift _ _).trans (nsq_Phi0 (hPv lam))
  rw [hn, mul_one] at hyb
  rw [abs_sub_comm]
  unfold val
  rw [← hred]
  exact hyb

end TightPQRepetition.Main
end

theorem solution : type_of% @TightPQRepetition.Main.chk_single_copy_completeness := @TightPQRepetition.Main.chk_single_copy_completeness
