-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.IDX_run
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:04:35.838681+00:00
-- url     : https://prove2.me/submissions/4d2d5af8-1c45-4574-acab-5909d28554ba

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18


set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section

namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma DetRun.refl (s : MState) : DetRun P 0 s s := ⟨fun i hi => absurd hi (by omega), rfl⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Stmt.comp_length (st : Stmt) (base : ℕ) : (st.comp base).length = st.len := by
  induction st generalizing base with
  | ins i => rfl
  | seq a b iha ihb => simp [Stmt.comp, Stmt.len, iha, ihb]
  | loop x y b ih => simp [Stmt.comp, Stmt.len, ih]
  | ite x y a b iha ihb => simp [Stmt.comp, Stmt.len, iha, ihb]; try ring
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Stmt.exec_fin (st : Stmt) (h : st.NoLoop) (s : MState) : Exec st s (st.fin s) (st.steps s) := by
  induction st generalizing s with
  | ins i => exact Exec.ins i s h
  | seq a b iha ihb => exact Exec.seq (iha h.1 s) (ihb h.2 _)
  | loop x y b ih => exact absurd h id
  | ite x y a b iha ihb =>
    unfold Stmt.fin Stmt.steps
    split_ifs with hc
    · exact Exec.iteT hc (iha h.1 _)
    · exact Exec.iteF hc (ihb h.2 _)
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Same.refl (s : MState) : Same s s := ⟨rfl, rfl, rfl, rfl⟩
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
lemma RegFix.refl (s : MState) (S : Finset ℕ) : RegFix s s S := ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Stmt2.comp_length (st : Stmt2) (base : ℕ) : (st.comp base).length = st.len := by
  induction st generalizing base with
  | ins i => rfl
  | seq a b iha ihb => simp [Stmt2.comp, Stmt2.len, iha, ihb]
  | loop x y b ih => simp [Stmt2.comp, Stmt2.len, ih]
  | ite x y a b iha ihb => simp [Stmt2.comp, Stmt2.len, iha, ihb]; try ring
  | iteR r a b iha ihb => simp [Stmt2.comp, Stmt2.len, iha, ihb]; try ring
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Stmt2.exec_fin (st : Stmt2) (h : st.NoLoop) (s : MState) : Exec2 st s (st.fin s) (st.steps s) := by
  induction st generalizing s with
  | ins i => exact Exec2.ins i s h
  | seq a b iha ihb => exact Exec2.seq (iha h.1 s) (ihb h.2 _)
  | loop x y b ih => exact absurd h id
  | ite x y a b iha ihb =>
    unfold Stmt2.fin Stmt2.steps
    split_ifs with hc
    · exact Exec2.iteT hc (iha h.1 _)
    · exact Exec2.iteF hc (ihb h.2 _)
  | iteR r a b iha ihb =>
    unfold Stmt2.fin Stmt2.steps
    split_ifs with hc
    · exact Exec2.iteRT hc (iha h.1 _)
    · exact Exec2.iteRF hc (ihb h.2 _)
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

lemma loop_rule2 {x y : ℕ} {b : Stmt2} (Inv : ℕ → MState → Prop) (T cost : ℕ)
    (hstep : ∀ j < T, ∀ s, Inv j s → ¬ s.core.ptrs x ≤ s.core.ptrs y ∧
      ∃ s1 m, Exec2 b (tick s) s1 m ∧ m ≤ cost ∧ Inv (j + 1) (tick s1))
    (hend : ∀ s, Inv T s → s.core.ptrs x ≤ s.core.ptrs y) :
    ∀ s, Inv 0 s → ∃ sT m, Inv T sT ∧ Exec2 (.loop x y b) s (tick sT) m ∧ m ≤ T * (cost + 2) + 1 := by
  suffices H : ∀ r j, j + r = T → ∀ s, Inv j s →
      ∃ sT m, Inv T sT ∧ Exec2 (.loop x y b) s (tick sT) m ∧ m ≤ r * (cost + 2) + 1 by
    intro s hs; exact H T 0 (by ring) s hs
  intro r
  induction r with
  | zero =>
    intro j hj s hs
    simp only [add_zero] at hj; subst hj
    exact ⟨s, 1, hs, Exec2.loopDone (hend s hs), by simp⟩
  | succ r ih =>
    intro j hj s hs
    obtain ⟨hc, s1, m, hb, hm, hinv⟩ := hstep j (by omega) s hs
    obtain ⟨sT, m', hT, he, hm'⟩ := ih (j + 1) (by omega) (tick s1) hinv
    refine ⟨sT, m + m' + 2, hT, Exec2.loopStep hc hb he, ?_⟩
    nlinarith
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.mono {st : Stmt2} {s : MState} {Q Q' : MState → Prop} {c c' : ℕ} (h : Runs st s Q c)
    (hQ : ∀ s', Q s' → Q' s') (hc : c ≤ c') : Runs st s Q' c' := by
  obtain ⟨s', m, he, hm, hq⟩ := h
  exact ⟨s', m, he, hm.trans hc, hQ s' hq⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.fin {st : Stmt2} (h : st.NoLoop) (s : MState) :
    Runs st s (fun s' => s' = st.fin s) (st.steps s) :=
  ⟨st.fin s, st.steps s, st.exec_fin h s, le_rfl, rfl⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.of_fin {st : Stmt2} (h : st.NoLoop) {s : MState} {Q : MState → Prop} {c : ℕ}
    (hQ : Q (st.fin s)) (hc : st.steps s ≤ c) : Runs st s Q c :=
  (Runs.fin h s).mono (fun s' e => e ▸ hQ) hc
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.ite_t {x y : ℕ} {a b : Stmt2} {s : MState} {Q : MState → Prop} {c : ℕ}
    (hc : s.core.ptrs x ≤ s.core.ptrs y) (ha : Runs a (tick s) Q c) : Runs (.ite x y a b) s Q (c + 1) := by
  obtain ⟨s1, m, he, hm, hq⟩ := ha
  exact ⟨s1, m + 1, Exec2.iteT hc he, by omega, hq⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.ite_f {x y : ℕ} {a b : Stmt2} {s : MState} {Q : MState → Prop} {c : ℕ}
    (hc : ¬ s.core.ptrs x ≤ s.core.ptrs y) (hb : Runs b (tick s) (fun s' => Q (tick s')) c) :
    Runs (.ite x y a b) s Q (c + 2) := by
  obtain ⟨s1, m, he, hm, hq⟩ := hb
  exact ⟨tick s1, m + 2, Exec2.iteF hc he, by omega, hq⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.iteR_t {r : ℕ} {a b : Stmt2} {s : MState} {Q : MState → Prop} {c : ℕ}
    (hc : s.core.regs r ≤ 0) (ha : Runs a (tick s) Q c) : Runs (.iteR r a b) s Q (c + 1) := by
  obtain ⟨s1, m, he, hm, hq⟩ := ha
  exact ⟨s1, m + 1, Exec2.iteRT hc he, by omega, hq⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.iteR_f {r : ℕ} {a b : Stmt2} {s : MState} {Q : MState → Prop} {c : ℕ}
    (hc : ¬ s.core.regs r ≤ 0) (hb : Runs b (tick s) (fun s' => Q (tick s')) c) :
    Runs (.iteR r a b) s Q (c + 2) := by
  obtain ⟨s1, m, he, hm, hq⟩ := hb
  exact ⟨tick s1, m + 2, Exec2.iteRF hc he, by omega, hq⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

lemma Runs.loop {x y : ℕ} {b : Stmt2} (Inv : ℕ → MState → Prop) (T cost : ℕ)
    (hstep : ∀ j < T, ∀ s, Inv j s → ¬ s.core.ptrs x ≤ s.core.ptrs y ∧
      Runs b (tick s) (fun s1 => Inv (j + 1) (tick s1)) cost)
    (hend : ∀ s, Inv T s → s.core.ptrs x ≤ s.core.ptrs y) (s : MState) (h0 : Inv 0 s) :
    Runs (.loop x y b) s (fun s' => ∃ sT, Inv T sT ∧ s' = tick sT) (T * (cost + 2) + 1) := by
  obtain ⟨sT, m, hT, he, hm⟩ := loop_rule2 Inv T cost (fun j hj s hs => by
    obtain ⟨hc, s1, m, he, hm, hi⟩ := hstep j hj s hs
    exact ⟨hc, s1, m, he, hm, hi⟩) hend s h0
  exact ⟨tick sT, m, he, hm, sT, hT, rfl⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

lemma Runs.forLoop {x y : ℕ} {b : Stmt2} (Inv : ℕ → MState → Prop) (N cost : ℕ)
    (hc : ∀ j s, Inv j s → s.core.ptrs x = N ∧ s.core.ptrs y = j)
    (hstep : ∀ j < N, ∀ s, Inv j s → Runs b (tick s) (fun s1 => Inv (j + 1) (tick s1)) cost)
    (s : MState) (h0 : Inv 0 s) :
    Runs (.loop x y b) s (fun s' => ∃ sT, Inv N sT ∧ s' = tick sT) (N * (cost + 2) + 1) := by
  refine Runs.loop Inv N cost (fun j hj s hs => ⟨?_, hstep j hj s hs⟩) (fun s hs => ?_) s h0
  · obtain ⟨h1, h2⟩ := hc j s hs; rw [h1, h2]; push_cast; omega
  · obtain ⟨h1, h2⟩ := hc N s hs; rw [h1, h2]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.ins_seq {i : Instr} {b : Stmt2} (hp : Plain i) {s : MState} {Q : MState → Prop} {c : ℕ}
    (h : Runs b (ains i s) Q c) : Runs (.seq (.ins i) b) s Q (c + 1) := by
  obtain ⟨s', m, he, hm, hq⟩ := h
  exact ⟨s', 1 + m, Exec2.seq (Exec2.ins i s hp) he, by omega, hq⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma tick_ptrs (s : MState) : (tick s).core.ptrs = s.core.ptrs := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma tick_regs (s : MState) : (tick s).core.regs = s.core.regs := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma tick_mem (s : MState) : (tick s).core.mem = s.core.mem := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma FrP.refl (s : MState) (S : Set ℕ) : FrP s s S := ⟨rfl, rfl, rfl, fun _ _ => rfl, rfl, rfl⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma FrP.mono {s t : MState} {S S' : Set ℕ} (h : FrP s t S) (hS : S ⊆ S') : FrP s t S' :=
  ⟨h.intMem, h.mem, h.regs, fun q hq => h.ptrs q (fun h' => hq (hS h')), h.output, h.durations⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.ins_le {i : Instr} {b : Stmt2} (hp : Plain i) {s : MState} {Q : MState → Prop} {c c' : ℕ}
    (h : Runs b (ains i s) Q c) (hc : c + 1 ≤ c') : Runs (.seq (.ins i) b) s Q c' :=
  (Runs.ins_seq hp h).mono (fun _ h => h) hc
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.seq_le {a b : Stmt2} {s : MState} {Q R : MState → Prop} {c1 c2 c : ℕ} (ha : Runs a s Q c1)
    (hb : ∀ s', Q s' → Runs b s' R c2) (hc : c1 + c2 ≤ c) : Runs (.seq a b) s R c :=
  (Runs.seq ha hb).mono (fun _ h => h) hc
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.ins_one {i : Instr} (hp : Plain i) {s : MState} {Q : MState → Prop} {c : ℕ} (h : Q (ains i s))
    (hc : 1 ≤ c) : Runs (.ins i) s Q c := (Runs.ins hp h).mono (fun _ h => h) hc
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Stmt2.steps_le_msteps (st : Stmt2) (s : MState) : st.steps s ≤ st.msteps := by
  induction st generalizing s with
  | ins i => simp [Stmt2.steps, Stmt2.msteps]
  | seq a b iha ihb => simp only [Stmt2.steps, Stmt2.msteps]; exact Nat.add_le_add (iha s) (ihb _)
  | loop x y b ih => simp [Stmt2.steps, Stmt2.msteps]
  | ite x y a b iha ihb =>
    simp only [Stmt2.steps, Stmt2.msteps]
    split_ifs
    · exact (Nat.add_le_add_right (iha _) 1).trans (le_max_left _ _)
    · exact (Nat.add_le_add_right (ihb _) 2).trans (le_max_right _ _)
  | iteR r a b iha ihb =>
    simp only [Stmt2.steps, Stmt2.msteps]
    split_ifs
    · exact (Nat.add_le_add_right (iha _) 1).trans (le_max_left _ _)
    · exact (Nat.add_le_add_right (ihb _) 2).trans (le_max_right _ _)
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma recA_succ (k : ℕ) (p : ℤ) (j : ℕ) : recA k p (j + 1) = recA k p j + (3 * k + 3) := by
  unfold recA; push_cast; ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma recA_le (k : ℕ) (p : ℤ) {j J : ℕ} (h : j ≤ J) : recA k p j ≤ recA k p J := by
  unfold recA
  have : (j : ℤ) * (3 * k + 3) ≤ J * (3 * k + 3) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)
  omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma recA_lt_of {k : ℕ} {p : ℤ} {j K : ℕ} (hj : j < K) (c : ℤ) (hc : c ≤ 3 * k + 2) :
    recA k p j + c < recA k p K := by
  have := recA_le k p (Nat.succ_le_of_lt hj)
  rw [recA_succ] at this; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma l1 (k : ℕ) : (s1 k).length = PRE13a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma PB.mono {X : Op (Qubits n)} {m m' : ℕ} {B B' : ℝ} (h : PB X m B) (hm : m ≤ m') (hB : B ≤ B') :
    PB X m' B' := by
  obtain ⟨c, hX, hb, hs⟩ := h
  exact ⟨c, hX, hb.trans hB, fun R hR => (hs R hR).trans hm⟩
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma gb_eq (L : List ℤ) (i : ℕ) (hi : i < L.length) : L[i]! = L[i] := by
  simp [hi]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma mem_take_succ' (L : List ℤ) (x : ℤ) (i : ℕ) (hi : i < L.length) :
    x ∈ L.take (i + 1) ↔ x ∈ L.take i ∨ L[i]! = x := by
  rw [List.take_succ_eq_append_getElem hi, gb_eq L i hi]
  simp only [List.mem_append, List.mem_singleton, eq_comm]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma app_get (L : List ℤ) (x : ℤ) (i : ℕ) (hi : i < L.length) : (L ++ [x])[i]! = L[i]! := by
  rw [gb_eq _ _ (by simp; omega), gb_eq _ _ hi, List.getElem_append_left]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma app_get_last (L : List ℤ) (x : ℤ) : (L ++ [x])[L.length]! = x := by
  rw [gb_eq _ _ (by simp)]; simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma fm_eq (l : List ℕ) : List.flatMap (fun a : ℕ => ([((a : ℕ) : ℤ)] : List ℤ)) l =
    List.map (fun a : ℕ => ((a : ℕ) : ℤ)) l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, ih]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma sitesL_eq (im : ℤ → ℤ) (q : ℤ) :
    sitesL im q = (List.range (im q).toNat).map (fun r : ℕ => im (q + 1 + r)) := by
  unfold sitesL
  simp
  rw [fm_eq, List.map_map]; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma sitesL_len (im : ℤ → ℤ) (q : ℤ) : (sitesL im q).length = (im q).toNat := by
  rw [sitesL_eq]; simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma sitesL_get (im : ℤ → ℤ) (q : ℤ) (r : ℕ) (hr : r < (im q).toNat) :
    (sitesL im q)[r]! = im (q + 1 + r) := by
  rw [gb_eq _ _ (by rw [sitesL_len]; exact hr)]
  simp only [sitesL_eq, List.getElem_map, List.getElem_range]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m1 (k : ℕ) : (t1 k).length = PRE18a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m2 (k : ℕ) : (t2 k).length = 1 := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.zero (j : ℕ) : WordRep (ι := ι) j (fun _ => 0) := ⟨fun _ => 0, fun _ => by simp⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.add {j : ℕ} {F G : Finset ι → ℂ} (hF : WordRep j F) (hG : WordRep j G) :
    WordRep j (fun Y => F Y + G Y) := by
  obtain ⟨c, hc⟩ := hF; obtain ⟨d, hd⟩ := hG
  exact ⟨fun w => c w + d w, fun Y => by beta_reduce; rw [hc, hd, Finset.sum_add_distrib]⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.neg {j : ℕ} {F : Finset ι → ℂ} (hF : WordRep j F) : WordRep j (fun Y => -F Y) := by
  obtain ⟨c, hc⟩ := hF
  exact ⟨fun w => -c w, fun Y => by beta_reduce; rw [hc, Finset.sum_neg_distrib]⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.sub {j : ℕ} {F G : Finset ι → ℂ} (hF : WordRep j F) (hG : WordRep j G) :
    WordRep j (fun Y => F Y - G Y) := by
  have := hF.add hG.neg; simpa [sub_eq_add_neg] using this
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {ι : Type*} [DecidableEq ι]
lemma WordRep.mul {i j : ℕ} {F G : Finset ι → ℂ} (hF : WordRep i F) (hG : WordRep j G) :
    WordRep (i + j) (fun Y => F Y * G Y) := by
  obtain ⟨c, hc⟩ := hF; obtain ⟨d, hd⟩ := hG
  refine ⟨fun w => c (fun l => w (Fin.castAdd j l)) * d (fun l => w (Fin.natAdd i l)), fun Y => ?_⟩
  beta_reduce
  rw [hc, hd, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_bij' (fun p _ => Fin.append p.1 p.2)
    (fun w _ => ((fun l => w (Fin.castAdd j l)), (fun l => w (Fin.natAdd i l)))) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
    intro l
    refine Fin.addCases (fun a => ?_) (fun b => ?_) l
    · rw [Fin.append_left]; exact hp.1 a
    · rw [Fin.append_right]; exact hp.2 b
  · intro w hw
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hw ⊢
    exact ⟨fun l => hw _, fun l => hw _⟩
  · intro p _
    ext l <;> simp
  · intro w _
    exact Fin.append_castAdd_natAdd
  · intro p _
    simp
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (T : Finset V) (root : V)
  (b : ℕ)
variable {adj T root b}
@[simp] lemma toFinset_snoc (l : List V) (f : V) : (l ++ [f]).toFinset = insert f l.toFinset := by
  ext x; simp [or_comm]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma IDXZ_run (t : MState) (n : ℕ) (SC : ℤ) (h0 : t.core.ptrs 0 = n) (h850 : t.core.ptrs 850 = SC) (h10 : t.core.ptrs 10 = 0) :
    Runs IDXZ t (fun u => FrI t u {874, 875} ∧
      ∀ a, u.intMem a = if SC ≤ a ∧ a < SC + n then 0 else t.intMem a) (n * 5 + 3) := by
  show Runs (.seq (pcp 874 850) (.seq (ps 875 0) (.loop 0 875 (sq [ist 874 10, pin 874, pin 875])))) _ _ _
  refine Runs.ins_le (i := .core (.pcopy 874 850)) trivial ?_ (c := 1 + (n * (3 + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.pset 875 0)) trivial ?_ (c := (n * (3 + 2) + 1)) (by omega)
  set t2 := ains (.core (.pset 875 0)) (ains (.core (.pcopy 874 850)) t) with ht2
  let Inv : ℕ → MState → Prop := fun i u => FrI t u {874, 875} ∧ u.core.ptrs 874 = SC + i ∧
    u.core.ptrs 875 = i ∧ ∀ a, u.intMem a = if SC ≤ a ∧ a < SC + i then 0 else t.intMem a
  have hI0 : Inv 0 t2 := by
    refine ⟨⟨by simp [ht2], by simp [ht2], fun q hq => ?_⟩, by simp [ht2, h850], by simp [ht2], fun a => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      simp [ht2, Function.update_apply, hq.1, hq.2]
    · simp [ht2]
  refine (Runs.forLoop (x := 0) (y := 875) (b := sq [ist 874 10, pin 874, pin 875]) Inv n 3
    (fun i u hu => ⟨by rw [hu.1.2.2 0 (by decide), h0], hu.2.2.1⟩) (fun i hi u hu => ?_) t2 hI0).mono
    (fun u hu => ?_) le_rfl
  · obtain ⟨⟨um, ur, up⟩, u874, u875, ui⟩ := hu
    refine Runs.of_fin (by simp [sq, Stmt2.NoLoop, Plain]) ?_ (by simp [sq, Stmt2.steps])
    simp only [sq, Stmt2.fin, ist, pin, ains_istore, ains_pinc, tick]
    refine ⟨⟨um, ur, fun q hq => ?_⟩, ?_, ?_, fun a => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      simp [Function.update_apply, hq.1, hq.2, up q]
    · simp [Function.update_apply, u874]; ring
    · simp [Function.update_apply, u875]
    · have e10 : u.core.ptrs 10 = 0 := by rw [up 10 (by decide), h10]
      simp only [Function.update_apply, u874, e10, ui a]
      split_ifs with h1 h2 h2 <;> first | rfl | (push_cast at *; omega)
  · obtain ⟨sT, ⟨hf, -, -, hi⟩, rfl⟩ := hu
    exact ⟨⟨hf.1, hf.2.1, fun q hq => by rw [tick_ptrs, hf.2.2 q hq]⟩, fun a => by rw [tick_intMem, hi a]⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma Exec2.sq_app18 : ∀ (l1 l2 : List Stmt2) {s s1 s2 : MState} {m1 m2 : ℕ}, l1 ≠ [] → l2 ≠ [] →
    Exec2 (sq l1) s s1 m1 → Exec2 (sq l2) s1 s2 m2 → Exec2 (sq (l1 ++ l2)) s s2 (m1 + m2)
  | [], _, _, _, _, _, _, h, _, _, _ => absurd rfl h
  | [a], b :: l2, _, _, _, _, _, _, _, h1, h2 => Exec2.seq h1 h2
  | [a], [], _, _, _, _, _, _, h, _, _ => absurd rfl h
  | a :: b :: t, l2, _, _, _, _, _, _, hl2, h1, h2 => by
    change Exec2 (.seq a (sq (b :: t))) _ _ _ at h1
    cases h1 with
    | seq ha hb =>
      have := Exec2.sq_app18 (b :: t) l2 (by simp) hl2 hb h2
      rw [Nat.add_assoc]
      exact Exec2.seq ha this
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma Runs.sq_app18 {l1 l2 : List Stmt2} (h1 : l1 ≠ []) (h2 : l2 ≠ []) {s : MState} {Q R : MState → Prop}
    {c1 c2 c : ℕ} (ha : Runs (sq l1) s Q c1) (hb : ∀ s', Q s' → Runs (sq l2) s' R c2) (hc : c1 + c2 ≤ c) :
    Runs (sq (l1 ++ l2)) s R c := by
  obtain ⟨s1, m1, he1, hm1, hq1⟩ := ha
  obtain ⟨s2, m2, he2, hm2, hq2⟩ := hb s1 hq1
  exact ⟨s2, m1 + m2, Exec2.sq_app18 l1 l2 h1 h2 he1 he2, by omega, hq2⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma entJ18_succ (k j : ℕ) (im : ℤ → ℤ) (mem : ℤ → ℝ) (p x : ℤ) :
    entJ18 k (j + 1) im mem p x = entJ18 k j im mem p x ++
      (if actR k mem p j ∧ x ∈ sitesL im (recA k p j) then [j] else []) := by
  unfold entJ18; rw [List.range_succ, List.filter_append]
  congr 1
  by_cases h : actR k mem p j ∧ x ∈ sitesL im (recA k p j) <;> simp [h]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma cntJ18_succ (k j : ℕ) (im : ℤ → ℤ) (mem : ℤ → ℝ) (p x : ℤ) :
    cntJ18 k (j + 1) im mem p x = cntJ18 k j im mem p x +
      (if actR k mem p j ∧ x ∈ sitesL im (recA k p j) then 1 else 0) := by
  unfold cntJ18; rw [entJ18_succ]; split_ifs <;> simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma entL18_succ (k j : ℕ) (im : ℤ → ℤ) (mem : ℤ → ℝ) (p x : ℤ) :
    entL18 k (j + 1) im mem p x = entL18 k j im mem p x ++
      (if actR k mem p j ∧ x ∈ sitesL im (recA k p j) then [recA k p j] else []) := by
  unfold entL18; rw [entJ18_succ]; split_ifs <;> simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma entL18_len (k j : ℕ) (im : ℤ → ℤ) (mem : ℤ → ℝ) (p x : ℤ) :
    (entL18 k j im mem p x).length = cntJ18 k j im mem p x := by simp [entL18, cntJ18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma cntJ18_zero (k : ℕ) (im : ℤ → ℤ) (mem : ℤ → ℝ) (p x : ℤ) : cntJ18 k 0 im mem p x = 0 := by
  simp [cntJ18, entJ18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma cntJ18_mono (k : ℕ) (im : ℤ → ℤ) (mem : ℤ → ℝ) (p x : ℤ) {j j' : ℕ} (h : j ≤ j') :
    cntJ18 k j im mem p x ≤ cntJ18 k j' im mem p x := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [cntJ18_succ]; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma wf_lt18 {n k : ℕ} {im : ℤ → ℤ} {q : ℤ} (hw : RecWF18 n k im q) (r r' : ℤ) (h0 : 0 ≤ r)
    (h : r < r') (h' : r' < im q) : im (q + 1 + r) < im (q + 1 + r') := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ, r' = r + 1 + g := ⟨(r' - r - 1).toNat, by omega⟩
  subst hg
  induction g with
  | zero => simpa using hw.2.2.2 r h0 (by omega)
  | succ g ih =>
    have h1 := ih (by omega) (by omega)
    have h2 := hw.2.2.2 (r + 1 + g) (by omega) (by push_cast at h' ⊢; omega)
    push_cast at h2 ⊢
    rw [show r + 1 + (g + 1 : ℤ) = r + 1 + g + 1 by ring]; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma site_notin_take18 {n k : ℕ} {im : ℤ → ℤ} {q : ℤ} (hw : RecWF18 n k im q) (r : ℕ)
    (hr : r < (im q).toNat) : im (q + 1 + r) ∉ (sitesL im q).take r := by
  intro hm
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hm
  rw [List.getElem_take] at he
  have hi' : i < r := by simp at hi; omega
  have hl : i < (sitesL im q).length := by rw [sitesL_len]; omega
  have e2 : (sitesL im q)[i] = im (q + 1 + i) := by simp only [sitesL_eq, List.getElem_map, List.getElem_range]
  rw [e2] at he
  have := wf_lt18 hw i r (by positivity) (by exact_mod_cast hi') (by omega)
  omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma sitesL_take_full18 (im : ℤ → ℤ) (q : ℤ) : (sitesL im q).take (im q).toNat = sitesL im q :=
  List.take_of_length_le (by rw [sitesL_len])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma RECpre_fin (y : MState) :
    let u := RECpre.fin y
    let a := y.core.ptrs 871 + y.core.ptrs 18 - 1 - 1
    u.intMem = y.intMem ∧ u.core.mem = y.core.mem ∧ (∀ q, q ≠ 873 → u.core.ptrs q = y.core.ptrs q) ∧
    (∀ r, r ≠ 874 → r ≠ 875 → r ≠ 876 → r ≠ 877 → u.core.regs r = y.core.regs r) ∧
    u.core.regs 876 = y.core.mem a * y.core.mem a + y.core.mem (a + 1) * y.core.mem (a + 1) := by
  intro u a
  have E : u = RECpre.fin y := rfl
  simp only [RECpre, sq, Stmt2.fin, pin, pde, pad, rld, rmu, rad] at E
  refine ⟨by rw [E]; simp, by rw [E]; simp, fun q hq => by rw [E]; simp [Function.update_apply, hq],
    fun r a1 a2 a3 a4 => by rw [E]; simp [Function.update_apply, a1, a2, a3, a4], ?_⟩
  rw [E]; simp [Function.update_apply, a]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma RECS_run (t : MState) (k K c : ℕ) (body : Stmt2) (p : ℤ) (IM : ℕ → (ℤ → ℤ) → Prop)
    (h12 : t.core.ptrs 12 = p) (h14 : t.core.ptrs 14 = K) (h18 : t.core.ptrs 18 = 3 * k + 3)
    (h0 : IM 0 t.intMem)
    (hin : ∀ j < K, actR k t.core.mem p j → ∀ u : MState, IM j u.intMem → u.core.mem = t.core.mem →
      u.core.ptrs 871 = recA k p j → u.core.ptrs 876 = u.intMem (recA k p j) → u.core.ptrs 877 = 0 →
      u.core.ptrs 878 = recA k p j + 1 → (∀ q, q ∉ RECSp → u.core.ptrs q = t.core.ptrs q) →
      Runs (.loop 876 877 body) u (fun w => IM (j + 1) w.intMem ∧ FrI u w INNp) (k * (c + 2) + 1))
    (hsk : ∀ j < K, ¬ actR k t.core.mem p j → ∀ im, IM j im → IM (j + 1) im) :
    Runs (RECS body) t (fun w => IM K w.intMem ∧ w.core.mem = t.core.mem ∧
      (∀ r, r ≠ 874 → r ≠ 875 → r ≠ 876 → r ≠ 877 → w.core.regs r = t.core.regs r) ∧
      (∀ q, q ∉ RECSp → w.core.ptrs q = t.core.ptrs q)) (K * (k * (c + 2) + 20) + 4) := by
  show Runs (.seq (pcp 871 12) (.seq (pin 871) (.seq (ps 870 0) (.loop 14 870 (RECb body))))) _ _ _
  refine Runs.ins_le (i := .core (.pcopy 871 12)) trivial ?_ (c := 2 + (K * ((k * (c + 2) + 18) + 2) + 1)) (by ring_nf; omega)
  refine Runs.ins_le (i := .core (.pinc 871)) trivial ?_ (c := 1 + (K * ((k * (c + 2) + 18) + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.pset 870 0)) trivial ?_ (c := (K * ((k * (c + 2) + 18) + 2) + 1)) (by omega)
  set t2 := ains (.core (.pset 870 0)) (ains (.core (.pinc 871)) (ains (.core (.pcopy 871 12)) t)) with ht2
  let Inv : ℕ → MState → Prop := fun j u => IM j u.intMem ∧ u.core.mem = t.core.mem ∧
    (∀ r, r ≠ 874 → r ≠ 875 → r ≠ 876 → r ≠ 877 → u.core.regs r = t.core.regs r) ∧
    (∀ q, q ∉ RECSp → u.core.ptrs q = t.core.ptrs q) ∧ u.core.ptrs 871 = recA k p j ∧ u.core.ptrs 870 = j
  have hI0 : Inv 0 t2 := by
    refine ⟨by simpa [ht2] using h0, by simp [ht2], fun r _ _ _ _ => by simp [ht2], fun q hq => ?_,
      by simp [ht2, h12, recA], by simp [ht2]⟩
    simp only [RECSp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    simp [ht2, Function.update_apply, hq.1, hq.2.1]
  refine (Runs.forLoop (x := 14) (y := 870) (b := RECb body) Inv K (k * (c + 2) + 18)
    (fun i u hu => ⟨by rw [hu.2.2.2.1 14 (by simp [RECSp]), h14], hu.2.2.2.2.2⟩) (fun j hj u hu => ?_) t2 hI0).mono
    (fun u hu => ?_) le_rfl
  · obtain ⟨uI, um, ur, up, u871, u870⟩ := hu
    have e18 : (tick u).core.ptrs 18 = 3 * k + 3 := by rw [tick_ptrs, up 18 (by simp [RECSp]), h18]
    obtain ⟨c1, c2, c3, c4, c5⟩ := RECpre_fin (tick u)
    set v := RECpre.fin (tick u) with hv
    have ea : (tick u).core.ptrs 871 + (tick u).core.ptrs 18 - 1 - 1 = recA k p j + 3 * k + 1 := by
      rw [e18, tick_ptrs, u871]; ring
    rw [ea, tick_mem, um, show recA k p j + 3 * (k : ℤ) + 1 + 1 = recA k p j + 3 * k + 2 by ring] at c5
    have v871 : v.core.ptrs 871 = recA k p j := by rw [c3 871 (by decide), tick_ptrs, u871]
    have v870 : v.core.ptrs 870 = j := by rw [c3 870 (by decide), tick_ptrs, u870]
    have vm : v.core.mem = t.core.mem := by rw [c2, tick_mem, um]
    have vp : ∀ q, q ∉ RECSp → v.core.ptrs q = t.core.ptrs q := fun q hq => by
      rw [c3 q (by intro h; subst h; simp [RECSp] at hq), tick_ptrs, up q hq]
    have vr : ∀ r, r ≠ 874 → r ≠ 875 → r ≠ 876 → r ≠ 877 → v.core.regs r = t.core.regs r := fun r a1 a2 a3 a4 => by
      rw [c4 r a1 a2 a3 a4, tick_regs, ur r a1 a2 a3 a4]
    
    let P : MState → Prop := fun w => IM (j + 1) w.intMem ∧ w.core.mem = t.core.mem ∧
      (∀ r, r ≠ 874 → r ≠ 875 → r ≠ 876 → r ≠ 877 → w.core.regs r = t.core.regs r) ∧
      (∀ q, q ∉ RECSp → w.core.ptrs q = t.core.ptrs q) ∧ w.core.ptrs 871 = recA k p j ∧ w.core.ptrs 870 = j
    have hT : Runs (sq [.iteR 876 skp (sq [ild 876 871, ps 877 0, pcp 878 871, pin 878, .loop 876 877 body]),
        pad 871 871 18, pin 870]) v (fun w => Inv (j + 1) (tick w)) (k * (c + 2) + 9) := by
      show Runs (.seq _ (.seq (pad 871 871 18) (pin 870))) _ _ _
      refine Runs.seq_le (Q := P) ?_ (fun w hw => ?_) (c1 := k * (c + 2) + 7) (c2 := 2) (by omega)
      · by_cases hA : actR k t.core.mem p j
        · have hc : ¬ v.core.regs 876 ≤ 0 := by rw [c5]; exact hA
          refine (Runs.iteR_f hc ?_).mono (fun w hw => hw) (by omega : k * (c + 2) + 5 + 2 ≤ _)
          show Runs (.seq (ild 876 871) (.seq (ps 877 0) (.seq (pcp 878 871) (.seq (pin 878) (.loop 876 877 body))))) _ _ _
          refine Runs.ins_le (i := .integerLoad 876 871) trivial ?_ (c := 3 + (k * (c + 2) + 1)) (by omega)
          refine Runs.ins_le (i := .core (.pset 877 0)) trivial ?_ (c := 2 + (k * (c + 2) + 1)) (by omega)
          refine Runs.ins_le (i := .core (.pcopy 878 871)) trivial ?_ (c := 1 + (k * (c + 2) + 1)) (by omega)
          refine Runs.ins_le (i := .core (.pinc 878)) trivial ?_ (c := (k * (c + 2) + 1)) (by omega)
          set v2 := ains (.core (.pinc 878)) (ains (.core (.pcopy 878 871))
            (ains (.core (.pset 877 0)) (ains (.integerLoad 876 871) (tick v)))) with hv2
          have v2i : v2.intMem = u.intMem := by rw [hv2]; simp [c1]
          have v2p : ∀ q, q ≠ 876 → q ≠ 877 → q ≠ 878 → v2.core.ptrs q = v.core.ptrs q := by
            intro q a1 a2 a3; rw [hv2]; simp [Function.update_apply, a1, a2, a3]
          refine (hin j hj hA v2 (by rw [v2i]; exact uI) (by rw [hv2]; simpa using vm)
            (by rw [v2p 871 (by decide) (by decide) (by decide), v871])
            (by rw [hv2]; simp [v871, c1]) (by rw [hv2]; simp) (by rw [hv2]; simp [v871])
            (fun q hq => ?_)).mono (fun w hw => ?_) le_rfl
          · rw [v2p q (by intro h; subst h; simp [RECSp] at hq) (by intro h; subst h; simp [RECSp] at hq)
              (by intro h; subst h; simp [RECSp] at hq), vp q hq]
          · obtain ⟨wI, wm, wr, wp⟩ := hw
            have hreg : v2.core.regs = v.core.regs := by rw [hv2]; simp
            have hnot : ∀ q, q ∉ INNp → w.core.ptrs q = v.core.ptrs q := fun q hq => by
              rw [wp q hq]; simp only [INNp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
              exact v2p q hq.1 hq.2.1 hq.2.2.1
            refine ⟨by rw [tick_intMem]; exact wI, by rw [tick_mem, wm, hv2]; simpa using vm,
              fun r a1 a2 a3 a4 => by rw [tick_regs, wr, hreg, vr r a1 a2 a3 a4], fun q hq => ?_,
              by rw [tick_ptrs, hnot 871 (by decide), v871], by rw [tick_ptrs, hnot 870 (by decide), v870]⟩
            rw [tick_ptrs, ← vp q hq]
            refine hnot q ?_
            intro h; simp only [INNp, Finset.mem_insert, Finset.mem_singleton] at h
            simp only [RECSp, Finset.mem_insert, Finset.mem_singleton] at hq; omega
        · have hc : v.core.regs 876 ≤ 0 := by rw [c5]; exact not_not.1 hA
          refine (Runs.iteR_t hc (Runs.ins_one (i := .core (.pcopy 0 0)) trivial ?_ le_rfl)).mono (fun w hw => hw) (by omega)
          refine ⟨by simp [c1]; exact hsk j hj hA _ uI, by simpa using vm, fun r a1 a2 a3 a4 => by simpa using vr r a1 a2 a3 a4,
            fun q hq => ?_, by simp [Function.update_apply, v871], by simp [Function.update_apply, v870]⟩
          simp only [ains_pcopy, tick, Function.update_apply]
          split_ifs with h
          · subst h; simpa using vp 0 (by simp [RECSp])
          · exact vp q hq
      · obtain ⟨wI, wm, wr, wp, w871, w870⟩ := hw
        refine Runs.of_fin (by simp [sq, Stmt2.NoLoop, Plain]) ?_ (by simp [sq, Stmt2.steps])
        simp only [sq, Stmt2.fin, pad, pin, ains_padd, ains_pinc, tick]
        have w18 : w.core.ptrs 18 = 3 * k + 3 := by rw [wp 18 (by simp [RECSp]), h18]
        refine ⟨wI, wm, wr, fun q hq => ?_, ?_, ?_⟩
        · have a1 : q ≠ 870 := by intro h; subst h; simp [RECSp] at hq
          have a2 : q ≠ 871 := by intro h; subst h; simp [RECSp] at hq
          simp [Function.update_apply, a1, a2, wp q hq]
        · simp [Function.update_apply, w871, w18, recA_succ]
        · simp [Function.update_apply, w870]
    have := Runs.sq_app18 (l1 := [pad 873 871 18, pde 873, pde 873, rld 874 873, pin 873, rld 875 873,
      rmu 876 874 874, rmu 877 875 875, rad 876 876 877])
      (l2 := [.iteR 876 skp (sq [ild 876 871, ps 877 0, pcp 878 871, pin 878, .loop 876 877 body]),
        pad 871 871 18, pin 870]) (by simp) (by simp)
      (Runs.of_fin (st := RECpre) (s := tick u) (Q := fun w => w = v)
        (by simp [RECpre, sq, Stmt2.NoLoop, Plain]) rfl
        ((Stmt2.steps_le_msteps _ _).trans (by simp [RECpre, sq, Stmt2.msteps] : RECpre.msteps ≤ 9)))
      (fun w hw => hw ▸ hT) (le_refl (9 + (k * (c + 2) + 9)))
    exact this.mono (fun w hw => hw) (by omega)
  · obtain ⟨sT, ⟨uI, um, ur, up, -, -⟩, rfl⟩ := hu
    exact ⟨uI, um, ur, fun q hq => by rw [tick_ptrs, up q hq]⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma CNTs_fin (y : MState) :
    let u := CNTs.fin y
    let x := y.intMem (y.core.ptrs 878)
    u.intMem = Function.update y.intMem (y.core.ptrs 850 + x) (y.intMem (y.core.ptrs 850 + x) + 1) ∧
    u.core.mem = y.core.mem ∧ u.core.regs = y.core.regs ∧
    (∀ q, q ≠ 877 → q ≠ 878 → q ≠ 879 → q ≠ 880 → q ≠ 881 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 877 = y.core.ptrs 877 + 1 ∧ u.core.ptrs 878 = y.core.ptrs 878 + 1 := by
  intro u x
  have E : u = CNTs.fin y := rfl
  simp only [CNTs, sq, Stmt2.fin, pin, pad, ild, ist] at E
  refine ⟨by rw [E]; simp [Function.update_apply, x], by rw [E]; simp, by rw [E]; simp,
    fun q a1 a2 a3 a4 a5 => by rw [E]; simp [Function.update_apply, a1, a2, a3, a4, a5],
    by rw [E]; simp [Function.update_apply], by rw [E]; simp [Function.update_apply]⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma FILs_fin (y : MState) :
    let u := FILs.fin y
    let x := y.intMem (y.core.ptrs 878)
    let c := y.intMem (y.core.ptrs 850 + x)
    let b := y.intMem (y.core.ptrs 851 + x)
    u.intMem = Function.update (Function.update y.intMem (b + c) (y.core.ptrs 871)) (y.core.ptrs 850 + x) (c + 1) ∧
    u.core.mem = y.core.mem ∧ u.core.regs = y.core.regs ∧
    (∀ q, q ≠ 877 → q ≠ 878 → q ≠ 879 → q ≠ 880 → q ≠ 881 → q ≠ 882 → q ≠ 883 →
      u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 877 = y.core.ptrs 877 + 1 ∧ u.core.ptrs 878 = y.core.ptrs 878 + 1 := by
  intro u x c b
  have E : u = FILs.fin y := rfl
  simp only [FILs, sq, Stmt2.fin, pin, pad, ild, ist] at E
  refine ⟨by rw [E]; simp [Function.update_apply, x, c, b], by rw [E]; simp, by rw [E]; simp,
    fun q a1 a2 a3 a4 a5 a6 a7 => by rw [E]; simp [Function.update_apply, a1, a2, a3, a4, a5, a6, a7],
    by rw [E]; simp [Function.update_apply], by rw [E]; simp [Function.update_apply]⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma CNTs_steps (y : MState) : CNTs.steps y ≤ 7 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [CNTs, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma FILs_steps (y : MState) : FILs.steps y ≤ 11 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [FILs, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma CNTs_noLoop : CNTs.NoLoop := by simp [CNTs, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma FILs_noLoop : FILs.NoLoop := by simp [FILs, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma take_mem_succ18 {im : ℤ → ℤ} {q : ℤ} (r : ℕ) (hr : r < (im q).toNat) (x : ℤ) :
    x ∈ (sitesL im q).take (r + 1) ↔ x ∈ (sitesL im q).take r ∨ im (q + 1 + r) = x := by
  rw [mem_take_succ' _ x r (by rw [sitesL_len]; exact hr), sitesL_get im q r hr]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma CNTin_run (u : MState) (n k j : ℕ) (im0 : ℤ → ℤ) (mem0 : ℤ → ℝ) (p SC : ℤ)
    (hA : actR k mem0 p j) (hwf : RecWF18 n k im0 (recA k p j)) (hq : recA k p j + 1 + 2 * k < SC)
    (hI : IMc18 n k im0 mem0 p SC j u.intMem) (h850 : u.core.ptrs 850 = SC)
    (h876 : u.core.ptrs 876 = u.intMem (recA k p j)) (h877 : u.core.ptrs 877 = 0)
    (h878 : u.core.ptrs 878 = recA k p j + 1) :
    Runs (.loop 876 877 CNTs) u (fun w => IMc18 n k im0 mem0 p SC (j + 1) w.intMem ∧ FrI u w INNp)
      (k * (7 + 2) + 1) := by
  set q := recA k p j with hqd
  have hsz : u.intMem q = im0 q := hI.2 q (Or.inl (by omega))
  have w0 := hwf.1
  have wk := hwf.2.1
  set N := (im0 q).toNat with hN
  have hNz : (N : ℤ) = im0 q := by rw [hN]; omega
  let Inv : ℕ → MState → Prop := fun r w => FrI u w {877, 878, 879, 880, 881} ∧ w.core.ptrs 877 = r ∧ w.core.ptrs 878 = q + 1 + r ∧
    (∀ x : ℤ, 0 ≤ x → x < n → w.intMem (SC + x) = cntJ18 k j im0 mem0 p x +
      (if x ∈ (sitesL im0 q).take r then 1 else 0)) ∧ (∀ a, (a < SC ∨ SC + n ≤ a) → w.intMem a = im0 a)
  have h0 : Inv 0 u := ⟨⟨rfl, rfl, fun _ _ => rfl⟩, h877, by rw [h878]; ring,
    fun x h1 h2 => by simp [hI.1 x h1 h2], hI.2⟩
  refine (Runs.forLoop (x := 876) (y := 877) (b := CNTs) Inv N 7
    (fun r w hw => ⟨by rw [hw.1.2.2 876 (by simp), h876, hsz, hNz], hw.2.1⟩)
    (fun r hr w hw => ?_) u h0).mono (fun w hw => ?_) (by
      have : N ≤ k := by omega
      nlinarith)
  · obtain ⟨⟨wm, wr, wp⟩, w877, w878, wc, wo⟩ := hw
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := CNTs_fin (tick w)
    refine Runs.of_fin CNTs_noLoop ?_ (CNTs_steps _)
    have hr' : (r : ℤ) < im0 q := by omega
    have hsig : w.intMem (q + 1 + r) = im0 (q + 1 + r) := wo _ (Or.inl (by omega))
    obtain ⟨s0, s1, -, -⟩ := hwf.2.2.1 r (by positivity) hr'
    set σ := im0 (q + 1 + r) with hσ
    have e850 : w.core.ptrs 850 = SC := by rw [wp 850 (by simp), h850]
    have hx : (tick w).intMem ((tick w).core.ptrs 878) = σ := by rw [tick_intMem, tick_ptrs, w878, hsig]
    rw [hx, tick_ptrs, e850, tick_intMem] at c1
    have hnot := site_notin_take18 hwf r (by omega)
    refine ⟨⟨by rw [tick_mem, c2, tick_mem, wm], by rw [tick_regs, c3, tick_regs, wr], fun a ha => ?_⟩,
      by rw [tick_ptrs, c5, tick_ptrs, w877]; push_cast; ring, by rw [tick_ptrs, c6, tick_ptrs, w878]; push_cast; ring,
      fun x h1 h2 => ?_, fun a ha => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      rw [tick_ptrs, c4 a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2, tick_ptrs, wp a (by simp; omega)]
    · have hm := take_mem_succ18 (im := im0) (q := q) r (by omega) x
      rw [tick_intMem, c1, Function.update_apply]
      by_cases hxs : x = σ
      · rw [if_pos (by rw [hxs]), hxs, wc σ s0 s1, if_neg hnot]
        rw [hxs] at hm
        rw [if_pos (hm.2 (Or.inr rfl))]; simp
      · rw [if_neg (by omega), wc x h1 h2]
        have : im0 (q + 1 + r) ≠ x := fun h => hxs h.symm
        simp [hm, this]
    · rw [tick_intMem, c1, Function.update_apply, if_neg (by omega), wo a ha]
  · obtain ⟨sT, ⟨⟨wm, wr, wp⟩, -, -, wc, wo⟩, rfl⟩ := hw
    refine ⟨⟨fun x h1 h2 => ?_, fun a ha => by rw [tick_intMem, wo a ha]⟩, wm, wr, fun a ha => ?_⟩
    swap
    · simp only [INNp, Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      rw [tick_ptrs, wp a (by simp; omega)]
    rw [tick_intMem, wc x h1 h2, sitesL_take_full18, cntJ18_succ]
    by_cases hx : x ∈ sitesL im0 q <;> simp [hx, hA, hqd]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma blk18 (x y d i c : ℤ) (hi0 : 0 ≤ i) (hid : i < d) (hc0 : 0 ≤ c) (hcd : c < d) (hxy : x ≠ y) :
    x * d + i ≠ y * d + c := by
  rcases lt_or_gt_of_ne hxy with h | h
  · have : (x + 1) * d ≤ y * d := mul_le_mul_of_nonneg_right (by omega) (by omega)
    nlinarith
  · have : (y + 1) * d ≤ x * d := mul_le_mul_of_nonneg_right (by omega) (by omega)
    nlinarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma FILin_run (u : MState) (n k d K j : ℕ) (im0 : ℤ → ℤ) (mem0 : ℤ → ℝ) (p SC SB LST : ℤ) (hj : j < K)
    (hA : actR k mem0 p j) (hwf : RecWF18 n k im0 (recA k p j)) (hq : recA k p j + 1 + 2 * k < SC)
    (hSB : SB = SC + n) (hLST : LST = SB + n)
    (hdeg : ∀ x : ℤ, 0 ≤ x → x < n → cntJ18 k K im0 mem0 p x ≤ d)
    (hI : IMf18 n k d im0 mem0 p SC SB LST j u.intMem) (h850 : u.core.ptrs 850 = SC)
    (h851 : u.core.ptrs 851 = SB) (h871 : u.core.ptrs 871 = recA k p j)
    (h876 : u.core.ptrs 876 = u.intMem (recA k p j)) (h877 : u.core.ptrs 877 = 0)
    (h878 : u.core.ptrs 878 = recA k p j + 1) :
    Runs (.loop 876 877 FILs) u (fun w => IMf18 n k d im0 mem0 p SC SB LST (j + 1) w.intMem ∧ FrI u w INNp)
      (k * (11 + 2) + 1) := by
  set q := recA k p j with hqd
  have hsz : u.intMem q = im0 q := hI.2 q (by omega)
  have w0 := hwf.1
  have wk := hwf.2.1
  set N := (im0 q).toNat with hN
  have hNz : (N : ℤ) = im0 q := by rw [hN]; omega
  have hcb : ∀ r : ℕ, ∀ x : ℤ, 0 ≤ x → x < n →
      cntJ18 k j im0 mem0 p x + (if x ∈ (sitesL im0 q).take r then 1 else 0) ≤ d := by
    intro r x h1 h2
    have h3 := cntJ18_mono k im0 mem0 p x (Nat.succ_le_of_lt hj)
    have h4 := hdeg x h1 h2
    rw [cntJ18_succ] at h3
    by_cases hx : x ∈ (sitesL im0 q).take r
    · have : x ∈ sitesL im0 q := List.mem_of_mem_take hx
      simp only [hx, if_true]; simp only [hA, this, and_self, if_true, ← hqd] at h3; omega
    · simp only [hx, if_false]; omega
  let Inv : ℕ → MState → Prop := fun r w => FrI u w {877, 878, 879, 880, 881, 882, 883} ∧ w.core.ptrs 877 = r ∧
    w.core.ptrs 878 = q + 1 + r ∧
    (∀ x : ℤ, 0 ≤ x → x < n →
      w.intMem (SC + x) = ((cntJ18 k j im0 mem0 p x + (if x ∈ (sitesL im0 q).take r then 1 else 0) : ℕ) : ℤ) ∧
      w.intMem (SB + x) = LST + x * d ∧
      ∀ i : ℕ, i < cntJ18 k j im0 mem0 p x + (if x ∈ (sitesL im0 q).take r then 1 else 0) →
        w.intMem (LST + x * d + i) =
          (entL18 k j im0 mem0 p x ++ (if x ∈ (sitesL im0 q).take r then [q] else []))[i]!) ∧
    (∀ a, a < SC → w.intMem a = im0 a)
  have h0 : Inv 0 u := ⟨⟨rfl, rfl, fun _ _ => rfl⟩, h877, by rw [h878]; ring,
    fun x h1 h2 => by
      obtain ⟨e1, e2, e3⟩ := hI.1 x h1 h2
      refine ⟨by simp [e1], e2, fun i hi => ?_⟩
      simp only [List.take_zero, List.not_mem_nil, ↓reduceIte, List.append_nil, add_zero] at hi ⊢
      exact e3 i hi, hI.2⟩
  refine (Runs.forLoop (x := 876) (y := 877) (b := FILs) Inv N 11
    (fun r w hw => ⟨by rw [hw.1.2.2 876 (by simp), h876, hsz, hNz], hw.2.1⟩)
    (fun r hr w hw => ?_) u h0).mono (fun w hw => ?_) (by
      have : N ≤ k := by omega
      nlinarith)
  · obtain ⟨⟨wm, wr, wp⟩, w877, w878, wc, wo⟩ := hw
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := FILs_fin (tick w)
    refine Runs.of_fin FILs_noLoop ?_ (FILs_steps _)
    have hr' : (r : ℤ) < im0 q := by omega
    have hsig : w.intMem (q + 1 + r) = im0 (q + 1 + r) := wo _ (by omega)
    obtain ⟨s0, s1, -, -⟩ := hwf.2.2.1 r (by positivity) hr'
    set σ := im0 (q + 1 + r) with hσ
    have hnot : σ ∉ (sitesL im0 q).take r := site_notin_take18 hwf r (by omega)
    obtain ⟨g1, g2, g3⟩ := wc σ s0 s1
    simp only [hnot, ↓reduceIte, List.append_nil, add_zero] at g1 g3
    have e850 : w.core.ptrs 850 = SC := by rw [wp 850 (by simp), h850]
    have e851 : w.core.ptrs 851 = SB := by rw [wp 851 (by simp), h851]
    have e871 : w.core.ptrs 871 = q := by rw [wp 871 (by simp), h871]
    have hx : w.intMem (w.core.ptrs 878) = σ := by rw [w878, hsig]
    simp only [tick_ptrs, tick_intMem] at c1
    simp only [hx, e850, e851, e871, g1, g2] at c1
    set c := cntJ18 k j im0 mem0 p σ with hc
    have hcd : c + 1 ≤ d := by
      have := hcb (r + 1) σ s0 s1
      rw [if_pos ((take_mem_succ18 r (by omega) σ).2 (Or.inr rfl))] at this; exact this
    have hσd : 0 ≤ σ * d := by positivity
    refine ⟨⟨by rw [tick_mem, c2, tick_mem, wm], by rw [tick_regs, c3, tick_regs, wr], fun a ha => ?_⟩,
      by rw [tick_ptrs, c5, tick_ptrs, w877]; push_cast; ring, by rw [tick_ptrs, c6, tick_ptrs, w878]; push_cast; ring,
      fun x h1 h2 => ?_, fun a ha => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      rw [tick_ptrs, c4 a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2.1 ha.2.2.2.2.2.2, tick_ptrs,
        wp a (by simp; omega)]
    · have hm := take_mem_succ18 (im := im0) (q := q) r (by omega) x
      have hxd : 0 ≤ x * d := by positivity
      obtain ⟨f1, f2, f3⟩ := wc x h1 h2
      rw [tick_intMem, c1]
      by_cases hxs : x = σ
      · subst hxs
        have hin : σ ∈ (sitesL im0 q).take (r + 1) := hm.2 (Or.inr rfl)
        simp only [if_pos hin]
        refine ⟨?_, ?_, fun i hi => ?_⟩
        · rw [Function.update_apply, if_pos rfl]; push_cast; ring
        · rw [Function.update_apply, if_neg (by omega), Function.update_apply, if_neg (by omega), g2]
        · rw [Function.update_apply, if_neg (by omega), Function.update_apply]
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · rw [if_neg (by omega), g3 i hi, app_get _ _ _ (by rw [entL18_len]; exact hi)]
          · rw [if_pos (by push_cast; ring)]
            have := app_get_last (entL18 k j im0 mem0 p σ) q
            rw [entL18_len] at this; rw [this]
      · have hsx : ¬ (im0 (q + 1 + r) = x) := fun h => hxs h.symm
        have hbx : (x ∈ (sitesL im0 q).take (r + 1)) ↔ x ∈ (sitesL im0 q).take r := by rw [hm]; simp [hsx]
        have hb := hcb r x h1 h2
        refine ⟨?_, ?_, fun i hi => ?_⟩
        · rw [Function.update_apply, if_neg (by omega), Function.update_apply, if_neg (by omega), f1]
          simp only [hbx]
        · rw [Function.update_apply, if_neg (by omega), Function.update_apply, if_neg (by omega), f2]
        · simp only [hbx] at hi ⊢
          have hne := blk18 x σ d i c (by positivity) (by push_cast; omega) (by positivity) (by omega) hxs
          rw [Function.update_apply, if_neg (by omega), Function.update_apply, if_neg (by omega), f3 i hi]
    · rw [tick_intMem, c1, Function.update_apply, if_neg (by omega), Function.update_apply, if_neg (by omega), wo a ha]
  · obtain ⟨sT, ⟨⟨wm, wr, wp⟩, -, -, wc, wo⟩, rfl⟩ := hw
    refine ⟨⟨fun x h1 h2 => ?_, fun a ha => by rw [tick_intMem, wo a ha]⟩, wm, wr, fun a ha => ?_⟩
    · obtain ⟨f1, f2, f3⟩ := wc x h1 h2
      rw [sitesL_take_full18] at f1 f3
      have e1 : cntJ18 k (j + 1) im0 mem0 p x = cntJ18 k j im0 mem0 p x + (if x ∈ sitesL im0 q then 1 else 0) := by
        rw [cntJ18_succ]; by_cases hx : x ∈ sitesL im0 q <;> simp [hx, hA, hqd]
      have e2 : entL18 k (j + 1) im0 mem0 p x = entL18 k j im0 mem0 p x ++ (if x ∈ sitesL im0 q then [q] else []) := by
        rw [entL18_succ]; by_cases hx : x ∈ sitesL im0 q <;> simp [hx, hA, hqd]
      refine ⟨by rw [tick_intMem, f1, e1], by rw [tick_intMem, f2], fun i hi => ?_⟩
      rw [e1] at hi; rw [tick_intMem, f3 i hi, e2]
    · simp only [INNp, Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      rw [tick_ptrs, wp a (by simp; omega)]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma DEGb_noLoop : DEGb.NoLoop := by simp [DEGb, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma DEGb_steps (y : MState) : DEGb.steps y ≤ 9 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [DEGb, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma DEGb_fin (y : MState) :
    let u := DEGb.fin y
    u.intMem = Function.update y.intMem (y.core.ptrs 875) (y.core.ptrs 876) ∧
    u.core.mem = y.core.mem ∧ u.core.regs = y.core.regs ∧
    (∀ q, q ≠ 830 → q ≠ 874 → q ≠ 875 → q ≠ 876 → q ≠ 877 → q ≠ 878 → u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 874 = y.core.ptrs 874 + 1 ∧ u.core.ptrs 875 = y.core.ptrs 875 + 1 ∧
    u.core.ptrs 876 = y.core.ptrs 876 + y.core.ptrs 853 ∧ u.core.ptrs 877 = y.core.ptrs 877 + 1 ∧
    u.core.ptrs 830 = if y.intMem (y.core.ptrs 874) ≤ y.core.ptrs 853 then y.core.ptrs 830 else 1 := by
  intro u
  have E : u = DEGb.fin y := rfl
  simp only [DEGb, sq, Stmt2.fin, pin, pad, ild, ist, skp, pcp, ps] at E
  by_cases h : y.intMem (y.core.ptrs 874) ≤ y.core.ptrs 853
  · simp [Function.update_apply, h] at E
    rw [E]
    refine ⟨rfl, rfl, rfl, fun q a1 a2 a3 a4 a5 a6 => ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (simp [Function.update_apply, h, *]; try (intro hq; subst hq; rfl))
  · simp [Function.update_apply, h] at E
    rw [E]
    refine ⟨rfl, rfl, rfl, fun q a1 a2 a3 a4 a5 a6 => ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals (simp [Function.update_apply, h, *]; try (intro hq; subst hq; rfl))
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma DEG_run (t : MState) (n d : ℕ) (SC SB LST : ℤ) (h0 : t.core.ptrs 0 = n) (h830 : t.core.ptrs 830 = 0)
    (h874 : t.core.ptrs 874 = SC) (h875 : t.core.ptrs 875 = SB) (h876 : t.core.ptrs 876 = LST)
    (h877 : t.core.ptrs 877 = 0) (h853 : t.core.ptrs 853 = d) (hSB : SC + n ≤ SB) :
    Runs (.loop 0 877 DEGb) t (fun u => u.core.mem = t.core.mem ∧ u.core.regs = t.core.regs ∧
      (∀ q, q ≠ 830 → q ≠ 874 → q ≠ 875 → q ≠ 876 → q ≠ 877 → q ≠ 878 → u.core.ptrs q = t.core.ptrs q) ∧
      u.core.ptrs 830 = (if ∀ y : ℕ, y < n → t.intMem (SC + y) ≤ d then 0 else 1) ∧
      (∀ y : ℕ, y < n → u.intMem (SB + y) = LST + y * d) ∧
      (∀ a, (a < SB ∨ SB + n ≤ a) → u.intMem a = t.intMem a)) (n * (9 + 2) + 1) := by
  let Inv : ℕ → MState → Prop := fun x u => u.core.mem = t.core.mem ∧ u.core.regs = t.core.regs ∧
      (∀ q, q ≠ 830 → q ≠ 874 → q ≠ 875 → q ≠ 876 → q ≠ 877 → q ≠ 878 → u.core.ptrs q = t.core.ptrs q) ∧
      u.core.ptrs 830 = (if ∀ y : ℕ, y < x → t.intMem (SC + y) ≤ d then 0 else 1) ∧
      (∀ y : ℕ, y < x → u.intMem (SB + y) = LST + y * d) ∧
      (∀ a, (a < SB ∨ SB + x ≤ a) → u.intMem a = t.intMem a) ∧
      u.core.ptrs 874 = SC + x ∧ u.core.ptrs 875 = SB + x ∧ u.core.ptrs 876 = LST + x * d ∧ u.core.ptrs 877 = x
  have hI0 : Inv 0 t := ⟨rfl, rfl, fun _ _ _ _ _ _ _ => rfl, by simp [h830], fun y hy => absurd hy (by omega),
    fun _ _ => rfl, by simp [h874], by simp [h875], by simp [h876], by simp [h877]⟩
  refine (Runs.forLoop (x := 0) (y := 877) (b := DEGb) Inv n 9
    (fun i u hu => ⟨by rw [hu.2.2.1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h0],
      hu.2.2.2.2.2.2.2.2.2⟩) (fun x hx u hu => ?_) t hI0).mono (fun u hu => ?_) le_rfl
  · obtain ⟨um, ur, up, u830, uS, uo, u874, u875, u876, u877⟩ := hu
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := DEGb_fin (tick u)
    refine Runs.of_fin DEGb_noLoop ?_ (DEGb_steps _)
    have e853 : u.core.ptrs 853 = d := by rw [up 853 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h853]
    simp only [tick_ptrs, tick_intMem, tick_mem, tick_regs, u874, u875, u876, u877, u830, e853] at c1 c2 c3 c4 c5 c6 c7 c8 c9
    have hcx : u.intMem (SC + x) = t.intMem (SC + x) := uo _ (Or.inl (by omega))
    refine ⟨by rw [tick_mem, c2, um], by rw [tick_regs, c3, ur], fun q a1 a2 a3 a4 a5 a6 => by
        rw [tick_ptrs, c4 q a1 a2 a3 a4 a5 a6, up q a1 a2 a3 a4 a5 a6], ?_, fun y hy => ?_, fun a ha => ?_,
      by rw [tick_ptrs, c5]; push_cast; ring, by rw [tick_ptrs, c6]; push_cast; ring,
      by rw [tick_ptrs, c7]; push_cast; ring, by rw [tick_ptrs, c8]; push_cast; ring⟩
    · rw [tick_ptrs, c9, hcx]
      by_cases hall : ∀ y : ℕ, y < x → t.intMem (SC + y) ≤ d
      · by_cases hx' : t.intMem (SC + x) ≤ d
        · rw [if_pos hx', if_pos hall, if_pos]
          intro y hy
          rcases Nat.lt_succ_iff_lt_or_eq.1 hy with h | rfl
          · exact hall y h
          · exact hx'
        · rw [if_neg hx', if_neg]
          intro h; exact hx' (h x (by omega))
      · rw [if_neg hall, if_neg (show ¬ ∀ y : ℕ, y < x + 1 → t.intMem (SC + y) ≤ d from
          fun h => hall fun y hy => h y (by omega))]; split_ifs <;> rfl
    · rw [tick_intMem, c1, Function.update_apply]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hy with h | rfl
      · rw [if_neg (by omega), uS y h]
      · rw [if_pos rfl]
    · rw [tick_intMem, c1, Function.update_apply, if_neg (by omega), uo a (by omega)]
  · obtain ⟨sT, ⟨um, ur, up, u830, uS, uo, -, -, -, -⟩, rfl⟩ := hu
    exact ⟨um, ur, fun q a1 a2 a3 a4 a5 a6 => by rw [tick_ptrs, up q a1 a2 a3 a4 a5 a6], u830, uS, uo⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma degOK_iff18 (n k K d : ℕ) (im : ℤ → ℤ) (mem : ℤ → ℝ) (p : ℤ) :
    degOK n k K d im mem p ↔ ∀ y : ℕ, y < n → cntJ18 k K im mem p y ≤ d := by
  constructor
  · intro h y hy; exact h y (by positivity) (by exact_mod_cast hy)
  · intro h x h1 h2
    have := h x.toNat (by omega)
    rwa [show ((x.toNat : ℕ) : ℤ) = x by omega] at this
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma IDX_run (t : MState) (n k K d : ℕ) (p SC SB LST : ℤ)
    (h0 : t.core.ptrs 0 = n) (h10 : t.core.ptrs 10 = 0) (h12 : t.core.ptrs 12 = p) (h14 : t.core.ptrs 14 = K)
    (h18 : t.core.ptrs 18 = 3 * k + 3) (h850 : t.core.ptrs 850 = SC) (h851 : t.core.ptrs 851 = SB)
    (h852 : t.core.ptrs 852 = LST) (h853 : t.core.ptrs 853 = d)
    (hSC : SC = recA k p K) (hSB : SB = SC + n) (hLST : LST = SB + n)
    (hwf : ∀ jr < K, actR k t.core.mem p jr → RecWF18 n k t.intMem (recA k p jr)) :
    Runs IDX t (fun u => u.core.mem = t.core.mem ∧
      (∀ r, r ≠ 874 → r ≠ 875 → r ≠ 876 → r ≠ 877 → u.core.regs r = t.core.regs r) ∧
      (∀ q, q ∉ IDXp → u.core.ptrs q = t.core.ptrs q) ∧ (∀ a, a < SC → u.intMem a = t.intMem a) ∧
      u.core.ptrs 830 = (if degOK n k K d t.intMem t.core.mem p then 0 else 1) ∧
      (degOK n k K d t.intMem t.core.mem p → ∀ x : ℤ, 0 ≤ x → x < n →
        u.intMem (SC + x) = cntA k K t.intMem t.core.mem p x ∧ u.intMem (SB + x) = LST + x * d ∧
        ∀ i : ℕ, i < cntA k K t.intMem t.core.mem p x →
          u.intMem (LST + x * d + i) = (entL18 k K t.intMem t.core.mem p x)[i]!))
      (n * 21 + 23 + K * (k * 22 + 40)) := by
  set im0 := t.intMem with him0
  set mem0 := t.core.mem with hmem0
  have hq : ∀ j < K, recA k p j + 1 + 2 * k < SC := fun j hj => by
    rw [hSC]; have := recA_lt_of (k := k) (p := p) hj (1 + 2 * k) (by omega); linarith
  show Runs (.seq IDXZ (.seq (RECS CNTs) (.seq (ps 830 0) (.seq (pcp 874 850) (.seq (pcp 875 851)
    (.seq (pcp 876 852) (.seq (ps 877 0) (.seq (.loop 0 877 DEGb)
      (.ite 830 10 (.seq IDXZ (RECS FILs)) skp))))))))) _ _ _
  refine Runs.seq_le (IDXZ_run t n SC h0 h850 h10) (fun t1 ht1 => ?_)
    (c2 := K * (k * (7 + 2) + 20) + 4 + (5 + (n * (9 + 2) + 1 + (n * 5 + 3 + (K * (k * (11 + 2) + 20) + 4) + 3))))
    (by ring_nf; omega)
  obtain ⟨⟨t1m, t1r, t1p⟩, t1i⟩ := ht1
  have t1p' : ∀ q, q ≠ 874 → q ≠ 875 → t1.core.ptrs q = t.core.ptrs q := fun q a b => t1p q (by simp [a, b])
  refine Runs.seq_le (RECS_run t1 k K 7 CNTs p (IMc18 n k im0 mem0 p SC)
    (by rw [t1p' 12 (by decide) (by decide), h12]) (by rw [t1p' 14 (by decide) (by decide), h14])
    (by rw [t1p' 18 (by decide) (by decide), h18])
    ⟨fun x h1 h2 => by rw [t1i, if_pos (by omega), cntJ18_zero]; rfl,
      fun a ha => by rw [t1i, if_neg (by omega)]⟩
    (fun j hj hA u hI hm h871 h876 h877 h878 hp => CNTin_run u n k j im0 mem0 p SC (by rwa [t1m] at hA)
      (hwf j hj (by rwa [t1m] at hA)) (hq j hj) hI
      (by rw [hp 850 (by simp [RECSp]), t1p' 850 (by decide) (by decide), h850]) h876 h877 h878)
    (fun j hj hA im hI => ⟨fun x h1 h2 => by
        rw [hI.1 x h1 h2, cntJ18_succ, if_neg (by rw [t1m] at hA; exact fun h => hA h.1)]; simp,
      hI.2⟩)) (fun t2 ht2 => ?_) (c2 := 5 + (n * (9 + 2) + 1 + (n * 5 + 3 + (K * (k * (11 + 2) + 20) + 4) + 3)))
    le_rfl
  obtain ⟨t2I, t2m, t2r, t2p⟩ := ht2
  have t2p' : ∀ q, q ∉ IDXp → t2.core.ptrs q = t.core.ptrs q := fun q hq => by
    simp only [IDXp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    rw [t2p q (by simp [RECSp]; omega), t1p' q (by omega) (by omega)]
  refine Runs.ins_le (i := .core (.pset 830 0)) trivial ?_
    (c := 4 + (n * (9 + 2) + 1 + (n * 5 + 3 + (K * (k * (11 + 2) + 20) + 4) + 3))) (by omega)
  refine Runs.ins_le (i := .core (.pcopy 874 850)) trivial ?_
    (c := 3 + (n * (9 + 2) + 1 + (n * 5 + 3 + (K * (k * (11 + 2) + 20) + 4) + 3))) (by omega)
  refine Runs.ins_le (i := .core (.pcopy 875 851)) trivial ?_
    (c := 2 + (n * (9 + 2) + 1 + (n * 5 + 3 + (K * (k * (11 + 2) + 20) + 4) + 3))) (by omega)
  refine Runs.ins_le (i := .core (.pcopy 876 852)) trivial ?_
    (c := 1 + (n * (9 + 2) + 1 + (n * 5 + 3 + (K * (k * (11 + 2) + 20) + 4) + 3))) (by omega)
  refine Runs.ins_le (i := .core (.pset 877 0)) trivial ?_
    (c := (n * (9 + 2) + 1 + (n * 5 + 3 + (K * (k * (11 + 2) + 20) + 4) + 3))) (by omega)
  set t3 := ains (.core (.pset 877 0)) (ains (.core (.pcopy 876 852)) (ains (.core (.pcopy 875 851))
    (ains (.core (.pcopy 874 850)) (ains (.core (.pset 830 0)) t2)))) with ht3
  have t3i : t3.intMem = t2.intMem := by rw [ht3]; simp
  have t3m : t3.core.mem = t2.core.mem := by rw [ht3]; simp
  have t3r : t3.core.regs = t2.core.regs := by rw [ht3]; simp
  have t3p : ∀ q, q ≠ 830 → q ≠ 874 → q ≠ 875 → q ≠ 876 → q ≠ 877 → t3.core.ptrs q = t2.core.ptrs q := by
    intro q a1 a2 a3 a4 a5; rw [ht3]; simp [Function.update_apply, a1, a2, a3, a4, a5]
  have e850 : t2.core.ptrs 850 = SC := by rw [t2p' 850 (by simp [IDXp]), h850]
  have e851 : t2.core.ptrs 851 = SB := by rw [t2p' 851 (by simp [IDXp]), h851]
  have e852 : t2.core.ptrs 852 = LST := by rw [t2p' 852 (by simp [IDXp]), h852]
  refine Runs.seq_le (DEG_run t3 n d SC SB LST
    (by rw [t3p 0 (by decide) (by decide) (by decide) (by decide) (by decide), t2p' 0 (by simp [IDXp]), h0])
    (by rw [ht3]; simp) (by rw [ht3]; simp [e850]) (by rw [ht3]; simp [e851]) (by rw [ht3]; simp [e852])
    (by rw [ht3]; simp)
    (by rw [t3p 853 (by decide) (by decide) (by decide) (by decide) (by decide), t2p' 853 (by simp [IDXp]), h853])
    (by omega)) (fun t4 ht4 => ?_) (c2 := n * 5 + 3 + (K * (k * (11 + 2) + 20) + 4) + 3) le_rfl
  obtain ⟨t4m, t4r, t4p, t4f, t4S, t4o⟩ := ht4
  
  have t4p' : ∀ q, q ∉ IDXp → t4.core.ptrs q = t.core.ptrs q := fun q hq => by
    have hq' := hq
    simp only [IDXp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq'
    rw [t4p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      t3p q (by omega) (by omega) (by omega) (by omega) (by omega), t2p' q hq]
  have t4m' : t4.core.mem = t.core.mem := by rw [t4m, t3m, t2m, t1m]
  have t4r' : ∀ r, r ≠ 874 → r ≠ 875 → r ≠ 876 → r ≠ 877 → t4.core.regs r = t.core.regs r := by
    intro r a1 a2 a3 a4; rw [t4r, t3r, t2r r a1 a2 a3 a4, t1r]
  have t4lo : ∀ a, a < SC → t4.intMem a = t.intMem a := fun a ha => by
    rw [t4o a (Or.inl (by omega)), t3i, t2I.2 a (Or.inl ha)]
  have hcnt : ∀ y : ℕ, y < n → t3.intMem (SC + y) = cntJ18 k K im0 mem0 p y := fun y hy => by
    rw [t3i, t2I.1 y (by positivity) (by exact_mod_cast hy)]
  have hflag : t4.core.ptrs 830 = if degOK n k K d im0 mem0 p then 0 else 1 := by
    rw [t4f]
    by_cases hd : degOK n k K d im0 mem0 p
    · rw [if_pos hd, if_pos]
      intro y hy; rw [hcnt y hy]; exact_mod_cast (degOK_iff18 n k K d im0 mem0 p).1 hd y hy
    · rw [if_neg hd, if_neg]
      intro h; apply hd; rw [degOK_iff18]; intro y hy
      have := h y hy; rw [hcnt y hy] at this; exact_mod_cast this
  by_cases hd : degOK n k K d im0 mem0 p
  · have hc : t4.core.ptrs 830 ≤ t4.core.ptrs 10 := by
      rw [hflag, if_pos hd, t4p' 10 (by simp [IDXp]), h10]
    refine (Runs.ite_t (c := n * 5 + 3 + (K * (k * (11 + 2) + 20) + 4)) hc ?_).mono (fun u hu => hu) (by omega)
    refine Runs.seq_le (IDXZ_run (tick t4) n SC (by rw [tick_ptrs, t4p' 0 (by simp [IDXp]), h0])
      (by rw [tick_ptrs, t4p' 850 (by simp [IDXp]), h850]) (by rw [tick_ptrs, t4p' 10 (by simp [IDXp]), h10]))
      (fun t5 ht5 => ?_) (c2 := K * (k * (11 + 2) + 20) + 4) le_rfl
    obtain ⟨⟨t5m, t5r, t5p⟩, t5i⟩ := ht5
    have t5p' : ∀ q, q ≠ 874 → q ≠ 875 → t5.core.ptrs q = t4.core.ptrs q := fun q a b => by
      rw [t5p q (by simp [a, b]), tick_ptrs]
    have hdeg : ∀ x : ℤ, 0 ≤ x → x < n → cntJ18 k K im0 mem0 p x ≤ d := hd
    refine (RECS_run t5 k K 11 FILs p (IMf18 n k d im0 mem0 p SC SB LST)
      (by rw [t5p' 12 (by decide) (by decide), t4p' 12 (by simp [IDXp]), h12])
      (by rw [t5p' 14 (by decide) (by decide), t4p' 14 (by simp [IDXp]), h14])
      (by rw [t5p' 18 (by decide) (by decide), t4p' 18 (by simp [IDXp]), h18])
      ⟨fun x h1 h2 => ⟨by rw [t5i, if_pos (by omega), cntJ18_zero]; rfl, by
          rw [t5i, if_neg (by omega), tick_intMem]
          have := t4S x.toNat (by omega)
          rwa [show ((x.toNat : ℕ) : ℤ) = x by omega] at this,
          fun i hi => by rw [cntJ18_zero] at hi; omega⟩,
        fun a ha => by rw [t5i, if_neg (by omega), tick_intMem, t4lo a ha]⟩
      (fun j hj hA u hI hm h871 h876 h877 h878 hp => FILin_run u n k d K j im0 mem0 p SC SB LST hj
        (by rwa [t5m, tick_mem, t4m'] at hA) (hwf j hj (by rwa [t5m, tick_mem, t4m'] at hA)) (hq j hj) hSB hLST hdeg hI
        (by rw [hp 850 (by simp [RECSp]), t5p' 850 (by decide) (by decide), t4p' 850 (by simp [IDXp]), h850])
        (by rw [hp 851 (by simp [RECSp]), t5p' 851 (by decide) (by decide), t4p' 851 (by simp [IDXp]), h851])
        h871 h876 h877 h878)
      (fun j hj hA im hI => ⟨fun x h1 h2 => by
          have hn : ¬ (actR k mem0 p j ∧ x ∈ sitesL im0 (recA k p j)) := by
            rw [t5m, tick_mem, t4m'] at hA; exact fun h => hA h.1
          obtain ⟨e1, e2, e3⟩ := hI.1 x h1 h2
          refine ⟨by rw [e1, cntJ18_succ, if_neg hn]; simp, e2, fun i hi => ?_⟩
          rw [cntJ18_succ, if_neg hn] at hi
          rw [entL18_succ, if_neg hn, List.append_nil]; exact e3 i (by simpa using hi), hI.2⟩)).mono
      (fun u hu => ?_) le_rfl
    obtain ⟨uI, um, ur, up⟩ := hu
    refine ⟨by rw [um, t5m, tick_mem, t4m'], fun r a1 a2 a3 a4 => by rw [ur r a1 a2 a3 a4, t5r, tick_regs, t4r' r a1 a2 a3 a4],
      fun q hq => ?_, fun a ha => by rw [uI.2 a ha], ?_, fun _ x h1 h2 => uI.1 x h1 h2⟩
    · have hq' := hq
      simp only [IDXp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq'
      rw [up q (by simp [RECSp]; omega), t5p' q (by omega) (by omega), t4p' q hq]
    · rw [up 830 (by simp [RECSp]), t5p' 830 (by decide) (by decide), hflag]
  · have hc : ¬ t4.core.ptrs 830 ≤ t4.core.ptrs 10 := by
      rw [hflag, if_neg hd, t4p' 10 (by simp [IDXp]), h10]; omega
    refine (Runs.ite_f hc (Runs.ins_one (i := .core (.pcopy 0 0)) trivial ?_ le_rfl)).mono (fun u hu => hu) (by omega)
    have e0 : ∀ q, (Function.update t4.core.ptrs 0 (t4.core.ptrs 0)) q = t4.core.ptrs q := by
      intro q; simp
    refine ⟨by simp [tick, t4m', hmem0], fun r a1 a2 a3 a4 => by simp [tick, t4r' r a1 a2 a3 a4], fun q hq => ?_,
      fun a ha => by simp [tick, t4lo a ha, him0], ?_, fun h => absurd h hd⟩
    · simp only [tick, ains_pcopy, e0]; exact t4p' q hq
    · simp only [tick, ains_pcopy, e0]; exact hflag
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
@[simp] lemma setpc_mem18 (s : MState) (a : ℕ) : (setpc s a).core.mem = s.core.mem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
@[simp] lemma setpc_intMem18 (s : MState) (a : ℕ) : (setpc s a).intMem = s.intMem := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
@[simp] lemma setpc_durations18 (s : MState) (a : ℕ) : (setpc s a).durations = s.durations := rfl
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
theorem _root_.solution :
    ∀ (t : MState) (n k K d : ℕ) (p SC SB LST : ℤ)
    (h0 : t.core.ptrs 0 = n) (h10 : t.core.ptrs 10 = 0) (h12 : t.core.ptrs 12 = p) (h14 : t.core.ptrs 14 = K)
    (h18 : t.core.ptrs 18 = 3 * k + 3) (h850 : t.core.ptrs 850 = SC) (h851 : t.core.ptrs 851 = SB)
    (h852 : t.core.ptrs 852 = LST) (h853 : t.core.ptrs 853 = d)
    (hSC : SC = recA k p K) (hSB : SB = SC + n) (hLST : LST = SB + n)
    (hwf : ∀ jr < K, actR k t.core.mem p jr → RecWF18 n k t.intMem (recA k p jr)),
    Runs IDX t (fun u => u.core.mem = t.core.mem ∧
      (∀ r, r ≠ 874 → r ≠ 875 → r ≠ 876 → r ≠ 877 → u.core.regs r = t.core.regs r) ∧
      (∀ q, q ∉ IDXp → u.core.ptrs q = t.core.ptrs q) ∧ (∀ a, a < SC → u.intMem a = t.intMem a) ∧
      u.core.ptrs 830 = (if degOK n k K d t.intMem t.core.mem p then 0 else 1) ∧
      (degOK n k K d t.intMem t.core.mem p → ∀ x : ℤ, 0 ≤ x → x < n →
        u.intMem (SC + x) = cntA k K t.intMem t.core.mem p x ∧ u.intMem (SB + x) = LST + x * d ∧
        ∀ i : ℕ, i < cntA k K t.intMem t.core.mem p x →
          u.intMem (LST + x * d + i) = (entL18 k K t.intMem t.core.mem p x)[i]!))
      (n * 21 + 23 + K * (k * 22 + 40)) :=
  @LindbladStructLearn.Mach.B.IDX_run
end LindbladStructLearn.Mach.B
