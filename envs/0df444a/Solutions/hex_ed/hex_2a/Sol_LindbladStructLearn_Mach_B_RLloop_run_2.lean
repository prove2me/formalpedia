-- Prove2me | solution 2 for LindbladStructLearn.Mach.B.RLloop_run
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:02:16.939665+00:00
-- url     : https://prove2.me/submissions/2b5dfcfb-36db-4088-959a-14045921aa6a

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Theorems.hex_56.hex_82.Thm_LindbladStructLearn_Mach_B_DFS_run

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section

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
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma l3 (k : ℕ) : (s3 k).length = (PRE13b k).len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma l6 (k : ℕ) : (s6 k).length = INIT13.len := Stmt2.comp_length _ _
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
lemma letAt_eq (im : ℤ → ℤ) (k : ℕ) (q s : ℤ) :
    letAt im k q s = (List.range (im q).toNat).foldl (fstep im k q s) 0 := by
  unfold letAt
  rw [show (List.range (im q).toNat >>= fun a => (pure (a : ℤ) : List ℤ)) =
    (List.range (im q).toNat).map (fun a : ℕ => (a : ℤ)) from by
      simp only [List.bind_eq_flatMap]
      induction (List.range (im q).toNat) with
      | nil => rfl
      | cons a t ih => simp only [List.flatMap_cons, List.map_cons, ← ih]; rfl]
  rw [List.foldl_map]; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma letAt_congr {im im' : ℤ → ℤ} {k : ℕ} {q W : ℤ} (s : ℤ) (h : ∀ a < W, im a = im' a)
    (hq : RecBelow im k q W) : letAt im k q s = letAt im' k q s := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  rw [letAt_eq, letAt_eq, ← h q (by omega)]
  refine List.foldl_ext _ _ _ fun acc r hr => ?_
  have hr' : (r : ℤ) < im q := by
    have := List.mem_range.1 hr; omega
  simp only [fstep]
  rw [h (q + 1 + r) (by omega), h (q + 1 + k + r) (by omega)]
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
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma siteEnt_len (im : ℤ → ℤ) (SC SB x : ℤ) : (siteEnt im SC SB x).length = (im (SC + x)).toNat := by
  simp [siteEnt]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma siteEnt_get (im : ℤ → ℤ) (SC SB x : ℤ) (j : ℕ) (hj : j < (im (SC + x)).toNat) :
    (siteEnt im SC SB x)[j]! = im (im (SB + x) + j) := by
  rw [gb_eq _ _ (by rw [siteEnt_len]; exact hj)]
  have e : siteEnt im SC SB x = (List.range (im (SC + x)).toNat).map (fun j : ℕ => im (im (SB + x) + j)) := by
    unfold siteEnt; simp [List.flatMap_singleton', List.map_map, Function.comp_def]; rw [fm_eq, List.map_map]; rfl
  simp only [e, List.getElem_map, List.getElem_range]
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
lemma mem_entL18 (k K : ℕ) (im : ℤ → ℤ) (mem : ℤ → ℝ) (p x t : ℤ) :
    t ∈ entL18 k K im mem p x ↔ t ∈ actL k K mem p ∧ x ∈ sitesL im t := by
  unfold entL18 entJ18 actL
  simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨jr, ⟨hj, ha, hx⟩, rfl⟩; exact ⟨⟨jr, ⟨hj, ha⟩, rfl⟩, hx⟩
  · rintro ⟨⟨jr, ⟨hj, ha⟩, rfl⟩, hx⟩; exact ⟨jr, ⟨hj, ha, hx⟩, rfl⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
lemma Aop_congr18 {Q Q' : ι → Pauli n} {z z' : ι → ℂ} {S : Finset ι} (h : ∀ i ∈ S, Q i = Q' i ∧ z i = z' i) :
    Aop Q z S = Aop Q' z' S := by
  unfold Aop; exact Finset.sum_congr rfl fun i hi => by rw [(h i hi).1, (h i hi).2]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
lemma Tm_congr18 (P : Pauli n) {Q Q' : ι → Pauli n} {z z' : ι → ℂ} (m : ℕ) {S : Finset ι}
    (h : ∀ i ∈ S, Q i = Q' i ∧ z i = z' i) : Tm P Q z m S = Tm P Q' z' m S := by
  unfold Tm acoef
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  funext w
  unfold Eline Zf
  rw [Aop_congr18 (Q' := Q') (z' := fun i => w * z' i) (fun i hi => ⟨(h i hi).1, by rw [(h i hi).2]⟩)]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
lemma recP_congr18 {im im' : ℤ → ℤ} {k : ℕ} {q W : ℤ} (h : ∀ a < W, im a = im' a)
    (hq : Mach.B.RecBelow im k q W) : recP (n := n) im k q = recP im' k q := by
  funext s; unfold recP; rw [Mach.B.letAt_congr _ h hq]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma cpx_div18 (a b x y P β : ℝ) :
    cpx ((0 - (b - y * P)) / β) ((a - x * P) / β) = (cpx a b - (P : ℂ) * cpx x y) / (-(Complex.I * β)) := by
  by_cases hβ : β = 0
  · subst hβ; simp [cpx]; rfl
  · have hne : (-(Complex.I * (β : ℂ))) ≠ 0 := by
      simp [hβ]
    rw [eq_div_iff hne]
    apply Complex.ext <;> simp [cpx] <;> field_simp <;> ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma sitesL_congr18 {im im' : ℤ → ℤ} {q W : ℤ} (h : ∀ a < W, im a = im' a) (hq : 0 ≤ q)
    (hk : ∀ r : ℤ, 0 ≤ r → r < im q → q + 1 + r < W) (hqW : q < W) : sitesL im q = sitesL im' q := by
  rw [sitesL_eq, sitesL_eq, ← h q hqW]
  refine List.map_congr_left fun r hr => ?_
  have := List.mem_range.1 hr
  exact h _ (hk r (by positivity) (by omega))
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma zF_congr18 {mem mem' : ℤ → ℝ} {k : ℕ} {β : ℝ} {q : ℤ} (h1 : mem (q + 3 * k + 1) = mem' (q + 3 * k + 1))
    (h2 : mem (q + 3 * k + 2) = mem' (q + 3 * k + 2)) : zF mem k β q = zF mem' k β q := by
  unfold zF; rw [h1, h2]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma recA_inj18 (k : ℕ) (p : ℤ) {i j : ℕ} (h : recA k p i = recA k p j) : i = j := by
  unfold recA at h
  have h3 : ((i : ℤ) - j) * (3 * k + 3) = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h | h
  · omega
  · omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma actL_nodup18 (k K : ℕ) (mem : ℤ → ℝ) (p : ℤ) : (actL k K mem p).Nodup := by
  unfold actL
  exact (List.nodup_range.filter _).map (fun i j h => recA_inj18 k p h)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma mem_actL18 {k K : ℕ} {mem : ℤ → ℝ} {p t : ℤ} (h : t ∈ actL k K mem p) :
    ∃ jr, jr < K ∧ actR k mem p jr ∧ t = recA k p jr := by
  unfold actL at h
  simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨jr, ⟨hj, ha⟩, rfl⟩ := h
  exact ⟨jr, hj, ha, rfl⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
variable {n k K d m : ℕ} {im0 : ℤ → ℤ} {mem0 : ℤ → ℝ} {p SC SB LST LCb NLb FH W STK : ℤ}
lemma RCtx.SC_le (hc : RCtx n k K d m im0 mem0 p SC SB LST LCb NLb FH W STK) :
    SC + 2 * n ≤ LCb ∧ LCb + m ≤ NLb ∧ NLb + k * d ≤ FH ∧ FH + 2 * K = W ∧ 0 ≤ SC ∧ 37 ≤ SC := by
  obtain ⟨hp, hSC, hSB, hLST, hLCb, hNLb, hFH, hW, -, -, -, -, -⟩ := hc
  have h1 : 0 ≤ (n : ℤ) * d := by positivity
  have h2 : 0 ≤ (k : ℤ) * d := by positivity
  have h3 : p + 1 ≤ recA k p K := by unfold recA; have : (0 : ℤ) ≤ K * (3 * k + 3) := by positivity
                                     omega
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
variable {n k K d m : ℕ} {im0 : ℤ → ℤ} {mem0 : ℤ → ℝ} {p SC SB LST LCb NLb FH W STK : ℤ}
lemma RCtx.rec_lt (hc : RCtx n k K d m im0 mem0 p SC SB LST LCb NLb FH W STK) {jr : ℕ} (hj : jr < K) :
    recA k p jr + 3 * k + 2 < SC ∧ 37 ≤ recA k p jr := by
  have := recA_lt_of (k := k) (p := p) hj (3 * k + 2) le_rfl
  have h0 : (0 : ℤ) ≤ jr * (3 * k + 3) := by positivity
  refine ⟨by rw [hc.hSC]; linarith, ?_⟩
  unfold recA; have := hc.hp; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
variable {n k K d m : ℕ} {im0 : ℤ → ℤ} {mem0 : ℤ → ℝ} {p SC SB LST LCb NLb FH W STK : ℤ}
lemma tab_congr18 {im im' : ℤ → ℤ} (h : ∀ a < 36, im' a = im a) (hT : LindbladStructLearn.Mach.A1.Tab im) :
    LindbladStructLearn.Mach.A1.Tab im' := by
  intro x y
  obtain ⟨h1, h2⟩ := hT x y
  have hx := x.isLt; have hy := y.isLt
  refine ⟨by rw [h _ (by omega), h1], by rw [h _ (by omega), h2]⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
variable {n k K d m : ℕ} {im0 : ℤ → ℤ} {mem0 : ℤ → ℝ} {p SC SB LST LCb NLb FH W STK : ℤ}
lemma rec_facts18 (hc : RCtx n k K d m im0 mem0 p SC SB LST LCb NLb FH W STK) (v : ℤ → ℤ)
    (hv : ∀ a < SC, v a = im0 a) {jr : ℕ} (hj : jr < K) (hf : facR mem0 jr ≠ 0) :
    (RecBelow v k (recA k p jr) LCb ∧ recA k p jr + 3 * k + 2 < W) ∧
    (∀ x ∈ sitesL v (recA k p jr), 0 ≤ x ∧ x < n) ∧
    (∀ r : ℤ, 0 ≤ r → r < v (recA k p jr) →
      1 ≤ v (recA k p jr + 1 + k + r) ∧ v (recA k p jr + 1 + k + r) ≤ 3) := by
  obtain ⟨h1, h2⟩ := hc.rec_lt hj
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := hc.SC_le
  have hw := hc.hwf jr hj hf
  have hkd : (0 : ℤ) ≤ k * d := by positivity
  have hvq : v (recA k p jr) = im0 (recA k p jr) := hv (recA k p jr) (by omega)
  obtain ⟨w0, wk, ws, -⟩ := hw
  refine ⟨⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩, fun x hx => ?_, fun r hr0 hr => ?_⟩
  · rw [sitesL_congr18 (q := recA k p jr) hv (by omega) (fun r _ hr => by omega) (by omega)] at hx
    rw [sitesL_eq] at hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    have := List.mem_range.1 hr
    obtain ⟨a1, a2, -, -⟩ := ws r (by positivity) (by omega)
    exact ⟨a1, a2⟩
  · rw [hvq] at hr
    obtain ⟨-, -, a3, a4⟩ := ws r hr0 hr
    rw [hv _ (by omega)]; exact ⟨a3, a4⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
variable {n k K d m : ℕ} {im0 : ℤ → ℤ} {mem0 : ℤ → ℝ} {p SC SB LST LCb NLb FH W STK : ℤ}
lemma siteEnt_eq18 (hc : RCtx n k K d m im0 mem0 p SC SB LST LCb NLb FH W STK) (v : ℤ → ℤ)
    (hI : IdxOK n k K d im0 mem0 p SC SB LST v) (hd : degOK n k K d im0 mem0 p) (x : ℤ) (h1 : 0 ≤ x) (h2 : x < n) :
    siteEnt v SC SB x = entL18 k K im0 mem0 p x := by
  obtain ⟨e1, e2, e3⟩ := hI x h1 h2
  apply List.ext_getElem
  · rw [siteEnt_len, entL18_len, e1]; rfl
  · intro i hi1 hi2
    have hi : i < cntA k K im0 mem0 p x := by rw [siteEnt_len, e1] at hi1; simpa using hi1
    rw [← gb_eq _ _ hi1, ← gb_eq _ _ hi2, siteEnt_get _ _ _ _ _ (by rw [e1]; simpa using hi), e2, e3 i hi]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
variable {n k K d m : ℕ} {im0 : ℤ → ℤ} {mem0 : ℤ → ℝ} {p SC SB LST LCb NLb FH W STK : ℤ}
lemma idx_facts18 (hc : RCtx n k K d m im0 mem0 p SC SB LST LCb NLb FH W STK) (v : ℤ → ℤ)
    (hv : ∀ a < SC, v a = im0 a) (hI : IdxOK n k K d im0 mem0 p SC SB LST v) (hd : degOK n k K d im0 mem0 p) :
    (∀ x : ℤ, 0 ≤ x → x < n → ∀ t, t ∈ siteEnt v SC SB x ↔ t ∈ actL k K mem0 p ∧ x ∈ sitesL v t) ∧
    (∀ x : ℤ, 0 ≤ x → x < n → 0 ≤ v (SC + x) ∧ v (SC + x) ≤ d) ∧
    (∀ x : ℤ, 0 ≤ x → x < n → SC + x < LCb ∧ SB + x < LCb ∧ 0 ≤ v (SB + x) ∧
      ∀ j : ℤ, 0 ≤ j → j < v (SC + x) → v (SB + x) + j < LCb) := by
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := hc.SC_le
  have hSB := hc.hSB; have hLST := hc.hLST; have hLCb := hc.hLCb
  refine ⟨fun x h1 h2 t => ?_, fun x h1 h2 => ?_, fun x h1 h2 => ?_⟩
  · rw [siteEnt_eq18 hc v hI hd x h1 h2, mem_entL18]
    constructor
    · rintro ⟨ht, hx⟩
      obtain ⟨jr, hj, ha, rfl⟩ := mem_actL18 ht
      obtain ⟨h1, -⟩ := hc.rec_lt hj
      have hw := hc.hwf jr hj (hc.hact jr hj ha)
      refine ⟨ht, ?_⟩
      rwa [sitesL_congr18 (im := v) (im' := im0) hv (by have := (hc.rec_lt hj).2; omega)
        (fun r _ hr => by rw [hv _ (by omega)] at hr; have := hw.2.1; omega) (by omega)]
    · rintro ⟨ht, hx⟩
      obtain ⟨jr, hj, ha, rfl⟩ := mem_actL18 ht
      obtain ⟨h1, -⟩ := hc.rec_lt hj
      have hw := hc.hwf jr hj (hc.hact jr hj ha)
      refine ⟨ht, ?_⟩
      rwa [← sitesL_congr18 (im := v) (im' := im0) hv (by have := (hc.rec_lt hj).2; omega)
        (fun r _ hr => by rw [hv _ (by omega)] at hr; have := hw.2.1; omega) (by omega)]
  · obtain ⟨e1, -, -⟩ := hI x h1 h2
    rw [e1]; exact ⟨by positivity, by exact_mod_cast hd x h1 h2⟩
  · obtain ⟨e1, e2, -⟩ := hI x h1 h2
    have hxd : 0 ≤ x * d := by positivity
    have hnd : (x + 1) * d ≤ n * d := mul_le_mul_of_nonneg_right (by omega) (by positivity)
    refine ⟨by omega, by omega, by rw [e2]; omega, fun j hj0 hj => ?_⟩
    rw [e1] at hj
    have hcd : (cntA k K im0 mem0 p x : ℤ) ≤ d := by exact_mod_cast hd x h1 h2
    rw [e2]; nlinarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma DFSp_rng18 : ∀ x ∈ DFSp, 500 ≤ x ∧ x < 750 ∧ (x < 701 ∨ x = 709 ∨ x = 710 ∨ 714 ≤ x) := by
  intro x hx
  simp only [DFSp, LEAFp, NEWLp, UNIp, LTBp, BTp, REGp, CSp, TGSGp, RBp, TTp, CFp, MOBp, TMPtrs, mainPtrs, qPtrs,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
  omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma DFSr_rng18 : ∀ x ∈ DFSr, 500 ≤ x ∧ x < 750 := by
  intro x hx
  simp only [DFSr, LEAFr, MOBr, TMRegs, mainRegs, qRegs, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton] at hx
  omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma notDFSp18 (x : ℕ) (h : x < 500 ∨ 750 ≤ x ∨ (701 ≤ x ∧ x ≤ 708) ∨ x = 712 ∨ x = 713) : x ∉ DFSp := by
  intro hx; have := DFSp_rng18 x hx; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma notDFSr18 (x : ℕ) (h : x < 500 ∨ 750 ≤ x) : x ∉ DFSr := by
  intro hx; have := DFSr_rng18 x hx; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma RDtail_fin (y : MState) :
    let u := RDtail.fin y
    let q := y.core.ptrs 871
    u.intMem = y.intMem ∧ u.core.mem = y.core.mem ∧ (∀ x, x ≠ 873 → u.core.ptrs x = y.core.ptrs x) ∧
    (∀ r, r ≠ 886 → r ≠ 887 → r ≠ 889 → r ≠ 890 → u.core.regs r = y.core.regs r) ∧
    u.core.regs 886 = (y.core.regs 899 - (y.core.regs 701 - y.core.mem (q + 1 + 1) * y.core.regs 888)) /
      y.core.regs 851 ∧
    u.core.regs 887 = (y.core.regs 700 - y.core.mem (q + 1) * y.core.regs 888) / y.core.regs 851 := by
  intro u q
  have E : u = RDtail.fin y := rfl
  simp only [RDtail, sq, Stmt2.fin, pcp, pin, rld, rmu, rsu, rdi] at E
  refine ⟨by rw [E]; simp, by rw [E]; simp, fun x hx => by rw [E]; simp [Function.update_apply, hx],
    fun r a1 a2 a3 a4 => by rw [E]; simp [Function.update_apply, a1, a2, a3, a4], ?_, ?_⟩
  · rw [E]; simp [Function.update_apply, q]
  · rw [E]; simp [Function.update_apply, q]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma RDFS_run (v : MState) (n k d m : ℕ) (hm : 1 ≤ m) (q SC SB LCb NLb W STK : ℤ) (β : ℝ) (S : List ℤ)
    (h871 : v.core.ptrs 871 = q) (h701 : v.core.ptrs 701 = SC) (h702 : v.core.ptrs 702 = SB)
    (h703 : v.core.ptrs 703 = m) (h704 : v.core.ptrs 704 = frameS k d m) (h705 : v.core.ptrs 705 = STK)
    (h706 : v.core.ptrs 706 = W) (h707 : v.core.ptrs 707 = LCb) (h708 : v.core.ptrs 708 = NLb)
    (h712 : v.core.ptrs 712 = 3 + m) (h713 : v.core.ptrs 713 = 3 + m + capB k d m)
    (h10 : v.core.ptrs 10 = 0) (h11 : v.core.ptrs 11 = 1) (h18 : v.core.ptrs 18 = 3 * k + 3)
    (h45 : v.core.ptrs 45 = 2) (h46 : v.core.ptrs 46 = k) (h47 : v.core.ptrs 47 = 4)
    (r850 : v.core.regs 850 = β / 2) (r899 : v.core.regs 899 = 0) (r851 : v.core.regs 851 = β)
    (r852 : v.core.regs 852 = 4)
    (hTab : LindbladStructLearn.Mach.A1.Tab v.intMem) (hW : 36 ≤ W)
    (hS0 : ∀ q ∈ S, 0 < q) (hSnd : S.Nodup)
    (hrec : ∀ t ∈ q :: S, RecBelow v.intMem k t LCb ∧ t + 3 * k + 2 < W)
    (hsite : ∀ t ∈ q :: S, ∀ x ∈ sitesL v.intMem t, 0 ≤ x ∧ x < n)
    (hlet : ∀ t ∈ q :: S, ∀ r : ℤ, 0 ≤ r → r < v.intMem t →
      1 ≤ v.intMem (t + 1 + k + r) ∧ v.intMem (t + 1 + k + r) ≤ 3)
    (hidx : ∀ x : ℤ, 0 ≤ x → x < n → ∀ t, t ∈ siteEnt v.intMem SC SB x ↔ t ∈ S ∧ x ∈ sitesL v.intMem t)
    (hcnt : ∀ x : ℤ, 0 ≤ x → x < n → 0 ≤ v.intMem (SC + x) ∧ v.intMem (SC + x) ≤ d)
    (hidxB : ∀ x : ℤ, 0 ≤ x → x < n → SC + x < LCb ∧ SB + x < LCb ∧ 0 ≤ v.intMem (SB + x) ∧
      ∀ j : ℤ, 0 ≤ j → j < v.intMem (SC + x) → v.intMem (SB + x) + j < LCb)
    (hlay : 36 ≤ LCb ∧ LCb + m ≤ NLb ∧ NLb + k * d ≤ W ∧ W + LEAFi k m ≤ STK) :
    Runs RDFS v (fun u => cpx (u.core.regs 886) (u.core.regs 887) =
        (LindbladStructLearn.Gibbs.Tm (LindbladStructLearn.Gibbs.recP (n := n) v.intMem k q)
          (LindbladStructLearn.Gibbs.recP v.intMem k) (zF v.core.mem k (β / 2)) m S.toFinset -
          (4 : ℂ) ^ (v.intMem q).toNat * cAt v.core.mem (q + 1)) / (-(Complex.I * β)) ∧
      (∀ x, x ∉ RDp18 → u.core.ptrs x = v.core.ptrs x) ∧ (∀ r, r ∉ RDr18 → u.core.regs r = v.core.regs r) ∧
      (∀ a, a < LCb → u.intMem a = v.intMem a) ∧ (∀ a, a < W → u.core.mem a = v.core.mem a))
      (DFScost k d m + k * 4 + 18) := by
  obtain ⟨⟨rq0, rqk, rq1, rq2⟩, rqW⟩ := hrec q (List.mem_cons_self ..)
  show Runs (.seq (pcp 700 871) (.seq (rad 600 850 899) (.seq DFS (.seq (rcn 888 1) (.seq (ild 876 871)
    (.seq (ps 877 0) (.seq (.loop 876 877 POW4) RDtail))))))) _ _ _
  refine Runs.ins_le (i := .core (.pcopy 700 871)) trivial ?_ (c := 1 + (DFScost k d m + (3 + (k * 4 + 1 + 12)))) (by omega)
  refine Runs.ins_le (i := .core (.add 600 850 899)) trivial ?_ (c := DFScost k d m + (3 + (k * 4 + 1 + 12))) (by omega)
  set v1 := ains (.core (.add 600 850 899)) (ains (.core (.pcopy 700 871)) v) with hv1
  have v1i : v1.intMem = v.intMem := by rw [hv1]; simp
  have v1m : v1.core.mem = v.core.mem := by rw [hv1]; simp
  have v1p : ∀ x, x ≠ 700 → v1.core.ptrs x = v.core.ptrs x := fun x hx => by rw [hv1]; simp [Function.update_apply, hx]
  have v1r : ∀ r, r ≠ 600 → v1.core.regs r = v.core.regs r := fun r hr => by rw [hv1]; simp [Function.update_apply, hr]
  have p7 : ∀ x, x ≠ 700 → v.core.ptrs x = v1.core.ptrs x := fun x hx => (v1p x hx).symm
  have hD := DFS_run v1 n k d m hm q SC SB LCb NLb W STK (β / 2) S (by rw [hv1]; simp [h871])
    (by rw [v1p 701 (by decide), h701]) (by rw [v1p 702 (by decide), h702]) (by rw [v1p 703 (by decide), h703])
    (by rw [v1p 704 (by decide), h704]) (by rw [v1p 705 (by decide), h705]) (by rw [v1p 706 (by decide), h706])
    (by rw [v1p 707 (by decide), h707]) (by rw [v1p 708 (by decide), h708]) (by rw [v1p 712 (by decide), h712])
    (by rw [v1p 713 (by decide), h713]) (by rw [v1p 10 (by decide), h10]) (by rw [v1p 11 (by decide), h11])
    (by rw [v1p 18 (by decide), h18]) (by rw [v1p 45 (by decide), h45]) (by rw [v1p 46 (by decide), h46])
    (by rw [v1p 47 (by decide), h47]) (by rw [hv1]; simp [r850, r899]) (by rw [v1i]; exact hTab) hW hS0 hSnd
    (by rw [v1i]; exact hrec) (by rw [v1i]; exact hsite) (by rw [v1i]; exact hlet) (by rw [v1i]; exact hidx)
    (by rw [v1i]; exact hcnt) (by rw [v1i]; exact hidxB) hlay
  refine Runs.seq_le hD (fun u1 hu1 => ?_) (c2 := 3 + (k * 4 + 1 + 12)) le_rfl
  obtain ⟨-, -, u1p, u1r, u1i, u1m, u1T⟩ := hu1
  rw [v1i, v1m] at u1T
  have u1p' : ∀ x, x ∉ DFSp → x ≠ 700 → u1.core.ptrs x = v.core.ptrs x := fun x h1 h2 => by rw [u1p x h1, v1p x h2]
  have u1r' : ∀ r, r ∉ DFSr → r ≠ 600 → u1.core.regs r = v.core.regs r := fun r h1 h2 => by rw [u1r r h1, v1r r h2]
  refine Runs.ins_le (i := .core (.const 888 1)) trivial ?_ (c := 2 + (k * 4 + 1 + 12)) (by omega)
  refine Runs.ins_le (i := .integerLoad 876 871) trivial ?_ (c := 1 + (k * 4 + 1 + 12)) (by omega)
  refine Runs.ins_le (i := .core (.pset 877 0)) trivial ?_ (c := (k * 4 + 1 + 12)) (by omega)
  set u2 := ains (.core (.pset 877 0)) (ains (.integerLoad 876 871) (ains (.core (.const 888 1)) u1)) with hu2
  have e871 : u1.core.ptrs 871 = q := by rw [u1p' 871 (notDFSp18 _ (by omega)) (by decide), h871]
  have u2i : u2.intMem = u1.intMem := by rw [hu2]; simp
  have u2m : u2.core.mem = u1.core.mem := by rw [hu2]; simp
  have u2p : ∀ x, x ≠ 876 → x ≠ 877 → u2.core.ptrs x = u1.core.ptrs x := fun x a b => by
    rw [hu2]; simp [Function.update_apply, a, b]
  have u2r : ∀ r, r ≠ 888 → u2.core.regs r = u1.core.regs r := fun r hr => by rw [hu2]; simp [Function.update_apply, hr]
  have hqv : u1.intMem q = v.intMem q := by rw [u1i q (by omega), v1i]
  set N := (v.intMem q).toNat with hN
  have hNk : N ≤ k := by omega
  have u2876 : u2.core.ptrs 876 = N := by rw [hu2]; simp [e871, hqv, hN]; omega
  have u2r852 : u2.core.regs 852 = 4 := by rw [u2r 852 (by decide), u1r' 852 (notDFSr18 _ (by omega)) (by decide), r852]
  
  let Inv : ℕ → MState → Prop := fun r w => w.core.ptrs 877 = r ∧ (∀ x, x ≠ 877 → w.core.ptrs x = u2.core.ptrs x) ∧
    w.core.regs 888 = 4 ^ r ∧ (∀ r', r' ≠ 888 → w.core.regs r' = u2.core.regs r') ∧ w.intMem = u2.intMem ∧
    w.core.mem = u2.core.mem
  have hI0 : Inv 0 u2 := ⟨by rw [hu2]; simp, fun _ _ => rfl, by rw [hu2]; simp, fun _ _ => rfl, rfl, rfl⟩
  refine Runs.seq_le (Runs.forLoop (x := 876) (y := 877) (b := POW4) Inv N 2
    (fun r w hw => ⟨by rw [hw.2.1 876 (by decide), u2876], hw.1⟩) (fun r hr w hw => ?_) u2 hI0)
    (fun u3 hu3 => ?_) (c2 := 12) (by nlinarith)
  · obtain ⟨w877, wp, w888, wr, wi, wm⟩ := hw
    refine Runs.of_fin (by simp [POW4, sq, Stmt2.NoLoop, Plain]) ?_ (by simp [POW4, sq, Stmt2.steps])
    simp only [POW4, sq, Stmt2.fin, rmu, pin, ains_mul, ains_pinc, tick]
    have w852 : w.core.regs 852 = 4 := by rw [wr 852 (by decide), u2r852]
    refine ⟨by simp [Function.update_apply, w877], fun x hx => by simp [Function.update_apply, hx, wp x hx],
      by simp [Function.update_apply, w888, w852, pow_succ], fun r' hr' => by simp [Function.update_apply, hr', wr r' hr'],
      wi, wm⟩
  obtain ⟨sT, ⟨-, wp, w888, wr, wi, wm⟩, rfl⟩ := hu3
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := RDtail_fin (tick sT)
  refine Runs.of_fin (by simp [RDtail, sq, Stmt2.NoLoop, Plain]) ?_
    ((Stmt2.steps_le_msteps _ _).trans (by simp [RDtail, sq, Stmt2.msteps]))
  simp only [tick_ptrs, tick_regs, tick_mem, tick_intMem] at c1 c2 c3 c4 c5 c6
  have s871 : sT.core.ptrs 871 = q := by rw [wp 871 (by decide), u2p 871 (by decide) (by decide), e871]
  have sr : ∀ r, r ≠ 888 → r ≠ 600 → r ∉ DFSr → sT.core.regs r = v.core.regs r := fun r a b c => by
    rw [wr r a, u2r r a, u1r' r c b]
  have s700 : sT.core.regs 700 = u1.core.regs 700 := by rw [wr 700 (by decide), u2r 700 (by decide)]
  have s701 : sT.core.regs 701 = u1.core.regs 701 := by rw [wr 701 (by decide), u2r 701 (by decide)]
  have smem : ∀ a, a < W → sT.core.mem a = v.core.mem a := fun a ha => by
    rw [wm, u2m, u1m a ha, v1m]
  have s899 : sT.core.regs 899 = 0 := by rw [sr 899 (by decide) (by decide) (notDFSr18 _ (by omega)), r899]
  have s851 : sT.core.regs 851 = β := by rw [sr 851 (by decide) (by decide) (notDFSr18 _ (by omega)), r851]
  have sm1 : sT.core.mem (q + 1) = v.core.mem (q + 1) := smem _ (by omega)
  have sm2 : sT.core.mem (q + 1 + 1) = v.core.mem (q + 1 + 1) := smem _ (by omega)
  simp only [s871, s700, s701, w888, s899, s851, sm1, sm2] at c5 c6
  refine ⟨?_, fun x hx => ?_, fun r hr => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · rw [c5, c6, cpx_div18, ← u1T]
    congr 2
    unfold cAt; push_cast; rfl
  · simp only [RDp18, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    rw [c3 x hx.2.2.1, wp x hx.2.2.2.2, u2p x hx.2.2.2.1 hx.2.2.2.2, u1p' x hx.1 hx.2.1]
  · simp only [RDr18, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    rw [c4 r hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2.2.1 hr.2.2.2.2.2.2, sr r hr.2.2.2.2.1 hr.2.1 hr.1]
  · rw [c1, wi, u2i, u1i a ha, v1i]
  · rw [c2, smem a ha]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
variable {n k K d m : ℕ} {im0 : ℤ → ℤ} {mem0 : ℤ → ℝ} {p SC SB LST LCb NLb FH W STK : ℤ}
lemma IdxOK_congr18 (hc : RCtx n k K d m im0 mem0 p SC SB LST LCb NLb FH W STK) (hd : degOK n k K d im0 mem0 p)
    {v t : ℤ → ℤ} (hvt : ∀ a < LCb, v a = t a) (hI : IdxOK n k K d im0 mem0 p SC SB LST t) :
    IdxOK n k K d im0 mem0 p SC SB LST v := by
  obtain ⟨l1, -, -, -, l5, -⟩ := hc.SC_le
  have hSB := hc.hSB; have hLST := hc.hLST; have hLCb := hc.hLCb
  intro x h1 h2
  obtain ⟨e1, e2, e3⟩ := hI x h1 h2
  have hxd : 0 ≤ x * d := by positivity
  have hnd : (x + 1) * d ≤ n * d := mul_le_mul_of_nonneg_right (by omega) (by positivity)
  refine ⟨by rw [hvt _ (by omega), e1], by rw [hvt _ (by omega), e2], fun i hi => ?_⟩
  have hcd : (i : ℤ) < d := by have := hd x h1 h2; omega
  rw [hvt _ (by nlinarith), e3 i hi]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma RBtail_fin (y : MState) :
    let u := RBtail.fin y
    u.intMem = y.intMem ∧ u.core.regs = y.core.regs ∧
    u.core.mem = Function.update (Function.update y.core.mem (y.core.ptrs 884) (y.core.regs 886))
      (y.core.ptrs 884 + 1) (y.core.regs 887) ∧
    (∀ x, x ≠ 870 → x ≠ 871 → x ≠ 872 → x ≠ 884 → u.core.ptrs x = y.core.ptrs x) ∧
    u.core.ptrs 870 = y.core.ptrs 870 + 1 ∧ u.core.ptrs 871 = y.core.ptrs 871 + y.core.ptrs 18 ∧
    u.core.ptrs 872 = y.core.ptrs 872 - 1 - 1 - 1 ∧ u.core.ptrs 884 = y.core.ptrs 884 + 1 + 1 := by
  intro u
  have E : u = RBtail.fin y := rfl
  simp only [RBtail, sq, Stmt2.fin, rst, pin, pad, pde] at E
  refine ⟨by rw [E]; simp, by rw [E]; simp, by rw [E]; simp [Function.update_apply],
    fun x a1 a2 a3 a4 => by rw [E]; simp [Function.update_apply, a1, a2, a3, a4], ?_, ?_, ?_, ?_⟩ <;>
    (rw [E]; simp [Function.update_apply])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma notRLp18 (x : ℕ) (h : x < 500 ∨ (750 ≤ x ∧ x ≠ 870 ∧ x ≠ 871 ∧ x ≠ 872 ∧ x ≠ 873 ∧ x ≠ 876 ∧ x ≠ 877 ∧
    x ≠ 884) ∨ (701 ≤ x ∧ x ≤ 708) ∨ x = 712 ∨ x = 713) : x ∉ RLp18 := by
  have h1 := notDFSp18 x (by omega)
  intro hx
  simp only [RLp18, RDp18, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with (hx | hx) | hx
  · exact h1 hx
  · omega
  · omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma notRLr18 (r : ℕ) (h : r < 500 ∨ (750 ≤ r ∧ r ≠ 874 ∧ r ≠ 886 ∧ r ≠ 887 ∧ r ≠ 888 ∧ r ≠ 889 ∧ r ≠ 890)) :
    r ∉ RLr18 := by
  have h1 := notDFSr18 r (by omega)
  intro hx
  simp only [RLr18, RDr18, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with (hx | hx) | hx
  · exact h1 hx
  · omega
  · omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma RDp_sub18 {x : ℕ} (h : x ∉ RLp18) : x ∉ RDp18 := fun h' => h (Finset.mem_union_left _ h')
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma RDr_sub18 {r : ℕ} (h : r ∉ RLr18) : r ∉ RDr18 := fun h' => h (Finset.mem_union_left _ h')
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
variable {n k K d m : ℕ} {im0 : ℤ → ℤ} {mem0 : ℤ → ℝ} {p SC SB LST LCb NLb FH W STK : ℤ}
lemma recBelowSC18 (hc : RCtx n k K d m im0 mem0 p SC SB LST LCb NLb FH W STK) (v : ℤ → ℤ)
    (hv : ∀ a < SC, v a = im0 a) {jr : ℕ} (hj : jr < K) (hf : facR mem0 jr ≠ 0) :
    RecBelow v k (recA k p jr) SC := by
  obtain ⟨h1, h2⟩ := hc.rec_lt hj
  obtain ⟨w0, wk, -, -⟩ := hc.hwf jr hj hf
  rw [RecBelow, hv _ (by omega)]
  exact ⟨w0, wk, by omega, by omega⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
variable {n k K d m : ℕ} {im0 : ℤ → ℤ} {mem0 : ℤ → ℝ} {p SC SB LST LCb NLb FH W STK : ℤ}
lemma FhR_eq18 (hc : RCtx n k K d m im0 mem0 p SC SB LST LCb NLb FH W STK) (β : ℝ) (v : ℤ → ℤ) (vm : ℤ → ℝ)
    (hv : ∀ a < SC, v a = im0 a) (hvm : ∀ a < SC, vm a = mem0 a) {jr : ℕ} (hj : jr < K)
    (hf : facR mem0 jr ≠ 0) :
    (LindbladStructLearn.Gibbs.Tm (LindbladStructLearn.Gibbs.recP (n := n) v k (recA k p jr))
          (LindbladStructLearn.Gibbs.recP v k) (zF vm k (β / 2)) m (actL k K mem0 p).toFinset -
          (4 : ℂ) ^ (v (recA k p jr)).toNat * cAt vm (recA k p jr + 1)) / (-(Complex.I * β)) =
      FhR n k K m im0 mem0 p β jr := by
  obtain ⟨h1, h2⟩ := hc.rec_lt hj
  unfold FhR
  rw [LindbladStructLearn.Gibbs.recP_congr18 hv (recBelowSC18 hc v hv hj hf), hv _ (by omega)]
  have hcA : cAt vm (recA k p jr + 1) = cAt mem0 (recA k p jr + 1) := by
    unfold cAt; rw [hvm _ (by omega), hvm _ (by omega)]
  rw [hcA, LindbladStructLearn.Gibbs.Tm_congr18 _ m (Q' := LindbladStructLearn.Gibbs.recP im0 k)
    (z' := zF mem0 k (β / 2)) (fun i hi => ?_)]
  obtain ⟨jr', hj', ha, rfl⟩ := mem_actL18 (List.mem_toFinset.1 hi)
  obtain ⟨g1, g2⟩ := hc.rec_lt hj'
  exact ⟨LindbladStructLearn.Gibbs.recP_congr18 hv (recBelowSC18 hc v hv hj' (hc.hact jr' hj' ha)),
    zF_congr18 (hvm _ (by omega)) (hvm _ (by omega))⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma RLloop_run (t1 : MState) (n k K d m : ℕ) (β : ℝ) (im0 : ℤ → ℤ) (mem0 : ℤ → ℝ)
    (p SC SB LST LCb NLb FH W STK : ℤ) (hc : RCtx n k K d m im0 mem0 p SC SB LST LCb NLb FH W STK)
    (hI : degOK n k K d im0 mem0 p → IdxOK n k K d im0 mem0 p SC SB LST t1.intMem)
    (hlo : ∀ a < SC, t1.intMem a = im0 a) (hmem : ∀ a < FH, t1.core.mem a = mem0 a)
    (h10 : t1.core.ptrs 10 = 0) (h11 : t1.core.ptrs 11 = 1) (h14 : t1.core.ptrs 14 = K)
    (h18 : t1.core.ptrs 18 = 3 * k + 3) (h45 : t1.core.ptrs 45 = 2) (h46 : t1.core.ptrs 46 = k)
    (h47 : t1.core.ptrs 47 = 4) (h701 : t1.core.ptrs 701 = SC) (h702 : t1.core.ptrs 702 = SB)
    (h703 : t1.core.ptrs 703 = m) (h704 : t1.core.ptrs 704 = frameS k d m) (h705 : t1.core.ptrs 705 = STK)
    (h706 : t1.core.ptrs 706 = W) (h707 : t1.core.ptrs 707 = LCb) (h708 : t1.core.ptrs 708 = NLb)
    (h712 : t1.core.ptrs 712 = 3 + m) (h713 : t1.core.ptrs 713 = 3 + m + capB k d m)
    (h871 : t1.core.ptrs 871 = recA k p 0) (h872 : t1.core.ptrs 872 = -2) (h884 : t1.core.ptrs 884 = FH)
    (h870 : t1.core.ptrs 870 = 0) (h830 : t1.core.ptrs 830 = if degOK n k K d im0 mem0 p then 0 else 1)
    (r850 : t1.core.regs 850 = β / 2) (r851 : t1.core.regs 851 = β) (r852 : t1.core.regs 852 = 4)
    (r899 : t1.core.regs 899 = 0) :
    Runs (.loop 14 870 RB1R) t1 (fun u => (∀ jr < K, cAt u.core.mem (FH + 2 * jr) = expR18 n k K d m im0 mem0 p β jr) ∧
      (∀ a < FH, u.core.mem a = mem0 a) ∧ (∀ a < LCb, u.intMem a = t1.intMem a) ∧
      (∀ x, x ∉ RLp18 → u.core.ptrs x = t1.core.ptrs x) ∧ (∀ r, r ∉ RLr18 → u.core.regs r = t1.core.regs r))
      (K * (DFScost k d m + k * 4 + 32 + 2) + 1) := by
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := hc.SC_le
  have hNLb := hc.hNLb; have hSTK := hc.hSTK
  have hkd : (0 : ℤ) ≤ k * d := by positivity
  let Inv : ℕ → MState → Prop := fun j w => w.core.ptrs 871 = recA k p j ∧ w.core.ptrs 872 = -2 - 3 * (j : ℤ) ∧
    w.core.ptrs 884 = FH + 2 * j ∧ w.core.ptrs 870 = j ∧ (∀ x, x ∉ RLp18 → w.core.ptrs x = t1.core.ptrs x) ∧
    (∀ r, r ∉ RLr18 → w.core.regs r = t1.core.regs r) ∧ (∀ a < LCb, w.intMem a = t1.intMem a) ∧
    (∀ a < FH, w.core.mem a = mem0 a) ∧ (∀ jr < j, cAt w.core.mem (FH + 2 * jr) = expR18 n k K d m im0 mem0 p β jr)
  have hI0 : Inv 0 t1 := ⟨h871, by rw [h872]; simp, by rw [h884]; simp, by rw [h870]; simp, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, hmem, fun jr hjr => absurd hjr (by omega)⟩
  refine (Runs.forLoop (x := 14) (y := 870) (b := RB1R) Inv K (DFScost k d m + k * 4 + 32)
    (fun j w hw => ⟨by rw [hw.2.2.2.2.1 14 (notRLp18 _ (by omega)), h14], hw.2.2.2.1⟩) (fun j hj w hw => ?_)
    t1 hI0).mono (fun u hu => ?_) le_rfl
  · obtain ⟨w871, w872, w884, w870, wp, wr, wi, wm, wc⟩ := hw
    have wpt : ∀ x, x ∉ RLp18 → (tick w).core.ptrs x = t1.core.ptrs x := fun x hx => by rw [tick_ptrs, wp x hx]
    show Runs (.seq (rld 874 872) (.seq (rmu 874 874 874) (.seq (.iteR 874 (sq [rcn 886 0, rcn 887 0])
      (.ite 830 10 RDFS (sq [rcn 886 0, rcn 887 0]))) RBtail))) _ _ _
    refine Runs.ins_le (i := .core (.load 874 872)) trivial ?_ (c := 1 + (DFScost k d m + k * 4 + 21 + 9)) (by omega)
    refine Runs.ins_le (i := .core (.mul 874 874 874)) trivial ?_ (c := (DFScost k d m + k * 4 + 21 + 9)) (by omega)
    set w2 := ains (.core (.mul 874 874 874)) (ains (.core (.load 874 872)) (tick w)) with hw2
    have hf : w.core.mem (w.core.ptrs 872) = facR mem0 j := by
      rw [w872, wm _ (by omega)]; rfl
    have w2r874 : w2.core.regs 874 = facR mem0 j * facR mem0 j := by rw [hw2]; simp [hf]
    have w2r : ∀ r, r ≠ 874 → w2.core.regs r = w.core.regs r := fun r hr => by
      rw [hw2]; simp [Function.update_apply, hr]
    have w2p : w2.core.ptrs = w.core.ptrs := by rw [hw2]; simp
    have w2i : w2.intMem = w.intMem := by rw [hw2]; simp
    have w2m : w2.core.mem = w.core.mem := by rw [hw2]; simp
    let P : MState → Prop := fun z => cpx (z.core.regs 886) (z.core.regs 887) = expR18 n k K d m im0 mem0 p β j ∧
      (∀ x, x ∉ RDp18 → z.core.ptrs x = w.core.ptrs x) ∧ (∀ r, r ∉ RLr18 → z.core.regs r = w.core.regs r) ∧
      (∀ a < LCb, z.intMem a = w.intMem a) ∧ (∀ a < W, z.core.mem a = w.core.mem a)
    
    have hZ : ∀ z : MState, z.core.ptrs = w.core.ptrs → (∀ r, r ≠ 874 → z.core.regs r = w.core.regs r) →
        z.intMem = w.intMem → z.core.mem = w.core.mem → expR18 n k K d m im0 mem0 p β j = 0 →
        Runs (sq [rcn 886 0, rcn 887 0]) z (fun s' => P (tick s')) 2 := by
      intro z zp zr zi zm he
      refine Runs.of_fin (by simp [sq, Stmt2.NoLoop, Plain]) ?_ (by simp [sq, Stmt2.steps])
      simp only [sq, Stmt2.fin, rcn, ains_const, tick]
      refine ⟨by simp [Function.update_apply, he, cpx]; rfl, fun x _ => by simp [zp], fun r hr => ?_,
        fun a _ => by simp [zi], fun a _ => by simp [zm]⟩
      simp only [RLr18, RDr18, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      simp [Function.update_apply, hr.1.2.2.1, hr.1.2.2.2.1, zr r hr.2]
    refine Runs.seq_le (Q := P) ?_ (fun z hz => ?_) (c1 := DFScost k d m + k * 4 + 21) (c2 := 9) le_rfl
    · by_cases hf0 : facR mem0 j = 0
      · have hc0 : w2.core.regs 874 ≤ 0 := by rw [w2r874, hf0]; simp
        have he : expR18 n k K d m im0 mem0 p β j = 0 := by unfold expR18; rw [if_neg (fun h => h.1 hf0)]
        refine (Runs.iteR_t hc0 ((hZ (tick w2) (by rw [tick_ptrs, w2p]) (fun r hr => by rw [tick_regs, w2r r hr])
          (by rw [tick_intMem, w2i]) (by rw [tick_mem, w2m]) he).mono (fun s' hs' => ?_) le_rfl)).mono
          (fun s' hs' => hs') (by omega)
        exact ⟨hs'.1, hs'.2.1, hs'.2.2.1, hs'.2.2.2.1, hs'.2.2.2.2⟩
      · have hc0 : ¬ w2.core.regs 874 ≤ 0 := by
          rw [w2r874]; exact not_le.2 (mul_self_pos.2 hf0)
        refine (Runs.iteR_f (c := DFScost k d m + k * 4 + 19) hc0 ?_).mono (fun s' hs' => hs') le_rfl
        have e830 : (tick w2).core.ptrs 830 = if degOK n k K d im0 mem0 p then 0 else 1 := by
          rw [tick_ptrs, w2p, wp 830 (notRLp18 _ (by omega)), h830]
        have e10 : (tick w2).core.ptrs 10 = 0 := by rw [tick_ptrs, w2p, wp 10 (notRLp18 _ (by omega)), h10]
        by_cases hd : degOK n k K d im0 mem0 p
        · have hc1 : (tick w2).core.ptrs 830 ≤ (tick w2).core.ptrs 10 := by rw [e830, e10, if_pos hd]
          refine (Runs.ite_t hc1 ?_).mono (fun s' hs' => hs') le_rfl
          set v := tick (tick w2) with hv
          have vp : ∀ x, x ∉ RLp18 → v.core.ptrs x = t1.core.ptrs x := fun x hx => by
            rw [hv, tick_ptrs, tick_ptrs, w2p, wp x hx]
          have vr : ∀ r, r ∉ RLr18 → v.core.regs r = t1.core.regs r := fun r hr => by
            have : r ≠ 874 := fun h => hr (by subst h; simp [RLr18])
            rw [hv, tick_regs, tick_regs, w2r r this, wr r hr]
          have vi : ∀ a < LCb, v.intMem a = t1.intMem a := fun a ha => by
            rw [hv, tick_intMem, tick_intMem, w2i, wi a ha]
          have vlo : ∀ a < SC, v.intMem a = im0 a := fun a ha => by rw [vi a (by omega), hlo a ha]
          have vm : ∀ a < FH, v.core.mem a = mem0 a := fun a ha => by
            rw [hv, tick_mem, tick_mem, w2m, wm a ha]
          obtain ⟨ix1, ix2, ix3⟩ := idx_facts18 hc v.intMem vlo (IdxOK_congr18 hc hd vi (hI hd)) hd
          have hrf := rec_facts18 hc v.intMem vlo hj hf0
          have hS : ∀ t ∈ actL k K mem0 p, (RecBelow v.intMem k t LCb ∧ t + 3 * k + 2 < W) ∧
              (∀ x ∈ sitesL v.intMem t, 0 ≤ x ∧ x < n) ∧
              (∀ r : ℤ, 0 ≤ r → r < v.intMem t → 1 ≤ v.intMem (t + 1 + k + r) ∧ v.intMem (t + 1 + k + r) ≤ 3) := by
            intro t ht
            obtain ⟨jr, hjr, ha, rfl⟩ := mem_actL18 ht
            exact rec_facts18 hc v.intMem vlo hjr (hc.hact jr hjr ha)
          have hR := RDFS_run v n k d m hc.hm (recA k p j) SC SB LCb NLb W STK β (actL k K mem0 p)
            (by rw [hv, tick_ptrs, tick_ptrs, w2p, w871])
            (by rw [vp 701 (notRLp18 _ (by omega)), h701]) (by rw [vp 702 (notRLp18 _ (by omega)), h702])
            (by rw [vp 703 (notRLp18 _ (by omega)), h703]) (by rw [vp 704 (notRLp18 _ (by omega)), h704])
            (by rw [vp 705 (notRLp18 _ (by omega)), h705]) (by rw [vp 706 (notRLp18 _ (by omega)), h706])
            (by rw [vp 707 (notRLp18 _ (by omega)), h707]) (by rw [vp 708 (notRLp18 _ (by omega)), h708])
            (by rw [vp 712 (notRLp18 _ (by omega)), h712]) (by rw [vp 713 (notRLp18 _ (by omega)), h713])
            (by rw [vp 10 (notRLp18 _ (by omega)), h10]) (by rw [vp 11 (notRLp18 _ (by omega)), h11])
            (by rw [vp 18 (notRLp18 _ (by omega)), h18]) (by rw [vp 45 (notRLp18 _ (by omega)), h45])
            (by rw [vp 46 (notRLp18 _ (by omega)), h46]) (by rw [vp 47 (notRLp18 _ (by omega)), h47])
            (by rw [vr 850 (notRLr18 _ (by omega)), r850]) (by rw [vr 899 (notRLr18 _ (by omega)), r899])
            (by rw [vr 851 (notRLr18 _ (by omega)), r851]) (by rw [vr 852 (notRLr18 _ (by omega)), r852])
            (tab_congr18 (fun a ha => vlo a (by omega)) hc.hTab) (by omega)
            (fun t ht => by have := (hc.rec_lt (mem_actL18 ht).choose_spec.1).2
                            rw [(mem_actL18 ht).choose_spec.2.2]; omega)
            (actL_nodup18 k K mem0 p)
            (fun t ht => by rcases List.mem_cons.1 ht with rfl | ht; exact hrf.1; exact (hS t ht).1)
            (fun t ht => by rcases List.mem_cons.1 ht with rfl | ht; exact hrf.2.1; exact (hS t ht).2.1)
            (fun t ht => by rcases List.mem_cons.1 ht with rfl | ht; exact hrf.2.2; exact (hS t ht).2.2)
            ix1 ix2 ix3 ⟨by omega, by omega, by omega, by omega⟩
          refine hR.mono (fun z hz => ?_) le_rfl
          obtain ⟨z1, z2, z3, z4, z5⟩ := hz
          refine ⟨?_, fun x hx => by rw [tick_ptrs, z2 x hx, hv, tick_ptrs, tick_ptrs, w2p], fun r hr => ?_,
            fun a ha => by rw [tick_intMem, z4 a ha, hv, tick_intMem, tick_intMem, w2i],
            fun a ha => by rw [tick_mem, z5 a ha, hv, tick_mem, tick_mem, w2m]⟩
          · rw [tick_regs, z1, FhR_eq18 hc β v.intMem v.core.mem vlo (fun a ha => vm a (by omega)) hj hf0]
            unfold expR18; rw [if_pos ⟨hf0, hd⟩]
          · have : r ≠ 874 := fun h => hr (by subst h; simp [RLr18])
            rw [tick_regs, z3 r (RDr_sub18 hr), hv, tick_regs, tick_regs, w2r r this]
        · have hc1 : ¬ (tick w2).core.ptrs 830 ≤ (tick w2).core.ptrs 10 := by rw [e830, e10, if_neg hd]; omega
          have he : expR18 n k K d m im0 mem0 p β j = 0 := by unfold expR18; rw [if_neg (fun h => hd h.2)]
          refine (Runs.ite_f hc1 ((hZ (tick (tick w2)) (by rw [tick_ptrs, tick_ptrs, w2p])
            (fun r hr => by rw [tick_regs, tick_regs, w2r r hr]) (by rw [tick_intMem, tick_intMem, w2i])
            (by rw [tick_mem, tick_mem, w2m]) he).mono (fun s' hs' => ?_) le_rfl)).mono (fun s' hs' => hs') (by omega)
          exact ⟨hs'.1, hs'.2.1, hs'.2.2.1, hs'.2.2.2.1, hs'.2.2.2.2⟩
    · obtain ⟨z1, z2, z3, z4, z5⟩ := hz
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := RBtail_fin z
      refine Runs.of_fin (by simp [RBtail, sq, Stmt2.NoLoop, Plain]) ?_
        ((Stmt2.steps_le_msteps _ _).trans (by simp [RBtail, sq, Stmt2.msteps]))
      have zp : ∀ x, x ∉ RLp18 → z.core.ptrs x = t1.core.ptrs x := fun x hx => by rw [z2 x (RDp_sub18 hx), wp x hx]
      have nRD : ∀ x, x = 870 ∨ x = 871 ∨ x = 872 ∨ x = 884 → x ∉ RDp18 := by
        intro x hx h
        simp only [RDp18, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h
        · exact notDFSp18 x (by omega) h
        · omega
      have z884 : z.core.ptrs 884 = FH + 2 * j := by rw [z2 884 (nRD _ (by omega)), w884]
      have z871 : z.core.ptrs 871 = recA k p j := by rw [z2 871 (nRD _ (by omega)), w871]
      have z872 : z.core.ptrs 872 = -2 - 3 * (j : ℤ) := by rw [z2 872 (nRD _ (by omega)), w872]
      have z870 : z.core.ptrs 870 = j := by rw [z2 870 (nRD _ (by omega)), w870]
      have z18 : z.core.ptrs 18 = 3 * k + 3 := by rw [zp 18 (notRLp18 _ (by omega)), h18]
      rw [z884] at c3
      refine ⟨by rw [tick_ptrs, c6, z871, z18, recA_succ], by rw [tick_ptrs, c7, z872]; push_cast; ring,
        by rw [tick_ptrs, c8, z884]; push_cast; ring, by rw [tick_ptrs, c5, z870]; push_cast; ring, fun x hx => ?_,
        fun r hr => by rw [tick_regs, c2, z3 r hr, wr r hr], fun a ha => by rw [tick_intMem, c1, z4 a ha, wi a ha],
        fun a ha => ?_, fun jr hjr => ?_⟩
      · have : x ≠ 870 ∧ x ≠ 871 ∧ x ≠ 872 ∧ x ≠ 884 := by
          refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro h; subst h; simp [RLp18] at hx)
        rw [tick_ptrs, c4 x this.1 this.2.1 this.2.2.1 this.2.2.2, zp x hx]
      · rw [tick_mem, c3, Function.update_apply, if_neg (by omega), Function.update_apply, if_neg (by omega),
          z5 a (by omega), wm a ha]
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hjr with h | rfl
        · have hh : (jr : ℤ) < j := by exact_mod_cast h
          unfold cAt
          rw [tick_mem, c3, Function.update_apply, if_neg (by omega), Function.update_apply, if_neg (by omega),
            Function.update_apply, if_neg (by omega), Function.update_apply, if_neg (by omega),
            z5 _ (by omega), z5 _ (by omega)]
          exact wc jr h
        · unfold cAt
          rw [tick_mem, c3, Function.update_apply, if_neg (by omega), Function.update_apply, if_pos rfl,
            Function.update_apply, if_pos (by ring)]
          exact z1
  · obtain ⟨sT, ⟨-, -, -, -, wp, wr, wi, wm, wc⟩, rfl⟩ := hu
    exact ⟨wc, wm, wi, fun x hx => by rw [tick_ptrs, wp x hx], fun r hr => by rw [tick_regs, wr r hr]⟩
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
    ∀ (t1 : MState) (n k K d m : ℕ) (β : ℝ) (im0 : ℤ → ℤ) (mem0 : ℤ → ℝ)
    (p SC SB LST LCb NLb FH W STK : ℤ) (hc : RCtx n k K d m im0 mem0 p SC SB LST LCb NLb FH W STK)
    (hI : degOK n k K d im0 mem0 p → IdxOK n k K d im0 mem0 p SC SB LST t1.intMem)
    (hlo : ∀ a < SC, t1.intMem a = im0 a) (hmem : ∀ a < FH, t1.core.mem a = mem0 a)
    (h10 : t1.core.ptrs 10 = 0) (h11 : t1.core.ptrs 11 = 1) (h14 : t1.core.ptrs 14 = K)
    (h18 : t1.core.ptrs 18 = 3 * k + 3) (h45 : t1.core.ptrs 45 = 2) (h46 : t1.core.ptrs 46 = k)
    (h47 : t1.core.ptrs 47 = 4) (h701 : t1.core.ptrs 701 = SC) (h702 : t1.core.ptrs 702 = SB)
    (h703 : t1.core.ptrs 703 = m) (h704 : t1.core.ptrs 704 = frameS k d m) (h705 : t1.core.ptrs 705 = STK)
    (h706 : t1.core.ptrs 706 = W) (h707 : t1.core.ptrs 707 = LCb) (h708 : t1.core.ptrs 708 = NLb)
    (h712 : t1.core.ptrs 712 = 3 + m) (h713 : t1.core.ptrs 713 = 3 + m + capB k d m)
    (h871 : t1.core.ptrs 871 = recA k p 0) (h872 : t1.core.ptrs 872 = -2) (h884 : t1.core.ptrs 884 = FH)
    (h870 : t1.core.ptrs 870 = 0) (h830 : t1.core.ptrs 830 = if degOK n k K d im0 mem0 p then 0 else 1)
    (r850 : t1.core.regs 850 = β / 2) (r851 : t1.core.regs 851 = β) (r852 : t1.core.regs 852 = 4)
    (r899 : t1.core.regs 899 = 0),
    Runs (.loop 14 870 RB1R) t1 (fun u => (∀ jr < K, cAt u.core.mem (FH + 2 * jr) = expR18 n k K d m im0 mem0 p β jr) ∧
      (∀ a < FH, u.core.mem a = mem0 a) ∧ (∀ a < LCb, u.intMem a = t1.intMem a) ∧
      (∀ x, x ∉ RLp18 → u.core.ptrs x = t1.core.ptrs x) ∧ (∀ r, r ∉ RLr18 → u.core.regs r = t1.core.regs r))
      (K * (DFScost k d m + k * 4 + 32 + 2) + 1) :=
  @LindbladStructLearn.Mach.B.RLloop_run
end LindbladStructLearn.Mach.B
