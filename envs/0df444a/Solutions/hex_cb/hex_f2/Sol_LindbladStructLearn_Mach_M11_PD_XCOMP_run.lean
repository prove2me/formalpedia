-- Prove2me | solution 1 for LindbladStructLearn.Mach.M11.PD.XCOMP_run
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:12:28.834056+00:00
-- url     : https://prove2.me/submissions/79a85c88-d1b4-408f-8cb0-db87f7f5570f

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Definitions.hex_d5.hex_8d.Def_LindbladStructLearn_Urs
import Definitions.hex_e6.hex_1f.Def_LindbladStructLearn_Learner11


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
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.ins_pred {i : Instr} {b : Stmt2} (hp : Plain i) {s : MState} {Q : MState → Prop} {c : ℕ}
    (h : Runs b (ains i s) Q (c - 1)) (hc : 1 ≤ c) : Runs (.seq (.ins i) b) s Q c :=
  (Runs.ins_seq hp h).mono (fun _ h => h) (by omega)
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Runs.seq_pred {a b : Stmt2} {s : MState} {Q R : MState → Prop} {c1 c : ℕ} (ha : Runs a s Q c1)
    (hb : ∀ s', Q s' → Runs b s' R (c - c1)) (hc : c1 ≤ c) : Runs (.seq a b) s R c :=
  (Runs.seq ha hb).mono (fun _ h => h) (by omega)
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.A1 (Tab phexp letterPhase_eq)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma tab_ph (im : ℤ → ℤ) (h : Tab im) (x y : Fin 4) :
    im (20 + 4 * (x : ℤ) + (y : ℤ)) = (phexp x y : ℤ) := by
  have := (h x y).2; push_cast at this; exact this
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn
open LindbladStructLearn.Mach.R (siteCnt newSites)
open LindbladStructLearn.Mach.A1 (phexp letterPhase_eq)


variable {n k : ℕ}
lemma I_pow_mod4 (e : ℕ) : Complex.I ^ e = Complex.I ^ (e % 4) := by
  conv_lhs => rw [← Nat.div_add_mod e 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
open LindbladStructLearn.Mach.A1 (recCell validD_congr pairOf_congr)
variable {n k : ℕ}
lemma recCell_D (j : ℕ) (hv : validD k (Dseq k n j)) (i : ℕ) : recCell k n j i = Dseq k n j i := by
  unfold recCell; split_ifs with h <;> simp_all
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
open LindbladStructLearn.Mach.A1 (recCell validD_congr pairOf_congr)
variable {n k : ℕ}
lemma rec_cells (im : ℤ → ℤ) (p : ℤ) (h : RecMem n k im p) (j : ℕ) (hj : j < Kc k n)
    (hv : validD k (Dseq k n j)) (i : ℕ) (hi : i ≤ 3 * k) : im (recA k p j + i) = Dseq k n j i := by
  rw [h j hj i hi, recCell_D j hv]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped BigOperators
lemma sum_append {M : Type*} [AddCommMonoid M] (a b : ℕ) (F : (Fin (a + b) → Fin 2) → M) :
    ∑ c : Fin (a + b) → Fin 2, F c = ∑ c1 : Fin a → Fin 2, ∑ c2 : Fin b → Fin 2, F (Fin.append c1 c2) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv a b) (fun p => F (Fin.append p.1 p.2)) F (fun p => rfl)).symm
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
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Rec
variable {n k : ℕ}
lemma letter_lt {D : ℕ → ℕ} (hD : InRange k n D) (i : ℕ) (h1 : k + 1 ≤ i) (h2 : i ≤ 3 * k) : D i < 4 := by
  have := hD i h2; simp only [Rec.rad, show i ≠ 0 by omega, if_false, show ¬ i ≤ k by omega] at this; exact this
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
lemma m4 (k : ℕ) : (t4 k).length = 1 := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m5 : t5.length = 2 := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
lemma toL_val {z : ℤ} (h0 : 0 ≤ z) (h3 : z ≤ 3) : ((toL z : ℕ) : ℤ) = z := by
  simp only [toL]; rw [Nat.mod_eq_of_lt (by omega)]; omega
end LindbladStructLearn.Gibbs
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
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma tab_lm (im : ℤ → ℤ) (hT : Mach.A1.Tab im) : ∀ x y : ℤ, 0 ≤ x → x ≤ 3 → 0 ≤ y → y ≤ 3 →
    Mach.B.lmT im x y = ((letterMul (toL x) (toL y) : ℕ) : ℤ) ∧
      Mach.B.phT im x y = (LindbladStructLearn.Mach.A1.phexp (toL x) (toL y) : ℤ) := by
  intro x y hx0 hx3 hy0 hy3
  have := hT (toL x) (toL y)
  rw [toL_val hx0 hx3, toL_val hy0 hy3] at this
  exact this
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
lemma zBody_fin (t : MState) :
    zBody.fin t = ⟨⟨t.core.pc, t.core.regs,
      Function.update (Function.update (Function.update (Function.update t.core.ptrs 304
        (t.intMem (t.core.ptrs 300))) 300 (t.core.ptrs 300 + t.core.ptrs 18)) 301 (t.core.ptrs 301 - 1 - 1 - 1))
        302 (t.core.ptrs 302 + 1),
      if t.intMem (t.core.ptrs 300) ≤ t.core.ptrs 46 then t.core.mem
      else Function.update t.core.mem (t.core.ptrs 301) (t.core.regs 309)⟩, t.intMem, t.output, t.durations,
      t.work + (if t.intMem (t.core.ptrs 300) ≤ t.core.ptrs 46 then 8 else 9)⟩ := by
  by_cases h : t.intMem (t.core.ptrs 300) ≤ t.core.ptrs 46
  · simp [zBody, sq, Stmt2.fin, ild, pad, pde, pin, rst, skp, pcp, h, Function.update_apply]
    ext q; simp only [Function.update_apply]; split_ifs <;> simp_all
  · simp [zBody, sq, Stmt2.fin, ild, pad, pde, pin, rst, skp, pcp, h, Function.update_apply]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma zBody_steps (t : MState) : zBody.steps t ≤ 9 :=
  (Stmt2.steps_le_msteps _ _).trans (by simp only [Stmt2.msteps, zBody, sq, ild, pad, pde, pin, rst, skp, pcp]; norm_num)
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
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma keepL_len_le (D : ℕ → ℕ) (keep : ℕ → Bool) : (keepL D keep).length ≤ D 0 := by
  unfold keepL
  exact (List.length_filter_le _ _).trans (by simp)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma compD_zero (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ) :
    compD k D keep f1 f2 0 = (keepL D keep).length := by simp [compD]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma compD_site (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ) (r : ℕ) (hr : r < k) :
    compD k D keep f1 f2 (1 + r) =
      if h : r < (keepL D keep).length then D (1 + (keepL D keep)[r]) else 0 := by
  simp only [compD]
  rw [if_neg (by omega), if_pos (by omega)]
  have e : 1 + r - 1 = r := by omega
  simp only [e]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ h]
  · rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma compD_l1 (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ) (r : ℕ) (hr : r < k) :
    compD k D keep f1 f2 (1 + k + r) =
      if h : r < (keepL D keep).length then f1 ((keepL D keep)[r]) else 0 := by
  simp only [compD]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have e : 1 + k + r - 1 - k = r := by omega
  simp only [e]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ h]
  · rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma compD_l2 (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ) (r : ℕ) (hr : r < k) :
    compD k D keep f1 f2 (1 + 2 * k + r) =
      if h : r < (keepL D keep).length then f2 ((keepL D keep)[r]) else 0 := by
  simp only [compD]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have e : 1 + 2 * k + r - 1 - 2 * k = r := by omega
  simp only [e]
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ h]
  · rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
lemma lmN_lt (a b : ℕ) : lmN a b < 4 := (letterMul (f4 a) (f4 b)).isLt
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
lemma Runs.toEx {st : Stmt2} {s : MState} {Q : MState → Prop} {c : ℕ} (h : Runs st s Q c) :
    ∃ s' m, Exec2 st s s' m ∧ m ≤ c ∧ Q s' := h
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
lemma oval_sum (k n : ℕ) : ∀ (q : ℕ) (D : ℕ → ℕ),
    ∑ i ∈ Finset.range (q + 1), D i * ∏ i' ∈ Finset.Ioc i q, Rec.rad k n i' = Rec.oval k n q D
  | 0, D => by simp [Rec.oval]
  | q + 1, D => by
      rw [Finset.sum_range_succ, Rec.oval, ← oval_sum k n q D, Finset.sum_mul]
      simp only [Finset.Ioc_self, Finset.prod_empty, mul_one]
      congr 1
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [Finset.prod_Ioc_succ_top (by simp at hi; omega), mul_assoc]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
lemma wt_sum (k n : ℕ) (D : ℕ → ℕ) :
    ∑ i ∈ Finset.range (3 * k + 1), D i * wt k n i * (3 * k + 3) = oN k n D * (3 * k + 3) := by
  rw [← Finset.sum_mul]; unfold oN wt; rw [← oval_sum]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rsu rmu rdi skp
theorem LOOK_run (k n z : ℕ) (hn : 1 ≤ n) (hz : z ≤ 4) (s : MState) (p : ℤ) (h12 : s.core.ptrs 12 = p)
    (h405 : s.core.ptrs 405 = n + k + 6) (h447 : s.core.ptrs 447 = 3 * k + 1) (htabs : TabsOK k n s.intMem)
    (D : ℕ → ℕ) (hD : InRange k n D) (hDV : ∀ i ≤ 3 * k, s.intMem (zb k z - i) = D i) :
    ∃ s' m, Exec2 (LOOK k z) s s' m ∧ m ≤ 30 * k + 20 ∧ s'.core.ptrs 440 = recA k p (oN k n D) ∧
      s'.intMem = s.intMem ∧ s'.core.mem = s.core.mem ∧ s'.core.regs = s.core.regs ∧
      ∀ q, (q < 440 ∨ 446 < q) → s'.core.ptrs q = s.core.ptrs q := by
  classical
  let S : ℕ → ℕ := fun j => ∑ i ∈ Finset.range j, D i * wt k n i * (3 * k + 3)
  let Inv : ℕ → MState → Prop := fun j t =>
    t.core.ptrs 440 = p + 1 + (S j : ℤ) ∧ t.core.ptrs 441 = zb k 5 - (j : ℤ) * ((n : ℤ) + k + 6) ∧
    t.core.ptrs 442 = zb k z - j ∧ t.core.ptrs 446 = j ∧
    (∀ q, (q < 440 ∨ 446 < q) → t.core.ptrs q = s.core.ptrs q) ∧ t.intMem = s.intMem ∧
    t.core.mem = s.core.mem ∧ t.core.regs = s.core.regs
  refine Runs.toEx ?_
  simp only [LOOK, B.sq]
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine (Runs.forLoop (x := 447) (y := 446) Inv (3 * k + 1) 7 (fun j t ht => ⟨?_, ht.2.2.2.1⟩)
    (fun j hj t ht => ?_) _ ?_).mono (fun u hu => ?_) (by norm_num; omega)
  · rw [ht.2.2.2.2.1 447 (by norm_num), h447]; push_cast; ring
  · obtain ⟨t440, t441, t442, t446, tp, ti, tm, tr⟩ := ht
    have hj' : j ≤ 3 * k := by omega
    have hDj : t.intMem (t.core.ptrs 442) = D j := by rw [ti, t442, hDV j hj']
    have hT : t.intMem (t.core.ptrs 441 - (D j : ℤ)) = ((D j * wt k n j * (3 * k + 3) : ℕ) : ℤ) := by
      rw [ti, t441, htabs j hj' (D j) (hD j hj').le]
    have t405 : t.core.ptrs 405 = n + k + 6 := by rw [tp 405 (by norm_num), h405]
    refine Runs.of_fin (by simp [lookBody, B.sq, Stmt2.NoLoop, Plain]) ?_ (by simp [lookBody, B.sq, Stmt2.steps])
    simp only [lookBody, B.sq, Stmt2.fin, ild, psb, pad, pde, pin, ains_iload, ains_psub, ains_padd,
      ains_pdec, ains_pinc, tick_eq]
    refine ⟨?_, ?_, ?_, ?_, fun q hq => ?_, ti, tm, tr⟩
    · simp only [Function.update_apply]; simp only [if_true, if_false, show (444:ℕ) ≠ 443 by norm_num,
        show (445:ℕ) ≠ 443 by norm_num, show (445:ℕ) ≠ 444 by norm_num, show (440:ℕ) ≠ 443 by norm_num,
        show (440:ℕ) ≠ 444 by norm_num, show (440:ℕ) ≠ 445 by norm_num, show (440:ℕ) ≠ 441 by norm_num,
        show (440:ℕ) ≠ 442 by norm_num, show (440:ℕ) ≠ 446 by norm_num, show (444:ℕ) ≠ 441 by norm_num, show (441:ℕ) ≠ 443 by norm_num,
        hDj, t440]
      rw [hT]; simp only [S, Finset.sum_range_succ]; push_cast; ring
    · simp [Function.update_apply, t441, t405]; ring
    · simp [Function.update_apply, t442]; ring
    · simp [Function.update_apply, t446]
    · have : q ≠ 440 ∧ q ≠ 441 ∧ q ≠ 442 ∧ q ≠ 443 ∧ q ≠ 444 ∧ q ≠ 445 ∧ q ≠ 446 := by omega
      simp [Function.update_apply, this, tp q hq]
  · refine ⟨?_, ?_, ?_, ?_, fun q hq => ?_, rfl, rfl, rfl⟩
    · simp [S, h12]
    · simp
    · simp
    · simp
    · have : q ≠ 440 ∧ q ≠ 441 ∧ q ≠ 442 ∧ q ≠ 446 := by omega
      simp [Function.update_apply, this]
  · obtain ⟨sT, ⟨t440, -, -, -, tp, ti, tm, tr⟩, rfl⟩ := hu
    refine ⟨?_, ti, tm, tr, fun q hq => by rw [tick_ptrs, tp q hq]⟩
    rw [tick_ptrs, t440]
    simp only [S, recA]; rw [wt_sum]; push_cast; ring
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma keepL_len_le (D : ℕ → ℕ) (keep : ℕ → Bool) : (keepL D keep).length ≤ D 0 := by
  unfold keepL; exact (List.length_filter_le _ _).trans (by simp)
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma keepL_mem_lt {D : ℕ → ℕ} {keep : ℕ → Bool} {r : ℕ} (h : r ∈ keepL D keep) : r < D 0 := by
  unfold keepL at h; simp only [List.mem_filter, List.mem_range] at h; exact h.1
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma keepL_getD_lt (D : ℕ → ℕ) (keep : ℕ → Bool) (r : ℕ) (hr : r < (keepL D keep).length) :
    (keepL D keep).getD r 0 < D 0 := by
  apply keepL_mem_lt (keep := keep)
  rw [List.getD_eq_getElem _ _ hr]; exact List.getElem_mem hr
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable (k : ℕ) (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
lemma compD_zero : compD k D keep f1 f2 0 = (keepL D keep).length := by simp [compD]
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable (k : ℕ) (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
lemma compD_site (r : ℕ) (hr : r < k) : compD k D keep f1 f2 (1 + r) =
    if r < (keepL D keep).length then D (1 + (keepL D keep).getD r 0) else 0 := by
  simp only [compD]
  rw [if_neg (by omega), if_pos (by omega), show 1 + r - 1 = r by omega]
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable (k : ℕ) (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
lemma compD_l1 (r : ℕ) (hr : r < k) : compD k D keep f1 f2 (1 + k + r) =
    if r < (keepL D keep).length then f1 ((keepL D keep).getD r 0) else 0 := by
  simp only [compD]
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), show 1 + k + r - 1 - k = r by omega]
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable (k : ℕ) (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
lemma compD_l2 (r : ℕ) (hr : r < k) : compD k D keep f1 f2 (1 + 2 * k + r) =
    if r < (keepL D keep).length then f2 ((keepL D keep).getD r 0) else 0 := by
  simp only [compD]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show 1 + 2 * k + r - 1 - 2 * k = r by omega]
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable (k : ℕ) (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
lemma compD_inRange (n : ℕ) (hn : 1 ≤ n) (h0 : D 0 ≤ k) (hs : ∀ r < D 0, D (1 + r) < n)
    (h1 : ∀ r < D 0, f1 r < 4) (h2 : ∀ r < D 0, f2 r < 4) : InRange k n (compD k D keep f1 f2) := by
  intro i hi
  have hL := keepL_len_le D keep
  rcases pos_cases (k := k) i hi with rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · rw [compD_zero]; simp only [Rec.rad, if_pos]; omega
  · rw [compD_site k D keep f1 f2 r hr]
    have : Rec.rad k n (1 + r) = n := by simp only [Rec.rad]; rw [if_neg (by omega), if_pos (by omega)]
    rw [this]; split_ifs with h
    · exact hs _ (keepL_getD_lt D keep r h)
    · omega
  · rw [compD_l1 k D keep f1 f2 r hr]
    have : Rec.rad k n (1 + k + r) = 4 := by simp only [Rec.rad]; rw [if_neg (by omega), if_neg (by omega)]
    rw [this]; split_ifs with h
    · exact h1 _ (keepL_getD_lt D keep r h)
    · omega
  · rw [compD_l2 k D keep f1 f2 r hr]
    have : Rec.rad k n (1 + 2 * k + r) = 4 := by simp only [Rec.rad]; rw [if_neg (by omega), if_neg (by omega)]
    rw [this]; split_ifs with h
    · exact h2 _ (keepL_getD_lt D keep r h)
    · omega
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma lmN_lt (a b : ℕ) : lmN a b < 4 := (letterMul (f4 a) (f4 b)).isLt
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma oN_lt (k n : ℕ) (D : ℕ → ℕ) (hD : InRange k n D) : oN k n D < Kc k n := by
  rw [Kc_eq_oW]; exact oval_lt k n _ D hD
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma EF.tick {k n : ℕ} {p : ℤ} {s0 s : MState} (h : EF k n p s0 s) : EF k n p s0 (Mach.tick s) :=
  ⟨h.ptrs, h.regs, h.int, h.mem⟩
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma phN_lt (a b : ℕ) : phN a b < 4 := by
  unfold phN LindbladStructLearn.Mach.A1.phexp; split_ifs <;> omega
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma tab_lm {im : ℤ → ℤ} (h : A1.Tab im) (a b : ℕ) (ha : a < 4) (hb : b < 4) :
    im (4 + 4 * (a : ℤ) + b) = (lmN a b : ℤ) := by
  have := (h (f4 a) (f4 b)).1
  simp only [f4, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  rw [lmN]; simp only [f4, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]; exact_mod_cast this
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma tab_ph {im : ℤ → ℤ} (h : A1.Tab im) (a b : ℕ) (ha : a < 4) (hb : b < 4) :
    im (20 + 4 * (a : ℤ) + b) = (phN a b : ℤ) := by
  have := (h (f4 a) (f4 b)).2
  simp only [f4, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  rw [phN]; simp only [f4, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]; exact_mod_cast this
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11 LindbladStructLearn.Rec
@[simp] lemma sq_nil' : sq [] = skp := rfl
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11 LindbladStructLearn.Rec
@[simp] lemma sq_one' (a : Stmt2) : sq [a] = a := rfl
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11 LindbladStructLearn.Rec
@[simp] lemma sq_cc' (a b : Stmt2) (l : List Stmt2) : sq (a :: b :: l) = .seq a (sq (b :: l)) := rfl
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma keepL_lt {D : ℕ → ℕ} {keep : ℕ → Bool} {r : ℕ} (h : r ∈ keepL D keep) : r < D 0 := by
  unfold keepL at h; simp only [List.mem_filter, List.mem_range] at h; exact h.1
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma keepL_len (D : ℕ → ℕ) (keep : ℕ → Bool) : (keepL D keep).length ≤ D 0 := by
  unfold keepL; exact (List.length_filter_le _ _).trans (by simp)
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma getD_mem' {L : List ℕ} {i : ℕ} (h : i < L.length) : L.getD i 0 ∈ L := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma compD_zero (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ) :
    compD k D keep f1 f2 0 = (keepL D keep).length := by simp [compD]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma compD_site (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ) (r : ℕ) (hr : r < k) :
    compD k D keep f1 f2 (1 + r) =
      if r < (keepL D keep).length then D (1 + (keepL D keep).getD r 0) else 0 := by
  simp only [compD]; rw [if_neg (by omega), if_pos (by omega)]; simp
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma compD_l1 (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ) (r : ℕ) (hr : r < k) :
    compD k D keep f1 f2 (1 + k + r) =
      if r < (keepL D keep).length then f1 ((keepL D keep).getD r 0) else 0 := by
  simp only [compD]; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  simp only [show 1 + k + r - 1 - k = r by omega]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma compD_l2 (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ) (r : ℕ) (hr : r < k) :
    compD k D keep f1 f2 (1 + 2 * k + r) =
      if r < (keepL D keep).length then f2 ((keepL D keep).getD r 0) else 0 := by
  simp only [compD]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  simp only [show 1 + 2 * k + r - 1 - 2 * k = r by omega]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma compD_inRange (hn : 1 ≤ n) {D : ℕ → ℕ} (hD : Rec.InRange k n D) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ)
    (h1 : ∀ r < D 0, f1 r < 4) (h2 : ∀ r < D 0, f2 r < 4) : Rec.InRange k n (compD k D keep f1 f2) := by
  have hs : D 0 ≤ k := Rec.s_le hD
  intro i hi
  rcases Rec.pos_cases i hi with rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · rw [compD_zero]; unfold Rec.rad; simp; have := keepL_len D keep; omega
  · rw [compD_site _ _ _ _ _ hr]
    split_ifs with h
    · have hm := keepL_lt (getD_mem' h)
      have := hD (1 + (keepL D keep).getD r 0) (by omega)
      unfold Rec.rad at this ⊢; rwa [if_neg (by omega), if_pos (by omega)] at this ⊢
    · exact Rec.rad_pos k n hn _
  · unfold Rec.rad
    rw [if_neg (show 1 + k + r ≠ 0 by omega), if_neg (show ¬ 1 + k + r ≤ k by omega), compD_l1 _ _ _ _ _ hr]
    split_ifs with h
    · exact h1 _ (keepL_lt (getD_mem' h))
    · norm_num
  · unfold Rec.rad
    rw [if_neg (show 1 + 2 * k + r ≠ 0 by omega), if_neg (show ¬ 1 + 2 * k + r ≤ k by omega),
      compD_l2 _ _ _ _ _ hr]
    split_ifs with h
    · exact h2 _ (keepL_lt (getD_mem' h))
    · norm_num
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma letter_lt {D : ℕ → ℕ} (hD : Rec.InRange k n D) (r : ℕ) (hr : r < D 0) :
    D (1 + k + r) < 4 ∧ D (1 + 2 * k + r) < 4 := by
  have hs : D 0 ≤ k := Rec.s_le hD
  have a := hD (1 + k + r) (by omega)
  have b := hD (1 + 2 * k + r) (by omega)
  unfold Rec.rad at a b
  rw [if_neg (by omega), if_neg (by omega)] at a b
  exact ⟨a, b⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma lmN_lt (a b : ℕ) : lmN a b < 4 := (letterMul (f4 a) (f4 b)).isLt
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma oN_lt {D : ℕ → ℕ} (hD : Rec.InRange k n D) : oN k n D < Rec.Kc k n := by
  rw [Rec.Kc_eq_oW]; exact Rec.oval_lt k n _ D hD
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma xD_inRange (hn : 1 ≤ n) {D : ℕ → ℕ} (hD : Rec.InRange k n D) :
    Rec.InRange k n (compD k D (fun r => lmN (D (1 + k + r)) (D (1 + 2 * k + r)) != 0)
      (fun r => lmN (D (1 + k + r)) (D (1 + 2 * k + r))) (fun _ => 0)) :=
  compD_inRange hn hD _ _ _ (fun r _ => lmN_lt _ _) (fun _ _ => by norm_num)
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma recA_eq (p : ℤ) (j : ℕ) : recA k p j = p + 1 + j * (3 * k + 3) := rfl
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma scC_ne (hk : 1 ≤ k) (p : ℤ) {j j' : ℕ} (h : j ≠ j') (a b : ℤ) (ha : 0 ≤ a) (ha' : a ≤ 5) (hb : 0 ≤ b)
    (hb' : b ≤ 5) : scC k n p j + a ≠ scC k n p j' + b := by
  intro e
  unfold scC at e; rw [recA_eq, recA_eq] at e
  have e2 : ((j : ℤ) - j') * (3 * k + 3) = b - a := by linarith
  have hk1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have hk' : (6 : ℤ) ≤ 3 * k + 3 := by linarith
  rcases lt_or_gt_of_ne h with h1 | h1
  · have : (j : ℤ) - j' ≤ -1 := by omega
    nlinarith
  · have : (1 : ℤ) ≤ (j : ℤ) - j' := by omega
    nlinarith
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma Bs.trans {p : ℤ} {s0 s1 s2 : MState} (h1 : Bs k n p s0 s1) (h2 : Bs k n p s1 s2) : Bs k n p s0 s2 :=
  ⟨fun q hq => (h2.ptrs q hq).trans (h1.ptrs q hq), fun q hq => (h2.regs q hq).trans (h1.regs q hq),
    fun w hw => (h2.int w hw).trans (h1.int w hw), fun w hw => (h2.mem w hw).trans (h1.mem w hw)⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma Bs.tick {p : ℤ} {s0 s : MState} (h : Bs k n p s0 s) : Bs k n p s0 (Mach.tick s) :=
  ⟨fun q hq => h.ptrs q hq, fun q hq => h.regs q hq, fun w hw => h.int w hw, fun w hw => h.mem w hw⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma recA_pos (p : ℤ) (hp : 36 ≤ p) (j : ℕ) (i : ℕ) : ¬ InZones k (recA k p j + i) := by
  unfold InZones; rw [recA_eq]; intro h; have : (0 : ℤ) ≤ j * (3 * k + 3) := by positivity
  omega
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma tab_noZone (x y : ℕ) (hx : x < 4) (hy : y < 4) :
    ¬ InZones k (4 + 4 * (x : ℤ) + y) ∧ ¬ InZones k (20 + 4 * (x : ℤ) + y) := by
  unfold InZones; constructor <;> omega
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma tabs_noZone (i v : ℕ) : ¬ InZones k (zb k 5 - (i : ℤ) * ((n : ℤ) + k + 6) - (v : ℤ)) := by
  unfold InZones; intro h
  have : (0 : ℤ) ≤ (i : ℤ) * ((n : ℤ) + k + 6) := by positivity
  omega
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma UCtx.of_Bs {p : ℤ} {t : ℝ} {s0 s : MState} (hU : UCtx k n p t s0) (h : Bs k n p s0 s) :
    UCtx k n p t s := by
  have P := fun q (hq : q < 410 ∨ q = 447) => h.ptrs q hq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hU.hp⟩
  · rw [P 0 (by omega)]; exact hU.p0
  · rw [P 10 (by omega)]; exact hU.p10
  · rw [P 11 (by omega)]; exact hU.p11
  · rw [P 12 (by omega)]; exact hU.p12
  · rw [P 14 (by omega)]; exact hU.p14
  · rw [P 18 (by omega)]; exact hU.p18
  · rw [P 43 (by omega)]; exact hU.p43
  · rw [P 45 (by omega)]; exact hU.p45
  · rw [P 46 (by omega)]; exact hU.p46
  · rw [P 47 (by omega)]; exact hU.p47
  · rw [P 401 (by omega)]; exact hU.p401
  · rw [P 402 (by omega)]; exact hU.p402
  · rw [P 404 (by omega)]; exact hU.p404
  · rw [P 405 (by omega)]; exact hU.p405
  · rw [P 447 (by omega)]; exact hU.p447
  · rw [h.regs 532 (by omega)]; exact hU.r532
  · rw [h.regs 550 (by omega)]; exact hU.r550
  · intro x y
    have hx := (tab_noZone (k := k) x y x.isLt y.isLt)
    rw [h.int _ hx.1, h.int _ hx.2]; exact hU.tab x y
  · intro j hj i hi
    rw [h.int _ (recA_pos p hU.hp j i)]; exact hU.recs j hj i hi
  · intro i hi v hv
    rw [h.int _ (tabs_noZone i v)]; exact hU.tabs i hi v hv
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
variable {k n : ℕ}
lemma ADDWC_noloop : ADDWC.NoLoop := by simp [ADDWC, B.sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
variable {k n : ℕ}
lemma ADDWC_steps (y : MState) : ADDWC.steps y ≤ 16 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [ADDWC, B.sq, Stmt2.msteps])
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
variable {k n : ℕ}
lemma ADDWC_fin_eq (y : MState) : ADDWC.fin y =
    addwcRest.fin ((pad 557 557 558).fin ((ps 558 4).fin ((psb 557 440 402).fin y))) := rfl
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
variable {k n : ℕ}
lemma addwcRest_fin (z : MState) (A : ℤ) (hz : z.core.ptrs 557 = A) :
    let w := addwcRest.fin z
    w.intMem = z.intMem ∧
    (∀ q, q ≠ 557 → w.core.ptrs q = z.core.ptrs q) ∧
    (∀ q, q ≠ 559 → q ≠ 560 → q ≠ 595 → w.core.regs q = z.core.regs q) ∧
    (∀ a, w.core.mem a = if a = A then z.core.mem A +
        (z.core.regs 593 * z.core.regs 541 - z.core.regs 594 * z.core.regs 542)
      else if a = A + 1 then z.core.mem (A + 1) +
        (z.core.regs 593 * z.core.regs 542 + z.core.regs 594 * z.core.regs 541) else z.core.mem a) := by
  intro w
  simp only [w, addwcRest, B.sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, B.rad, rsu, rmu, Stmt2.fin]
  refine ⟨by simp, fun q h1 => by simp [Function.update_apply, h1],
    fun q h1 h2 h3 => by simp [Function.update_apply, h1, h2, h3], fun a => ?_⟩
  simp only [ains_load, ains_mul, ains_add, ains_sub, ains_store, ains_pinc, Function.update_apply, hz,
    if_true, show (595 : ℕ) = 560 ↔ False by decide, show (595 : ℕ) = 559 ↔ False by decide,
    show (560 : ℕ) = 559 ↔ False by decide, show (559 : ℕ) = 560 ↔ False by decide,
    show (593 : ℕ) = 560 ↔ False by decide, show (593 : ℕ) = 559 ↔ False by decide,
    show (593 : ℕ) = 595 ↔ False by decide, show (594 : ℕ) = 560 ↔ False by decide,
    show (594 : ℕ) = 559 ↔ False by decide, show (594 : ℕ) = 595 ↔ False by decide,
    show (541 : ℕ) = 560 ↔ False by decide, show (541 : ℕ) = 559 ↔ False by decide,
    show (541 : ℕ) = 595 ↔ False by decide, show (542 : ℕ) = 560 ↔ False by decide,
    show (542 : ℕ) = 559 ↔ False by decide, show (542 : ℕ) = 595 ↔ False by decide,
    show (560 : ℕ) = 595 ↔ False by decide, show (559 : ℕ) = 595 ↔ False by decide, if_false,
    show A + 1 = A ↔ False by constructor <;> intro h <;> [omega; exact h.elim]]
  by_cases h1 : a = A + 1
  · subst h1; simp only [if_true, show A + 1 = A ↔ False by constructor <;> intro h <;> [omega; exact h.elim],
      if_false]
  · by_cases h2 : a = A
    · subst h2; simp only [if_true, if_false, h1]
    · simp only [h1, h2, if_false]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
variable {k n : ℕ}
lemma ADDWC_fin (y : MState) :
    let w := ADDWC.fin y
    let A := y.core.ptrs 440 - y.core.ptrs 402 + 4
    w.intMem = y.intMem ∧
    (∀ q, q ≠ 557 → q ≠ 558 → w.core.ptrs q = y.core.ptrs q) ∧
    (∀ q, q ≠ 559 → q ≠ 560 → q ≠ 595 → w.core.regs q = y.core.regs q) ∧
    (∀ a, w.core.mem a = if a = A then y.core.mem A +
        (y.core.regs 593 * y.core.regs 541 - y.core.regs 594 * y.core.regs 542)
      else if a = A + 1 then y.core.mem (A + 1) +
        (y.core.regs 593 * y.core.regs 542 + y.core.regs 594 * y.core.regs 541) else y.core.mem a) := by
  intro w A
  have hz : ((pad 557 557 558).fin ((ps 558 4).fin ((psb 557 440 402).fin y))).core.ptrs 557 = A := by
    simp [Stmt2.fin, Function.update_apply, A]
  obtain ⟨c1, c2, c3, c4⟩ := addwcRest_fin _ A hz
  simp only [w, ADDWC_fin_eq]
  have e1 : ((pad 557 557 558).fin ((ps 558 4).fin ((psb 557 440 402).fin y))).intMem = y.intMem := by
    simp [Stmt2.fin]
  have e2 : ((pad 557 557 558).fin ((ps 558 4).fin ((psb 557 440 402).fin y))).core.regs = y.core.regs := by
    simp [Stmt2.fin]
  have e3 : ((pad 557 557 558).fin ((ps 558 4).fin ((psb 557 440 402).fin y))).core.mem = y.core.mem := by
    simp [Stmt2.fin]
  refine ⟨by rw [c1, e1], fun q h1 h2 => ?_, fun q h1 h2 h3 => by rw [c3 q h1 h2 h3, e2], fun a => ?_⟩
  · rw [c2 q h1]; simp [Stmt2.fin, Function.update_apply, h1, h2]
  · rw [c4 a, e2, e3]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma zone0_inZones (i : ℕ) (hi : i ≤ 3 * k) : InZones k (zb k 0 - i) := by
  unfold InZones zb; push_cast; constructor <;> omega
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma UCtx.of_fr {p : ℤ} {t : ℝ} {s0 s : MState} (hU : UCtx k n p t s0)
    (hp : ∀ q, (q < 410 ∨ q = 447) → s.core.ptrs q = s0.core.ptrs q)
    (hr : ∀ q, (q < 541 ∨ q = 550) → s.core.regs q = s0.core.regs q)
    (hi : ∀ w, ¬ InZones k w → s.intMem w = s0.intMem w) : UCtx k n p t s :=
  UCtx.of_Bs hU (s := ⟨⟨s.core.pc, s.core.regs, s.core.ptrs, s0.core.mem⟩, s.intMem, s.output, s.durations,
    s.work⟩) ⟨hp, hr, hi, fun _ _ => rfl⟩ |> fun h => ⟨h.p0, h.p10, h.p11, h.p12, h.p14, h.p18, h.p43, h.p45,
      h.p46, h.p47, h.p401, h.p402, h.p404, h.p405, h.p447, h.r532, h.r550, h.tab, h.recs, h.tabs, h.hp⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma FrM.trans {y1 y2 y3 : MState} (h1 : FrM k y1 y2) (h2 : FrM k y2 y3) : FrM k y1 y3 :=
  ⟨fun q hq => (h2.1 q hq).trans (h1.1 q hq), fun q hq => (h2.2.1 q hq).trans (h1.2.1 q hq),
    fun a ha => (h2.2.2 a ha).trans (h1.2.2 a ha)⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma FrM.uctx {p : ℤ} {t : ℝ} {y1 y2 : MState} (hU : UCtx k n p t y1) (h : FrM k y1 y2) :
    UCtx k n p t y2 :=
  UCtx.of_fr hU (fun q hq => h.1 q (by omega)) (fun q hq => h.2.1 q (by omega))
    (fun a ha => h.2.2 a (fun i hi e => ha (e ▸ zone0_inZones i hi)))
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma WAcc.trans {p : ℤ} {Z : ℂ} {y1 y2 y3 : MState} {L1 L2 : List (ℕ × ℂ)} (h1 : WAcc k n p Z y1 y2 L1)
    (h2 : WAcc k n p Z y2 y3 L2) : WAcc k n p Z y1 y3 (L1 ++ L2) :=
  ⟨fun j hj => by rw [h2.1 j hj, h1.1 j hj, List.map_append, List.sum_append, add_assoc],
    fun a ha => (h2.2 a ha).trans (h1.2 a ha)⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma WAcc.congr {p : ℤ} {Z : ℂ} {y1 y2 y1' y2' : MState} {L : List (ℕ × ℂ)} (h : WAcc k n p Z y1 y2 L)
    (e1 : y1'.core.mem = y1.core.mem) (e2 : y2'.core.mem = y2.core.mem) : WAcc k n p Z y1' y2' L :=
  ⟨fun j hj => by have := h.1 j hj; simp only [rdC, e1, e2] at this ⊢; exact this,
    fun a ha => by rw [e1, e2]; exact h.2 a ha⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma isW_of {p : ℤ} {a : ℤ} (ha : ¬ IsW k n p a) (j : ℕ) (hj : j < Rec.Kc k n) :
    a ≠ scC k n p j + 4 ∧ a ≠ scC k n p j + 4 + 1 :=
  ⟨fun e => ha ⟨j, hj, Or.inl e⟩, fun e => ha ⟨j, hj, Or.inr (by rw [e]; ring)⟩⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
theorem ADDWC_W (hk : 1 ≤ k) (p : ℤ) (y : MState) (j' : ℕ) (hj' : j' < Rec.Kc k n)
    (h440 : y.core.ptrs 440 = recA k p j') (h402 : y.core.ptrs 402 = 2 * Dn k n p) :
    WAcc k n p ⟨y.core.regs 541, y.core.regs 542⟩ y (ADDWC.fin y)
      [(j', (⟨y.core.regs 593, y.core.regs 594⟩ : ℂ))] := by
  obtain ⟨-, -, -, c4⟩ := ADDWC_fin y
  have hA : y.core.ptrs 440 - y.core.ptrs 402 + 4 = scC k n p j' + 4 := by rw [h440, h402]; rfl
  simp only [hA] at c4
  refine ⟨fun j hj => ?_, fun a ha => ?_⟩
  · by_cases hjj : j' = j
    · subst hjj
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, if_true, add_zero]
      apply Complex.ext <;> simp [rdC, c4]
    · have n1 : scC k n p j + 4 ≠ scC k n p j' + 4 := scC_ne hk p (Ne.symm hjj) 4 4 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have n2 : scC k n p j + 4 ≠ scC k n p j' + 4 + 1 := by
        have := scC_ne (n := n) hk p (Ne.symm hjj) 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        intro e; apply this; linarith
      have n3 : scC k n p j + 4 + 1 ≠ scC k n p j' + 4 := by
        have := scC_ne (n := n) hk p (Ne.symm hjj) 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        intro e; apply this; linarith
      have n4 : scC k n p j + 4 + 1 ≠ scC k n p j' + 4 + 1 := by
        have := scC_ne (n := n) hk p (Ne.symm hjj) 5 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        intro e; apply this; linarith
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, if_neg hjj, add_zero]
      simp only [rdC, c4, if_neg n1, if_neg n2, if_neg n3, if_neg n4]
  · obtain ⟨n1, n2⟩ := isW_of ha j' hj'
    rw [c4, if_neg n1, if_neg n2]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma Runs.pt {st : Stmt2} {s s' : MState} {m c : ℕ} (he : Exec2 st s s' m) (hm : m ≤ c) :
    Runs st s (fun x => x = s') c := ⟨s', m, he, hm, rfl⟩
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma xStep_fin_eq (y : MState) : xStep.fin y = xSD.fin (xX2.fin (xX1.fin (xSA.fin y))) := rfl
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma xStep_noloop : xStep.NoLoop := by
  simp only [xStep, B.sq, ps, pcp, pin, pde, pad, psb, ild, ist, skp, Stmt2.NoLoop]
  repeat' constructor
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma xStep_steps (y : MState) : xStep.steps y ≤ 31 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [xStep, B.sq, ps, pcp, pin, pde, pad, psb, ild, ist, skp,
    Stmt2.msteps])
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma xSA_fin (y : MState) :
    let w := xSA.fin y
    let a := y.intMem (y.core.ptrs 576)
    let b := y.intMem (y.core.ptrs 577)
    let m := y.intMem (4 * a + b + y.core.ptrs 47)
    w.intMem = y.intMem ∧ w.core.mem = y.core.mem ∧ w.core.regs = y.core.regs ∧
    (∀ q, (q < 574 ∨ (574 < q ∧ q < 582) ∨ 590 < q) → w.core.ptrs q = y.core.ptrs q) ∧
    w.core.ptrs 582 = y.intMem (y.core.ptrs 575) ∧ w.core.ptrs 587 = m ∧
    w.core.ptrs 574 = y.core.ptrs 574 + y.intMem (4 * m + a + 20) := by
  intro w a b m
  simp only [w, xSA, B.sq, ps, pad, ild, Stmt2.fin]
  refine ⟨by simp, by simp, by simp, fun q hq => ?_, ?_, ?_, ?_⟩
  · rcases hq with hq | hq | hq <;> simp [Function.update_apply, show q ≠ 574 by omega,
      show q ≠ 582 by omega, show q ≠ 583 by omega, show q ≠ 584 by omega, show q ≠ 585 by omega,
      show q ≠ 586 by omega, show q ≠ 587 by omega, show q ≠ 588 by omega, show q ≠ 589 by omega,
      show q ≠ 590 by omega]
  · simp [Function.update_apply]
  · simp [Function.update_apply, m, a, b]; congr 1; ring
  · simp [Function.update_apply, m, a, b]
    congr 2 <;> ring_nf
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma xX1_fin (y : MState) :
    let w := xX1.fin y
    w.intMem = y.intMem ∧ w.core.mem = y.core.mem ∧ w.core.regs = y.core.regs ∧
    (∀ q, q ≠ 574 → w.core.ptrs q = y.core.ptrs q) ∧
    w.core.ptrs 574 = if y.core.ptrs 574 ≤ y.core.ptrs 43 then y.core.ptrs 574
      else y.core.ptrs 574 - y.core.ptrs 47 := by
  intro w
  simp only [w, xX1, skp, pcp, psb, Stmt2.fin]
  by_cases h : y.core.ptrs 574 ≤ y.core.ptrs 43 <;>
  refine ⟨?_, ?_, ?_, fun q hq => ?_, ?_⟩ <;> simp [h, Function.update_apply] <;>
  (try split_ifs) <;> first | rfl | (subst_vars; rfl) | simp_all
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma xX2_fin (y : MState) :
    let w := xX2.fin y
    let c := y.core.ptrs 587 ≤ y.core.ptrs 10
    (∀ a, w.intMem a = if c then y.intMem a else
      if a = y.core.ptrs 580 then y.core.ptrs 10 else if a = y.core.ptrs 579 then y.core.ptrs 587 else
      if a = y.core.ptrs 578 then y.core.ptrs 582 else y.intMem a) ∧
    w.core.mem = y.core.mem ∧ w.core.regs = y.core.regs ∧
    (∀ q, q ≠ 573 → q ≠ 578 → q ≠ 579 → q ≠ 580 → w.core.ptrs q = y.core.ptrs q) ∧
    w.core.ptrs 573 = (if c then y.core.ptrs 573 else y.core.ptrs 573 + 1) ∧
    w.core.ptrs 578 = (if c then y.core.ptrs 578 else y.core.ptrs 578 - 1) ∧
    w.core.ptrs 579 = (if c then y.core.ptrs 579 else y.core.ptrs 579 - 1) ∧
    w.core.ptrs 580 = (if c then y.core.ptrs 580 else y.core.ptrs 580 - 1) := by
  intro w c
  simp only [w, xX2, B.sq, skp, pcp, ist, pde, pin, Stmt2.fin]
  by_cases h : y.core.ptrs 587 ≤ y.core.ptrs 10
  · simp only [c, h, if_true]
    refine ⟨fun a => by simp, by simp, by simp, fun q _ _ _ _ => ?_, by simp [Function.update_apply],
      by simp [Function.update_apply], by simp [Function.update_apply], by simp [Function.update_apply]⟩
    simp [Function.update_apply]; try (intro e; subst e; rfl)
  · simp only [c, h, if_false]
    refine ⟨fun a => by simp [Function.update_apply], by simp, by simp, fun q h1 h2 h3 h4 => ?_,
      by simp [Function.update_apply], by simp [Function.update_apply], by simp [Function.update_apply],
      by simp [Function.update_apply]⟩
    simp [Function.update_apply, h1, h2, h3, h4]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma xSD_fin (y : MState) :
    let w := xSD.fin y
    w.intMem = y.intMem ∧ w.core.mem = y.core.mem ∧ w.core.regs = y.core.regs ∧
    (∀ q, q ≠ 575 → q ≠ 576 → q ≠ 577 → q ≠ 581 → w.core.ptrs q = y.core.ptrs q) ∧
    w.core.ptrs 575 = y.core.ptrs 575 + 1 ∧ w.core.ptrs 576 = y.core.ptrs 576 + 1 ∧
    w.core.ptrs 577 = y.core.ptrs 577 + 1 ∧ w.core.ptrs 581 = y.core.ptrs 581 + 1 := by
  intro w
  simp only [w, xSD, B.sq, pin, Stmt2.fin]
  refine ⟨by simp, by simp, by simp, fun q h1 h2 h3 h4 => ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Function.update_apply, *]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma LX_succ (D : ℕ → ℕ) (r : ℕ) :
    LX k D (r + 1) = LX k D r ++ (if mX k D r = 0 then [] else [r]) := by
  unfold LX; rw [List.range_succ, List.filter_append]
  by_cases h : mX k D r = 0 <;> simp [h]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma LX_len_le (D : ℕ → ℕ) (r : ℕ) : (LX k D r).length ≤ r := by
  unfold LX; exact (List.length_filter_le _ _).trans (by simp)
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma phN_lt (a b : ℕ) : phN a b < 4 := by
  unfold phN A1.phexp; split_ifs <;> norm_num
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma tab_lm (im : ℤ → ℤ) (hT : A1.Tab im) (a b : ℕ) (ha : a < 4) (hb : b < 4) :
    im (4 * (a : ℤ) + b + 4) = lmN a b := by
  have := (hT (f4 a) (f4 b)).1
  have e1 : ((f4 a : Fin 4) : ℕ) = a := Nat.mod_eq_of_lt ha
  have e2 : ((f4 b : Fin 4) : ℕ) = b := Nat.mod_eq_of_lt hb
  rw [e1, e2] at this
  rw [show 4 * (a : ℤ) + b + 4 = 4 + 4 * a + b by ring, this]; rfl
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma tab_ph (im : ℤ → ℤ) (hT : A1.Tab im) (m a : ℕ) (hm : m < 4) (ha : a < 4) :
    im (4 * (m : ℤ) + a + 20) = phN m a := by
  have := (hT (f4 m) (f4 a)).2
  have e1 : ((f4 m : Fin 4) : ℕ) = m := Nat.mod_eq_of_lt hm
  have e2 : ((f4 a : Fin 4) : ℕ) = a := Nat.mod_eq_of_lt ha
  rw [e1, e2] at this
  rw [show 4 * (m : ℤ) + a + 20 = 20 + 4 * m + a by ring, this]; rfl
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma pos_off (a : ℤ) (ha : 0 ≤ a) : ∀ i ≤ 3 * k, a ≠ zb k 0 - i := by
  intro i _ e; unfold zb at e; push_cast at e; omega
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
theorem xStep_inv (y0 : MState) (D : ℕ → ℕ) (a0 : ℤ) (ha0 : 0 ≤ a0) (h47 : y0.core.ptrs 47 = 4)
    (h43 : y0.core.ptrs 43 = 3) (h10 : y0.core.ptrs 10 = 0) (hD : Rec.InRange k n D)
    (hrec : ∀ i ≤ 3 * k, y0.intMem (a0 + (i : ℤ)) = D i) (hT : A1.Tab y0.intMem)
    (j : ℕ) (hj : j < D 0) (y : MState) (hy : XInv k D a0 y0 j y) :
    Runs xStep (tick y) (fun y1 => XInv k D a0 y0 (j + 1) (tick y1)) 31 := by
  have hs : D 0 ≤ k := Rec.s_le hD
  obtain ⟨la, lb⟩ := letter_lt hD j hj
  obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14⟩ := hy
  have hc := LX_len_le (k := k) D j
  set c := (LX k D j).length with hcdef
  clear_value c
  refine Runs.of_fin xStep_noloop ?_ (xStep_steps _)
  rw [xStep_fin_eq]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := xSA_fin (tick y)
  set z1 := xSA.fin (tick y)
  simp only [tick_eq] at a1 a2 a3 a4 a5 a6 a7
  
  have offrec : ∀ i ≤ 3 * k, y.intMem (a0 + (i : ℤ)) = D i := fun i hi => by
    rw [y1 _ (pos_off _ (by omega)), hrec i hi]
  have vs : y.intMem (y.core.ptrs 575) = D (1 + j) := by
    rw [y7, show a0 + 1 + (j : ℤ) = a0 + ((1 + j : ℕ) : ℤ) by push_cast; ring, offrec _ (by omega)]
  have va : y.intMem (y.core.ptrs 576) = D (1 + k + j) := by
    rw [y8, show a0 + 1 + (k : ℤ) + j = a0 + ((1 + k + j : ℕ) : ℤ) by push_cast; ring, offrec _ (by omega)]
  have vb : y.intMem (y.core.ptrs 577) = D (1 + 2 * k + j) := by
    rw [y9, show a0 + 1 + 2 * (k : ℤ) + j = a0 + ((1 + 2 * k + j : ℕ) : ℤ) by push_cast; ring,
      offrec _ (by omega)]
  have p47 : y.core.ptrs 47 = 4 := by rw [y4 47 (by norm_num), h47]
  have vm : y.intMem (4 * y.intMem (y.core.ptrs 576) + y.intMem (y.core.ptrs 577) + y.core.ptrs 47) =
      mX k D j := by
    rw [va, vb, p47, y1 _ (pos_off _ (by positivity)), tab_lm _ hT _ _ la lb]; rfl
  have hm4 : mX k D j < 4 := lmN_lt _ _
  have vph : y.intMem (4 * (mX k D j : ℤ) + y.intMem (y.core.ptrs 576) + 20) =
      phN (mX k D j) (D (1 + k + j)) := by
    rw [va, y1 _ (pos_off _ (by positivity)), tab_ph _ hT _ _ hm4 la]
  rw [vm] at a6
  rw [vm, vph] at a7
  obtain ⟨b1, b2, b3, b4, b5⟩ := xX1_fin z1
  set z2 := xX1.fin z1
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := xX2_fin z2
  set z3 := xX2.fin z2
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := xSD_fin z3
  set z4 := xSD.fin z3
  
  have pz2 : ∀ q, (q < 574 ∨ (574 < q ∧ q < 582) ∨ 590 < q) → z2.core.ptrs q = y.core.ptrs q := fun q hq => by
    rw [b4 q (by omega), a4 q hq]
  have q587 : z2.core.ptrs 587 = mX k D j := by rw [b4 587 (by norm_num), a6]
  have q582 : z2.core.ptrs 582 = D (1 + j) := by rw [b4 582 (by norm_num), a5, vs]
  have q10 : z2.core.ptrs 10 = 0 := by rw [pz2 10 (by omega), y4 10 (by norm_num), h10]
  have q574 : z2.core.ptrs 574 = ((EX k D (j + 1) % 4 : ℕ) : ℤ) := by
    have e43 : z1.core.ptrs 43 = 3 := by rw [a4 43 (by omega), y4 43 (by norm_num), h43]
    have e47 : z1.core.ptrs 47 = 4 := by rw [a4 47 (by omega), p47]
    have hph := phN_lt (mX k D j) (D (1 + k + j))
    have hE : EX k D (j + 1) = EX k D j + phN (mX k D j) (D (1 + k + j)) := by
      unfold EX; rw [Finset.sum_range_succ]
    rw [b5, e43, e47, a7, y6, hE]
    split_ifs <;> omega
  have e578 : z2.core.ptrs 578 = zb k 0 - 1 - c := by rw [pz2 578 (by omega), y10]
  have e579 : z2.core.ptrs 579 = zb k 0 - 1 - k - c := by rw [pz2 579 (by omega), y11]
  have e580 : z2.core.ptrs 580 = zb k 0 - 1 - 2 * k - c := by rw [pz2 580 (by omega), y12]
  have e573 : z2.core.ptrs 573 = c := by rw [pz2 573 (by omega), y5]
  have i2 : z2.intMem = y.intMem := by rw [b1, a1]
  have hk1 : 1 ≤ k := by omega
  have P : ∀ q, q < 573 → z4.core.ptrs q = y.core.ptrs q := fun q hq => by
    rw [d4 q (by omega) (by omega) (by omega) (by omega), c4 q (by omega) (by omega) (by omega) (by omega),
      pz2 q (by omega)]
  have p574 : z4.core.ptrs 574 = ((EX k D (j + 1) % 4 : ℕ) : ℤ) := by
    rw [d4 574 (by omega) (by omega) (by omega) (by omega), c4 574 (by omega) (by omega) (by omega)
      (by omega), q574]
  have p575 : z4.core.ptrs 575 = a0 + 1 + (j + 1 : ℕ) := by
    rw [d5, c4 575 (by omega) (by omega) (by omega) (by omega), pz2 575 (by omega), y7]; push_cast; ring
  have p576 : z4.core.ptrs 576 = a0 + 1 + k + (j + 1 : ℕ) := by
    rw [d6, c4 576 (by omega) (by omega) (by omega) (by omega), pz2 576 (by omega), y8]; push_cast; ring
  have p577 : z4.core.ptrs 577 = a0 + 1 + 2 * k + (j + 1 : ℕ) := by
    rw [d7, c4 577 (by omega) (by omega) (by omega) (by omega), pz2 577 (by omega), y9]; push_cast; ring
  have p581 : z4.core.ptrs 581 = (j + 1 : ℕ) := by
    rw [d8, c4 581 (by omega) (by omega) (by omega) (by omega), pz2 581 (by omega), y13]; push_cast; ring
  have m4 : z4.core.mem = y0.core.mem := by rw [d2, c2, b2, a2, y2]
  have r4 : z4.core.regs = y0.core.regs := by rw [d3, c3, b3, a3, y3]
  by_cases hm : mX k D j = 0
  · have hL : LX k D (j + 1) = LX k D j := by rw [LX_succ, if_pos hm, List.append_nil]
    have hcond : z2.core.ptrs 587 ≤ z2.core.ptrs 10 := by rw [q587, q10, hm]; simp
    simp only [hcond, if_true] at c1 c5 c6 c7 c8
    have I4 : z4.intMem = y.intMem := by funext a; rw [d1, c1, i2]
    simp only [XInv, tick_eq, hL]
    rw [← hcdef]
    refine ⟨fun a ha => by rw [I4]; exact y1 a ha, m4, r4, fun q hq => by rw [P q hq, y4 q hq], ?_, p574,
      p575, p576, p577, ?_, ?_, ?_, p581, fun i hi => by rw [I4]; exact y14 i hi⟩
    · rw [d4 573 (by omega) (by omega) (by omega) (by omega), c5, e573]
    · rw [d4 578 (by omega) (by omega) (by omega) (by omega), c6, e578]
    · rw [d4 579 (by omega) (by omega) (by omega) (by omega), c7, e579]
    · rw [d4 580 (by omega) (by omega) (by omega) (by omega), c8, e580]
  · have hL : LX k D (j + 1) = LX k D j ++ [j] := by rw [LX_succ, if_neg hm]
    have hcond : ¬ z2.core.ptrs 587 ≤ z2.core.ptrs 10 := by rw [q587, q10]; omega
    simp only [hcond, if_false] at c1 c5 c6 c7 c8
    have hlen : (LX k D (j + 1)).length = c + 1 := by rw [hL, List.length_append]; simp [hcdef]
    have I4 : ∀ a, z4.intMem a = if a = zb k 0 - 1 - 2 * k - c then 0 else
        if a = zb k 0 - 1 - k - c then (mX k D j : ℤ) else
        if a = zb k 0 - 1 - c then (D (1 + j) : ℤ) else y.intMem a := fun a => by
      rw [d1, c1, e578, e579, e580, q10, q587, q582, i2]
    have hcj : c ≤ j := hc
    simp only [XInv, tick_eq, hlen]
    refine ⟨fun a ha => ?_, m4, r4, fun q hq => by rw [P q hq, y4 q hq], ?_, p574,
      p575, p576, p577, ?_, ?_, ?_, p581, fun i hi => ?_⟩
    · have n1 := ha (1 + 2 * k + c) (by omega)
      have n2 := ha (1 + k + c) (by omega)
      have n3 := ha (1 + c) (by omega)
      push_cast at n1 n2 n3
      rw [I4, if_neg (by intro e; apply n1; rw [e]; ring), if_neg (by intro e; apply n2; rw [e]; ring),
        if_neg (by intro e; apply n3; rw [e]; ring)]
      exact y1 a ha
    · rw [d4 573 (by omega) (by omega) (by omega) (by omega), c5, e573]; push_cast; ring
    · rw [d4 578 (by omega) (by omega) (by omega) (by omega), c6, e578]; push_cast; ring
    · rw [d4 579 (by omega) (by omega) (by omega) (by omega), c7, e579]; push_cast; ring
    · rw [d4 580 (by omega) (by omega) (by omega) (by omega), c8, e580]; push_cast; ring
    · rw [hL]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | hic
      · rw [List.getD_append (LX k D j) [j] 0 i (by omega)]
        obtain ⟨v1, v2, v3⟩ := y14 i hi'
        have n1 : zb k 0 - 1 - (i : ℤ) ≠ zb k 0 - 1 - 2 * k - c := by clear * - hi' hcj hj hs; omega
        have n2 : zb k 0 - 1 - (i : ℤ) ≠ zb k 0 - 1 - k - c := by clear * - hi' hcj hj hs; omega
        have n3 : zb k 0 - 1 - (i : ℤ) ≠ zb k 0 - 1 - c := by clear * - hi' hcj hj hs; omega
        have n4 : zb k 0 - 1 - k - (i : ℤ) ≠ zb k 0 - 1 - 2 * k - c := by clear * - hi' hcj hj hs; omega
        have n5 : zb k 0 - 1 - k - (i : ℤ) ≠ zb k 0 - 1 - k - c := by clear * - hi' hcj hj hs; omega
        have n6 : zb k 0 - 1 - k - (i : ℤ) ≠ zb k 0 - 1 - c := by clear * - hi' hcj hj hs; omega
        have n7 : zb k 0 - 1 - 2 * k - (i : ℤ) ≠ zb k 0 - 1 - 2 * k - c := by clear * - hi' hcj hj hs; omega
        have n8 : zb k 0 - 1 - 2 * k - (i : ℤ) ≠ zb k 0 - 1 - k - c := by clear * - hi' hcj hj hs; omega
        have n9 : zb k 0 - 1 - 2 * k - (i : ℤ) ≠ zb k 0 - 1 - c := by clear * - hi' hcj hj hs; omega
        refine ⟨?_, ?_, ?_⟩
        · rw [I4, if_neg n1, if_neg n2, if_neg n3, v1]
        · rw [I4, if_neg n4, if_neg n5, if_neg n6, v2]
        · rw [I4, if_neg n7, if_neg n8, if_neg n9, v3]
      · have hi2 : i = (LX k D j).length := by rw [← hcdef]; exact hic
        rw [List.getD_append_right (LX k D j) [j] 0 i (by omega), hi2, Nat.sub_self]
        simp only [List.getD_cons_zero]
        have n1 : zb k 0 - 1 - (i : ℤ) ≠ zb k 0 - 1 - 2 * k - c := by clear * - hic hcj hj hs; omega
        have n2 : zb k 0 - 1 - (i : ℤ) ≠ zb k 0 - 1 - k - c := by clear * - hic hcj hj hs; omega
        have n3 : zb k 0 - 1 - (i : ℤ) = zb k 0 - 1 - c := by clear * - hic hcj hj hs; omega
        have n4 : zb k 0 - 1 - k - (i : ℤ) ≠ zb k 0 - 1 - 2 * k - c := by clear * - hic hcj hj hs; omega
        have n5 : zb k 0 - 1 - k - (i : ℤ) = zb k 0 - 1 - k - c := by clear * - hic hcj hj hs; omega
        have n7 : zb k 0 - 1 - 2 * k - (i : ℤ) = zb k 0 - 1 - 2 * k - c := by clear * - hic hcj hj hs; omega
        rw [← hi2]
        refine ⟨?_, ?_, ?_⟩
        · rw [I4, if_neg n1, if_neg n2, if_pos n3]
        · rw [I4, if_neg n4, if_pos n5]
        · rw [I4, if_pos n7]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma zFill_eq : zFill 578 579 580 591 = .loop 46 591 zBody := rfl
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma zBody_noloop : zBody.NoLoop := by
  simp only [zBody, B.sq, ist, pde, pin, Stmt2.NoLoop]; repeat' constructor
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma zBody_steps (y : MState) : zBody.steps y ≤ 7 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [zBody, B.sq, ist, pde, pin, Stmt2.msteps])
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma zBody_fin (y : MState) :
    let w := zBody.fin y
    (∀ a, w.intMem a = if a = y.core.ptrs 580 then y.core.ptrs 10 else if a = y.core.ptrs 579 then
      y.core.ptrs 10 else if a = y.core.ptrs 578 then y.core.ptrs 10 else y.intMem a) ∧
    w.core.mem = y.core.mem ∧ w.core.regs = y.core.regs ∧
    (∀ q, q ≠ 578 → q ≠ 579 → q ≠ 580 → q ≠ 591 → w.core.ptrs q = y.core.ptrs q) ∧
    w.core.ptrs 578 = y.core.ptrs 578 - 1 ∧ w.core.ptrs 579 = y.core.ptrs 579 - 1 ∧
    w.core.ptrs 580 = y.core.ptrs 580 - 1 ∧ w.core.ptrs 591 = y.core.ptrs 591 + 1 := by
  intro w
  simp only [w, zBody, B.sq, ist, pde, pin, Stmt2.fin]
  refine ⟨fun a => by simp [Function.update_apply], by simp, by simp, fun q h1 h2 h3 h4 => ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Function.update_apply, *]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
theorem ZFILL_run (y0 : MState) (c : ℕ) (hc : c ≤ k) (h46 : y0.core.ptrs 46 = k) (h10 : y0.core.ptrs 10 = 0)
    (h591 : y0.core.ptrs 591 = c) (h578 : y0.core.ptrs 578 = zb k 0 - 1 - c)
    (h579 : y0.core.ptrs 579 = zb k 0 - 1 - k - c) (h580 : y0.core.ptrs 580 = zb k 0 - 1 - 2 * k - c) :
    Runs (zFill 578 579 580 591) y0 (fun y =>
      (∀ i, c ≤ i → i < k → y.intMem (zb k 0 - 1 - i) = 0 ∧ y.intMem (zb k 0 - 1 - k - i) = 0 ∧
        y.intMem (zb k 0 - 1 - 2 * k - i) = 0) ∧
      (∀ a, (∀ i, c ≤ i → i < k → a ≠ zb k 0 - 1 - i ∧ a ≠ zb k 0 - 1 - k - i ∧ a ≠ zb k 0 - 1 - 2 * k - i) →
        y.intMem a = y0.intMem a) ∧
      y.core.mem = y0.core.mem ∧ y.core.regs = y0.core.regs ∧
      (∀ q, q ≠ 578 → q ≠ 579 → q ≠ 580 → q ≠ 591 → y.core.ptrs q = y0.core.ptrs q)) (9 * k + 1) := by
  let Inv : ℕ → MState → Prop := fun j y =>
    (∀ i, c ≤ i → i < c + j → y.intMem (zb k 0 - 1 - i) = 0 ∧ y.intMem (zb k 0 - 1 - k - i) = 0 ∧
        y.intMem (zb k 0 - 1 - 2 * k - i) = 0) ∧
    (∀ a, (∀ i, c ≤ i → i < c + j → a ≠ zb k 0 - 1 - i ∧ a ≠ zb k 0 - 1 - k - i ∧
        a ≠ zb k 0 - 1 - 2 * k - i) → y.intMem a = y0.intMem a) ∧
    y.core.mem = y0.core.mem ∧ y.core.regs = y0.core.regs ∧
    (∀ q, q ≠ 578 → q ≠ 579 → q ≠ 580 → q ≠ 591 → y.core.ptrs q = y0.core.ptrs q) ∧
    y.core.ptrs 591 = c + j ∧ y.core.ptrs 578 = zb k 0 - 1 - (c + j) ∧
    y.core.ptrs 579 = zb k 0 - 1 - k - (c + j) ∧ y.core.ptrs 580 = zb k 0 - 1 - 2 * k - (c + j)
  rw [zFill_eq]
  refine (Runs.loop Inv (k - c) 7 (fun j hj y hy => ⟨?_, ?_⟩) (fun y hy => ?_) y0 ?_).mono
    (fun y hy => ?_) ?_
  · rw [hy.2.2.2.2.1 46 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h46, hy.2.2.2.2.2.1]
    push_cast; omega
  · obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9⟩ := hy
    refine Runs.of_fin zBody_noloop ?_ (zBody_steps _)
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := zBody_fin (tick y)
    simp only [tick_ptrs, tick_intMem, tick_mem, tick_regs] at c1 c2 c3 c4 c5 c6 c7 c8
    have e10 : y.core.ptrs 10 = 0 := by
      rw [y5 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h10]
    simp only [Inv, tick_ptrs, tick_intMem, tick_mem, tick_regs]
    simp only [y7, y8, y9, e10] at c1
    refine ⟨fun i hi1 hi2 => ?_, fun a ha => ?_, by rw [c2, y3], by rw [c3, y4],
      fun q h1 h2 h3 h4 => by rw [c4 q h1 h2 h3 h4, y5 q h1 h2 h3 h4], by rw [c8, y6]; push_cast; ring,
      by rw [c5, y7]; push_cast; ring, by rw [c6, y8]; push_cast; ring, by rw [c7, y9]; push_cast; ring⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 (show i < c + j + 1 by omega) with h | h
      · obtain ⟨v1, v2, v3⟩ := y1 i hi1 h
        refine ⟨?_, ?_, ?_⟩
        · rw [c1, if_neg (by omega), if_neg (by omega), if_neg (by omega), v1]
        · rw [c1, if_neg (by omega), if_neg (by omega), if_neg (by omega), v2]
        · rw [c1, if_neg (by omega), if_neg (by omega), if_neg (by omega), v3]
      · subst h
        refine ⟨?_, ?_, ?_⟩
        · rw [c1, if_neg (by omega), if_neg (by omega), if_pos (by push_cast; ring)]
        · rw [c1, if_neg (by omega), if_pos (by push_cast; ring)]
        · rw [c1, if_pos (by push_cast; ring)]
    · obtain ⟨n1, n2, n3⟩ := ha (c + j) (by omega) (by omega)
      rw [c1, if_neg (by push_cast at n3 ⊢; intro e; apply n3; rw [e]; try ring),
        if_neg (by push_cast at n2 ⊢; intro e; apply n2; rw [e]; try ring),
        if_neg (by push_cast at n1 ⊢; intro e; apply n1; rw [e]; try ring)]
      exact y2 a (fun i hi1 hi2 => ha i hi1 (by omega))
  · rw [hy.2.2.2.2.1 46 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h46, hy.2.2.2.2.2.1]
    push_cast; omega
  · refine ⟨fun i h1 h2 => by omega, fun a _ => rfl, rfl, rfl, fun q _ _ _ _ => rfl, by rw [h591]; simp,
      by rw [h578]; simp, by rw [h579]; simp, by rw [h580]; simp⟩
  · obtain ⟨sT, ⟨y1, y2, y3, y4, y5, -⟩, rfl⟩ := hy
    exact ⟨fun i h1 h2 => y1 i h1 (by omega), fun a ha => y2 a (fun i h1 h2 => ha i h1 (by omega)), y3, y4, y5⟩
  · have : (k - c) * (7 + 2) ≤ 9 * k := by
      have := Nat.sub_le k c
      nlinarith
    omega
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma XCOMP_eq (k : ℕ) : XCOMP k = sq [ps 573 0, ps 574 0, pcp 575 410, pin 575, pad 576 575 46,
    pad 577 576 46, ps 578 (zb k 0 - 1), ps 579 (zb k 0 - 1 - k), ps 580 (zb k 0 - 1 - 2 * k), ps 581 0,
    .loop 431 581 xStep, pcp 591 573, zFill 578 579 580 591, ps 592 (zb k 0), ist 592 573, LOOK k 0, WSEL,
    ADDWC] := rfl
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma WSEL_noloop : WSEL.NoLoop := by
  simp only [WSEL, B.sq, rcn, Stmt2.NoLoop]; repeat' constructor
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma WSEL_steps (y : MState) : WSEL.steps y ≤ 8 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [WSEL, B.sq, rcn, Stmt2.msteps])
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma WSEL_fin (y : MState) (e : ℕ) (he : e < 4) (h574 : y.core.ptrs 574 = e) (h10 : y.core.ptrs 10 = 0)
    (h11 : y.core.ptrs 11 = 1) (h45 : y.core.ptrs 45 = 2) :
    let w := WSEL.fin y
    (⟨w.core.regs 593, w.core.regs 594⟩ : ℂ) = star (Complex.I ^ e) ∧ w.intMem = y.intMem ∧
    w.core.mem = y.core.mem ∧ w.core.ptrs = y.core.ptrs ∧
    (∀ q, q ≠ 593 → q ≠ 594 → w.core.regs q = y.core.regs q) := by
  intro w
  interval_cases e <;>
  · refine ⟨?_, ?_, ?_, ?_, fun q h1 h2 => ?_⟩ <;>
      simp [w, WSEL, B.sq, rcn, Stmt2.fin, h574, h10, h11, h45, Function.update_apply, *]
    all_goals (try (apply Complex.ext <;> simp [pow_succ]))
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma I_pow_mod4 (E : ℕ) : Complex.I ^ E = Complex.I ^ (E % 4) := by
  conv_lhs => rw [← Nat.mod_add_div E 4]
  rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma xDv_inRange (hn : 1 ≤ n) {D : ℕ → ℕ} (hD : Rec.InRange k n D) : Rec.InRange k n (xDv k D) :=
  xD_inRange hn hD
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
lemma xDv_cell (D : ℕ → ℕ) (i : ℕ) (hi : i ≤ 3 * k) (V : ℤ → ℤ) (c : ℕ) (hc : c = (LX k D (D 0)).length)
    (h0 : V (zb k 0) = c)
    (hlt : ∀ r < c, V (zb k 0 - 1 - r) = D (1 + (LX k D (D 0)).getD r 0) ∧
      V (zb k 0 - 1 - k - r) = mX k D ((LX k D (D 0)).getD r 0) ∧ V (zb k 0 - 1 - 2 * k - r) = 0)
    (hge : ∀ r, c ≤ r → r < k → V (zb k 0 - 1 - r) = 0 ∧ V (zb k 0 - 1 - k - r) = 0 ∧
      V (zb k 0 - 1 - 2 * k - r) = 0) :
    V (zb k 0 - i) = xDv k D i := by
  have hk : keepL D (fun r => mX k D r != 0) = LX k D (D 0) := rfl
  rcases Rec.pos_cases i hi with rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · simp only [Nat.cast_zero, sub_zero, h0]; unfold xDv; rw [compD_zero, hk, hc]
  · unfold xDv; rw [compD_site _ _ _ _ _ hr, hk, ← hc]
    rw [show zb k 0 - ((1 + r : ℕ) : ℤ) = zb k 0 - 1 - r by push_cast; ring]
    split_ifs with h
    · rw [(hlt r h).1]
    · rw [(hge r (by omega) hr).1]; rfl
  · unfold xDv; rw [compD_l1 _ _ _ _ _ hr, hk, ← hc]
    rw [show zb k 0 - ((1 + k + r : ℕ) : ℤ) = zb k 0 - 1 - k - r by push_cast; ring]
    split_ifs with h
    · rw [(hlt r h).2.1]
    · rw [(hge r (by omega) hr).2.1]; rfl
  · unfold xDv; rw [compD_l2 _ _ _ _ _ hr, hk, ← hc]
    rw [show zb k 0 - ((1 + 2 * k + r : ℕ) : ℤ) = zb k 0 - 1 - 2 * k - r by push_cast; ring]
    split_ifs with h
    · rw [(hlt r h).2.2]; rfl
    · rw [(hge r (by omega) hr).2.2]; rfl
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
theorem XCOMP_run (hk : 1 ≤ k) (hn : 1 ≤ n) {p : ℤ} {t : ℝ} (y0 : MState) (hU : UCtx k n p t y0)
    (b : ℕ) (hb : b < Rec.Kc k n) (hidx : isIdxD k (Rec.Dseq k n b))
    (h410 : y0.core.ptrs 410 = recA k p b) (h431 : y0.core.ptrs 431 = Rec.Dseq k n b 0) :
    Runs (XCOMP k) y0 (fun y => WAcc k n p ⟨y0.core.regs 541, y0.core.regs 542⟩ y0 y
      [(oN k n (xDv k (Rec.Dseq k n b)),
        star (Complex.I ^ EX k (Rec.Dseq k n b) (Rec.Dseq k n b 0)))] ∧ FrM k y0 y) (100 * k + 100) := by
  set D := Rec.Dseq k n b with hDdef
  have hD : Rec.InRange k n D := Rec.Dseq_inRange k n hn b
  have hs : D 0 ≤ k := Rec.s_le hD
  have ha0 : 0 ≤ recA k p b := by rw [recA_eq]; have := hU.hp; positivity
  have hrec : ∀ i ≤ 3 * k, y0.intMem (recA k p b + (i : ℤ)) = D i := fun i hi =>
    B.rec_cells y0.intMem p hU.recs b hb hidx.1 i hi
  rw [XCOMP_eq]; simp only [B.sq]
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.ins_pred (by trivial) ?_ (by omega)
  refine Runs.seq_pred (Runs.forLoop (x := 431) (y := 581) (XInv k D (recA k p b) y0) (D 0) 31
    (fun j y hy => ⟨?_, hy.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
    (fun j hj y hy => xStep_inv y0 D (recA k p b) ha0 hU.p47 hU.p43 hU.p10 hD hrec hU.tab j hj y hy) _ ?_)
    (fun s' hs' => ?_) ?_
  · rw [hy.2.2.2.1 431 (by norm_num), h431]
  · refine ⟨fun a _ => by simp, by simp, by simp, fun q hq => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      fun i hi => by simp [LX] at hi⟩
    · simp [Function.update_apply, show q ≠ 581 by omega, show q ≠ 580 by omega, show q ≠ 579 by omega,
        show q ≠ 578 by omega, show q ≠ 577 by omega, show q ≠ 576 by omega, show q ≠ 575 by omega,
        show q ≠ 574 by omega, show q ≠ 573 by omega]
    · simp [Function.update_apply, LX]
    · simp [Function.update_apply, EX]
    · simp [Function.update_apply, h410]
    · simp [Function.update_apply, h410, hU.p46]
    · simp [Function.update_apply, h410, hU.p46]; ring
    · simp [Function.update_apply, LX]
    · simp [Function.update_apply, LX]
    · simp [Function.update_apply, LX]
    · simp [Function.update_apply]
  · obtain ⟨sT, hX, rfl⟩ := hs'
    obtain ⟨x1, x2, x3, x4, x5, x6, -, -, -, x10, x11, x12, -, x14⟩ := hX
    have hcle := LX_len_le (k := k) D (D 0)
    set c := (LX k D (D 0)).length with hcdef
    refine Runs.ins_pred (by trivial) ?_ (by omega)
    set u1 := ains (.core (.pcopy 591 573)) (tick sT) with hu1
    have u1p : ∀ q, q ≠ 591 → u1.core.ptrs q = sT.core.ptrs q := fun q hq => by
      simp [hu1, Function.update_apply, hq]
    have u1i : u1.intMem = sT.intMem := by simp [hu1]
    obtain ⟨u2, m2, he2, hm2, f1, f2, f3, f4, f5⟩ := ZFILL_run (k := k) u1 c (by omega)
      (by rw [u1p 46 (by norm_num), x4 46 (by norm_num), hU.p46])
      (by rw [u1p 10 (by norm_num), x4 10 (by norm_num), hU.p10])
      (by simp [hu1, x5])
      (by rw [u1p 578 (by norm_num), x10]) (by rw [u1p 579 (by norm_num), x11])
      (by rw [u1p 580 (by norm_num), x12])
    refine Runs.seq_pred (Runs.pt he2 hm2) (fun s hs => ?_) (by omega)
    rw [hs]
    refine Runs.ins_pred (by trivial) ?_ (by omega)
    refine Runs.ins_pred (by trivial) ?_ (by omega)
    set u4 := ains (.integerStore 592 573) (ains (.core (.pset 592 (zb k 0))) u2) with hu4
    have u2p : ∀ q, q ≠ 578 → q ≠ 579 → q ≠ 580 → q ≠ 591 → u2.core.ptrs q = sT.core.ptrs q :=
      fun q h1 h2 h3 h4 => by rw [f5 q h1 h2 h3 h4, u1p q h4]
    have u4p : ∀ q, q ≠ 592 → u4.core.ptrs q = u2.core.ptrs q := fun q hq => by
      simp [hu4, Function.update_apply, hq]
    have u4i : ∀ a, u4.intMem a = if a = zb k 0 then (c : ℤ) else u2.intMem a := fun a => by
      simp only [hu4, ains_istore, ains_pset, Function.update_apply, if_true,
        show (573 : ℕ) = 592 ↔ False by decide, if_false]
      rw [u2p 573 (by norm_num) (by norm_num) (by norm_num) (by norm_num), x5]
    have u4m : u4.core.mem = y0.core.mem := by simp [hu4, f3, hu1, x2]
    have u4r : u4.core.regs = y0.core.regs := by simp [hu4, f4, hu1, x3]
    
    have offz : ∀ a, (∀ i ≤ 3 * k, a ≠ zb k 0 - i) → u4.intMem a = y0.intMem a := fun a ha => by
      have hz : a ≠ zb k 0 := by have := ha 0 (by omega); simpa using this
      rw [u4i, if_neg hz, f2 a (fun i h1 h2 => ⟨fun e => ha (1 + i) (by omega) (by rw [e]; push_cast; ring),
        fun e => ha (1 + k + i) (by omega) (by rw [e]; push_cast; ring),
        fun e => ha (1 + 2 * k + i) (by omega) (by rw [e]; push_cast; ring)⟩), u1i, x1 a ha]
    have F4 : FrM k y0 u4 := ⟨fun q hq => by
        rw [u4p q (by omega), u2p q (by omega) (by omega) (by omega) (by omega), x4 q (by omega)],
      fun q _ => by rw [u4r], offz⟩
    have U4 := F4.uctx hU
    have hX := xDv_inRange hn hD
    have hDV : ∀ i ≤ 3 * k, u4.intMem (zb k 0 - i) = xDv k D i := fun i hi => by
      refine xDv_cell D i hi u4.intMem c hcdef (by rw [u4i, if_pos rfl]) (fun r hr => ?_) (fun r h1 h2 => ?_)
      · have hcl : r < (LX k D (D 0)).length := by omega
        obtain ⟨v1, v2, v3⟩ := x14 r hcl
        have nz : ∀ (u : ℤ), u ≤ 0 → zb k 0 - 1 + u - r ≠ zb k 0 := fun u hu => by omega
        have gf : ∀ i, c ≤ i → i < k → zb k 0 - 1 - (r : ℤ) ≠ zb k 0 - 1 - i ∧
            zb k 0 - 1 - (r : ℤ) ≠ zb k 0 - 1 - k - i ∧ zb k 0 - 1 - (r : ℤ) ≠ zb k 0 - 1 - 2 * k - i :=
          fun i h1 h2 => ⟨by omega, by omega, by omega⟩
        have gf2 : ∀ i, c ≤ i → i < k → zb k 0 - 1 - k - (r : ℤ) ≠ zb k 0 - 1 - i ∧
            zb k 0 - 1 - k - (r : ℤ) ≠ zb k 0 - 1 - k - i ∧ zb k 0 - 1 - k - (r : ℤ) ≠ zb k 0 - 1 - 2 * k - i :=
          fun i h1 h2 => ⟨by omega, by omega, by omega⟩
        have gf3 : ∀ i, c ≤ i → i < k → zb k 0 - 1 - 2 * k - (r : ℤ) ≠ zb k 0 - 1 - i ∧
            zb k 0 - 1 - 2 * k - (r : ℤ) ≠ zb k 0 - 1 - k - i ∧
            zb k 0 - 1 - 2 * k - (r : ℤ) ≠ zb k 0 - 1 - 2 * k - i :=
          fun i h1 h2 => ⟨by omega, by omega, by omega⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [u4i, if_neg (by omega), f2 _ gf, u1i, v1]
        · rw [u4i, if_neg (by omega), f2 _ gf2, u1i, v2]
        · rw [u4i, if_neg (by omega), f2 _ gf3, u1i, v3]
      · obtain ⟨v1, v2, v3⟩ := f1 r h1 h2
        exact ⟨by rw [u4i, if_neg (by omega), v1], by rw [u4i, if_neg (by omega), v2],
          by rw [u4i, if_neg (by omega), v3]⟩
    obtain ⟨u5, m5, he5, hm5, l1, l2, l3, l4, l5⟩ :=
      LOOK_run k n 0 hn (by norm_num) u4 p U4.p12 U4.p405 U4.p447 U4.tabs (xDv k D) hX hDV
    refine Runs.seq_pred (Runs.pt he5 hm5) (fun s hs => ?_) (by omega)
    rw [hs]
    have h574 : u5.core.ptrs 574 = ((EX k D (D 0) % 4 : ℕ) : ℤ) := by
      rw [l5 574 (by omega), u4p 574 (by norm_num), u2p 574 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num), x6]
    obtain ⟨w1, w2, w3, w4, w5⟩ := WSEL_fin u5 (EX k D (D 0) % 4) (Nat.mod_lt _ (by norm_num)) h574
      (by rw [l5 10 (by omega), U4.p10]) (by rw [l5 11 (by omega), U4.p11]) (by rw [l5 45 (by omega), U4.p45])
    refine Runs.seq_le (Runs.fin WSEL_noloop u5) (fun s hs => ?_) (c2 := 16) ?_
    · rw [hs]
      refine Runs.of_fin ADDWC_noloop ?_ (ADDWC_steps _)
      set u6 := WSEL.fin u5
      have hA := ADDWC_W (n := n) hk p u6 _ (oN_lt hX) (by rw [w4, l1]) (by rw [w4, l5 402 (by omega), U4.p402])
      have r541 : u6.core.regs 541 = y0.core.regs 541 := by rw [w5 541 (by norm_num) (by norm_num), l4, u4r]
      have r542 : u6.core.regs 542 = y0.core.regs 542 := by rw [w5 542 (by norm_num) (by norm_num), l4, u4r]
      rw [r541, r542, w1, ← I_pow_mod4] at hA
      have hm6 : u6.core.mem = y0.core.mem := by rw [w3, l3, u4m]
      obtain ⟨a1, a2, a3, -⟩ := ADDWC_fin u6
      refine ⟨hA.congr hm6.symm rfl, fun q hq => ?_, fun q hq => ?_, fun a ha => ?_⟩
      · rw [a2 q (by omega) (by omega), w4, l5 q (by omega), F4.1 q hq]
      · rw [a3 q (by omega) (by omega) (by omega), w5 q (by omega) (by omega), l4, F4.2.1 q hq]
      · rw [a1, w2, l2, F4.2.2 a ha]
    · exact Nat.add_le_add_right (WSEL_steps u5) 16 |>.trans (by omega)
  · have : D 0 * (31 + 2) ≤ k * 33 := Nat.mul_le_mul_right _ hs
    omega
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma keepL_len (D : ℕ → ℕ) (keep : ℕ → Bool) : (keepL D keep).length ≤ D 0 := by
  unfold keepL; exact (List.length_filter_le _ _).trans (by simp)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma getD_mem' {L : List ℕ} {i : ℕ} (h : i < L.length) : L.getD i 0 ∈ L := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma oN_lt (k n : ℕ) (D : ℕ → ℕ) (h : ∀ i ≤ 3 * k, D i < Rec.rad k n i) : oN k n D < Kc k n := by
  unfold oN; rw [Kc_eq_oW]; exact oval_lt k n (3 * k) D h
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn B.rad rsu rmu rdi skp
lemma UCtx.congr {k n : ℕ} {p : ℤ} {t : ℝ} {s s' : MState} (h : UCtx k n p t s)
    (hp : ∀ q, (q < 400 ∨ q = 401 ∨ q = 402 ∨ q = 404 ∨ q = 405 ∨ q = 447) → s'.core.ptrs q = s.core.ptrs q)
    (hr1 : s'.core.regs 532 = s.core.regs 532) (hr2 : s'.core.regs 550 = s.core.regs 550)
    (hi : s'.intMem = s.intMem) : UCtx k n p t s' :=
  { p0 := (hp 0 (by norm_num)).trans h.p0, p10 := (hp 10 (by norm_num)).trans h.p10,
    p11 := (hp 11 (by norm_num)).trans h.p11, p12 := (hp 12 (by norm_num)).trans h.p12,
    p14 := (hp 14 (by norm_num)).trans h.p14, p18 := (hp 18 (by norm_num)).trans h.p18,
    p43 := (hp 43 (by norm_num)).trans h.p43, p45 := (hp 45 (by norm_num)).trans h.p45,
    p46 := (hp 46 (by norm_num)).trans h.p46, p47 := (hp 47 (by norm_num)).trans h.p47,
    p401 := (hp 401 (by norm_num)).trans h.p401, p402 := (hp 402 (by norm_num)).trans h.p402,
    p404 := (hp 404 (by norm_num)).trans h.p404, p405 := (hp 405 (by norm_num)).trans h.p405,
    p447 := (hp 447 (by norm_num)).trans h.p447, r532 := hr1.trans h.r532, r550 := hr2.trans h.r550,
    tab := hi ▸ h.tab, recs := hi ▸ h.recs, tabs := hi ▸ h.tabs, hp := h.hp }
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma m1 (k : ℕ) : (PRE11a.comp (aT11 k)).length = PRE11a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open LindbladStructLearn.Urs
lemma IsQ.add {x y : ℝ} (hx : IsQ x) (hy : IsQ y) : IsQ (x + y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, by push_cast; rfl⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open LindbladStructLearn.Urs
lemma IsQ.mul {x y : ℝ} (hx : IsQ x) (hy : IsQ y) : IsQ (x * y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a * b, by push_cast; rfl⟩
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open LindbladStructLearn.Urs
lemma IsQ.div {x y : ℝ} (hx : IsQ x) (hy : IsQ y) : IsQ (x / y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a / b, by push_cast; rfl⟩
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
theorem _root_.solution :
    ∀ {k : ℕ} {n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) {p : ℤ} {t : ℝ} (y0 : MState) (hU : UCtx k n p t y0)
    (b : ℕ) (hb : b < Rec.Kc k n) (hidx : isIdxD k (Rec.Dseq k n b))
    (h410 : y0.core.ptrs 410 = recA k p b) (h431 : y0.core.ptrs 431 = Rec.Dseq k n b 0),
    Runs (XCOMP k) y0 (fun y => WAcc k n p ⟨y0.core.regs 541, y0.core.regs 542⟩ y0 y
      [(oN k n (xDv k (Rec.Dseq k n b)),
        star (Complex.I ^ EX k (Rec.Dseq k n b) (Rec.Dseq k n b 0)))] ∧ FrM k y0 y) (100 * k + 100) :=
  @LindbladStructLearn.Mach.M11.PD.XCOMP_run
end LindbladStructLearn.Mach.M11.PD
