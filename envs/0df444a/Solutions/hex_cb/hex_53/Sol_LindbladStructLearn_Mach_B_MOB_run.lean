-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.MOB_run
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:41:08.275281+00:00
-- url     : https://prove2.me/submissions/e884a093-3422-4443-b6e4-e38d45dec771

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Theorems.hex_a8.hex_70.Thm_LindbladStructLearn_Mach_B_MOBy_run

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
lemma mobp_of {q : ℕ} (hq : q ∉ MOBp) : q ∉ TMPtrs ∧ q ≠ 500 ∧ q ≠ 501 ∧ q ≠ 502 ∧ q ≠ 503 ∧ q ≠ 504 ∧
    q ≠ 505 ∧ q ≠ 506 ∧ q ≠ 507 ∧ q ≠ 508 ∧ q ≠ 509 ∧ q ≠ 510 ∧ q ≠ 511 ∧ q ≠ 606 ∧ q ≠ 620 ∧ q ≠ 660 ∧
    q ≠ 661 ∧ q ≠ 662 ∧ q ≠ 663 := by
  simp only [MOBp, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
  tauto
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma mobr_of {q : ℕ} (hq : q ∉ MOBr) : q ∉ TMRegs ∧ q ≠ 602 ∧ q ≠ 603 ∧ q ≠ 611 ∧ q ≠ 615 ∧ q ≠ 616 := by
  simp only [MOBr, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
  tauto
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
theorem MOB_run (s : MState) (l m : ℕ) (BT TG W CF : ℤ) (τ : ℕ → ℕ → ℕ)
    (h601 : s.core.ptrs 601 = l) (h650 : s.core.ptrs 650 = 2 ^ l) (h502 : s.core.ptrs 502 = m)
    (h633 : s.core.ptrs 633 = BT) (h634 : s.core.ptrs 634 = TG) (h10 : s.core.ptrs 10 = 0)
    (h670 : s.core.ptrs 670 = W) (h671 : s.core.ptrs 671 = W + 2 * 2 ^ l) (h672 : s.core.ptrs 672 = W + 4 * 2 ^ l)
    (h673 : s.core.ptrs 673 = W + 8 * 2 ^ l) (h674 : s.core.ptrs 674 = W + 8 * 2 ^ l + 2 ^ l * l)
    (h675 : s.core.ptrs 675 = W + 8 * 2 ^ l + 2 ^ l * l + 2 * l)
    (h676 : s.core.ptrs 676 = W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 2 * m)
    (h677 : s.core.ptrs 677 = W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 4 * m)
    (h679 : s.core.ptrs 679 = CF) (hCF : W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 6 * m ≤ CF)
    (h601r : s.core.regs 601 = 0)
    (hBT : ∀ w : ℕ, w < 2 ^ l → ∀ i : ℕ, i < l → s.intMem (BT + w * l + i) = ((w / 2 ^ i % 2 : ℕ) : ℤ))
    (hτ : ∀ w : ℕ, w < 2 ^ l → ∀ i : ℕ, i < l → s.intMem (TG + w * l + i) = 2 * τ w i ∧ τ w i < 2 ^ l) :
    Runs MOB s (fun u => u.intMem = s.intMem ∧ u.output = s.output ∧ u.durations = s.durations ∧
      (∀ q, q ∉ MOBp → u.core.ptrs q = s.core.ptrs q) ∧ (∀ q, q ∉ MOBr → u.core.regs q = s.core.regs q) ∧
      (∀ a, (a < W ∨ W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 6 * m ≤ a) → u.core.mem a = s.core.mem a) ∧
      cpx (u.core.regs 602) (u.core.regs 603) =
        ∑ y ∈ Finset.range (2 ^ l), (sgnY l y : ℂ) * ∑ j ∈ Finset.range m,
          LindbladStructLearn.Gibbs.qcoef
            (ncG l (2 ^ l) (cyv s.core.mem CF y) (fun w i => s.core.mem (W + 8 * 2 ^ l + w * l + i)) τ
              (fun v => cAt s.core.mem (W + 4 * 2 ^ l + 4 * v + 2)))
            (ncG l (2 ^ l) (cyv s.core.mem CF y) (fun w i => s.core.mem (W + 8 * 2 ^ l + w * l + i)) τ
              (fun v => cAt s.core.mem (W + 4 * 2 ^ l + 4 * v))) j)
      (2 ^ l * (l * 16 + 40 + TMcost l (2 ^ l) m) + 6) := by
  have hTM : 2 ^ l * (l * 15 + 21 + TMcost l (2 ^ l) m + 2) ≤ 2 ^ l * (l * 16 + 40 + TMcost l (2 ^ l) m) :=
    Nat.mul_le_mul_left _ (by omega)
  unfold MOB; simp only [sq]
  refine Runs.ins_le (i := .core (.const 602 0)) trivial ?_
    (c := 3 + (2 ^ l * (l * 15 + 21 + TMcost l (2 ^ l) m + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.const 603 0)) trivial ?_
    (c := 2 + (2 ^ l * (l * 15 + 21 + TMcost l (2 ^ l) m + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.pcopy 660 633)) trivial ?_
    (c := 1 + (2 ^ l * (l * 15 + 21 + TMcost l (2 ^ l) m + 2) + 1)) (by omega)
  refine Runs.ins_le (i := .core (.pset 663 0)) trivial ?_
    (c := (2 ^ l * (l * 15 + 21 + TMcost l (2 ^ l) m + 2) + 1)) (by omega)
  have h0 : MOBInv s l m BT W CF τ 0 (ains (.core (.pset 663 0)) (ains (.core (.pcopy 660 633))
      (ains (.core (.const 603 0)) (ains (.core (.const 602 0)) s)))) := by
    simp only [MOBInv, ains_pset, ains_pcopy, ains_const]
    refine ⟨by first | trivial | rfl, by first | trivial | rfl, by first | trivial | rfl, fun q hq => ?_, ?_, ?_, ?_,
      fun q hq => ?_, fun a _ _ => by first | trivial | rfl, ?_⟩
    · have hq' := mobp_of hq
      rw [Function.update_of_ne hq'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
        Function.update_of_ne hq'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    · rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), h502]
    · rw [Function.update_of_ne (by decide), Function.update_self, h633]; push_cast; ring
    · rw [Function.update_self]; simp
    · obtain ⟨-, b602, b603, -⟩ := mobr_of hq
      rw [Function.update_of_ne b603, Function.update_of_ne b602]
    · rw [Function.update_self, Function.update_of_ne (by decide), Function.update_self]
      simp only [Finset.range_zero, Finset.sum_empty, cpx]; rfl
  have nm650 : (650 : ℕ) ∉ MOBp := by simp [MOBp, TMPtrs, mainPtrs, qPtrs]
  refine (Runs.forLoop (x := 650) (y := 663) (b := MOBy) (MOBInv s l m BT W CF τ) (2 ^ l)
    (l * 15 + 21 + TMcost l (2 ^ l) m) (fun j z hz => ⟨?_, hz.2.2.2.2.2.2.1⟩) (fun j hj z hz => ?_) _ h0).mono
    ?_ le_rfl
  · rw [hz.2.2.2.1 650 nm650, h650]; push_cast; rfl
  · exact MOBy_run s l m BT TG W CF τ h601 h650 h633 h634 h10 h670 h671 h672 h673 h674 h675 h676 h677 h679 hCF
      h601r hBT hτ j hj (tick z) hz
  · rintro u ⟨sT, ⟨zi, zo, zd, zp, -, -, -, zr, zm, zs⟩, rfl⟩
    have hN : (0 : ℤ) ≤ 2 ^ l := by positivity
    have hNl : (0 : ℤ) ≤ 2 ^ l * l := by positivity
    have hm0 : (0 : ℤ) ≤ m := by positivity
    exact ⟨zi, zo, zd, zp, zr, fun a ha => zm a (by omega) (by omega), zs⟩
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
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
theorem _root_.solution :
    ∀ (s : MState) (l m : ℕ) (BT TG W CF : ℤ) (τ : ℕ → ℕ → ℕ)
    (h601 : s.core.ptrs 601 = l) (h650 : s.core.ptrs 650 = 2 ^ l) (h502 : s.core.ptrs 502 = m)
    (h633 : s.core.ptrs 633 = BT) (h634 : s.core.ptrs 634 = TG) (h10 : s.core.ptrs 10 = 0)
    (h670 : s.core.ptrs 670 = W) (h671 : s.core.ptrs 671 = W + 2 * 2 ^ l) (h672 : s.core.ptrs 672 = W + 4 * 2 ^ l)
    (h673 : s.core.ptrs 673 = W + 8 * 2 ^ l) (h674 : s.core.ptrs 674 = W + 8 * 2 ^ l + 2 ^ l * l)
    (h675 : s.core.ptrs 675 = W + 8 * 2 ^ l + 2 ^ l * l + 2 * l)
    (h676 : s.core.ptrs 676 = W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 2 * m)
    (h677 : s.core.ptrs 677 = W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 4 * m)
    (h679 : s.core.ptrs 679 = CF) (hCF : W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 6 * m ≤ CF)
    (h601r : s.core.regs 601 = 0)
    (hBT : ∀ w : ℕ, w < 2 ^ l → ∀ i : ℕ, i < l → s.intMem (BT + w * l + i) = ((w / 2 ^ i % 2 : ℕ) : ℤ))
    (hτ : ∀ w : ℕ, w < 2 ^ l → ∀ i : ℕ, i < l → s.intMem (TG + w * l + i) = 2 * τ w i ∧ τ w i < 2 ^ l),
    Runs MOB s (fun u => u.intMem = s.intMem ∧ u.output = s.output ∧ u.durations = s.durations ∧
      (∀ q, q ∉ MOBp → u.core.ptrs q = s.core.ptrs q) ∧ (∀ q, q ∉ MOBr → u.core.regs q = s.core.regs q) ∧
      (∀ a, (a < W ∨ W + 8 * 2 ^ l + 2 ^ l * l + 2 * l + 6 * m ≤ a) → u.core.mem a = s.core.mem a) ∧
      cpx (u.core.regs 602) (u.core.regs 603) =
        ∑ y ∈ Finset.range (2 ^ l), (sgnY l y : ℂ) * ∑ j ∈ Finset.range m,
          LindbladStructLearn.Gibbs.qcoef
            (ncG l (2 ^ l) (cyv s.core.mem CF y) (fun w i => s.core.mem (W + 8 * 2 ^ l + w * l + i)) τ
              (fun v => cAt s.core.mem (W + 4 * 2 ^ l + 4 * v + 2)))
            (ncG l (2 ^ l) (cyv s.core.mem CF y) (fun w i => s.core.mem (W + 8 * 2 ^ l + w * l + i)) τ
              (fun v => cAt s.core.mem (W + 4 * 2 ^ l + 4 * v))) j)
      (2 ^ l * (l * 16 + 40 + TMcost l (2 ^ l) m) + 6) :=
  @LindbladStructLearn.Mach.B.MOB_run
end LindbladStructLearn.Mach.B
