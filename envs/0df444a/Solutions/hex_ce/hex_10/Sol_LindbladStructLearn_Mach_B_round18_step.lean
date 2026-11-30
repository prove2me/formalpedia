-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.round18_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:54:54.20718+00:00
-- url     : https://prove2.me/submissions/dc24d1c5-e472-4b98-9af6-fbad33ee7c14

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Theorems.hex_ae.hex_d4.Thm_LindbladStructLearn_Mach_B_ROUND18_run
import Theorems.hex_8e.hex_ec.Thm_LindbladStructLearn_Mach_B_UPD13_run

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section

namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma DetRun.single {s : MState} {ins : Instr} (hpc : P[s.core.pc]? = some ins) (hdet : IsDet ins)
    (hout : s.output = none) : DetRun P 1 s (dstep P s) :=
  ⟨fun i hi => by
    have : i = 0 := by omega
    subst this; exact ⟨hout, ins, hpc, hdet⟩, rfl⟩
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma core_fetch {s : MState} {ins : RAMInstr} (h : P[s.core.pc]? = some (.core ins)) :
    (coreProgram P)[s.core.pc]? = some ins := by
  unfold coreProgram; rw [List.getElem?_map, h]; rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma dstep_core {s : MState} {ins : RAMInstr} (h : P[s.core.pc]? = some (.core ins)) :
    dstep P s = ⟨RAMStep (coreProgram P) s.core, s.intMem, s.output, s.durations, s.work + 1⟩ := by
  unfold dstep; rw [h]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma ds_pjle_t {s : MState} {q q' t : ℕ} (h : P[s.core.pc]? = some (.core (.pjle q q' t)))
    (hc : s.core.ptrs q ≤ s.core.ptrs q') :
    dstep P s = ⟨⟨t, s.core.regs, s.core.ptrs, s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := by
  rw [dstep_core h]; unfold RAMStep; simp [core_fetch h, hc]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma ds_pjle_f {s : MState} {q q' t : ℕ} (h : P[s.core.pc]? = some (.core (.pjle q q' t)))
    (hc : ¬ s.core.ptrs q ≤ s.core.ptrs q') :
    dstep P s = ⟨⟨s.core.pc + 1, s.core.regs, s.core.ptrs, s.core.mem⟩, s.intMem, s.output, s.durations, s.work + 1⟩ := by
  rw [dstep_core h]; unfold RAMStep; simp [core_fetch h, hc]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma Plain.isDet {i : Instr} (h : Plain i) : IsDet i := by
  rcases i with ins | _ | _ | _ | _ | _ | _ | _ | _ <;> simp_all [Plain, IsDet]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma dstep_plain {P : Program} {s : MState} {i : Instr} (hf : P[s.core.pc]? = some i)
    (hp : Plain i) : dstep P s = setpc (ains i s) (s.core.pc + 1) := by
  unfold dstep; rw [hf]
  rcases i with ins | _ | _ | _ | _ | _ | _ | _ | _
  · rcases ins <;> simp_all [Plain, ains, setpc, RAMStep, core_fetch hf]
  all_goals simp_all [Plain, ains, setpc]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma ains_setpc (i : Instr) (s : MState) (a : ℕ) : ains i (setpc s a) = setpc (ains i s) a := by
  rcases i with ins | _ | _ | _ | _ | _ | _ | _ | _
  · rcases ins <;> rfl
  all_goals rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma setpc_setpc (s : MState) (a b : ℕ) : setpc (setpc s a) b = setpc s b := rfl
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
variable {P : Program}
lemma Placed.left {base : ℕ} {l1 l2 : List Instr} (h : Placed P base (l1 ++ l2)) : Placed P base l1 := by
  intro i hi
  rw [h i (by simp; omega), List.getElem?_append_left hi]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Placed.right {base : ℕ} {l1 l2 : List Instr} (h : Placed P base (l1 ++ l2)) :
    Placed P (base + l1.length) l2 := by
  intro i hi
  rw [add_assoc, h (l1.length + i) (by simp; omega), List.getElem?_append_right (by omega)]
  simp
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma Placed.head {base : ℕ} {i : Instr} {l : List Instr} (h : Placed P base (i :: l)) :
    P[base]? = some i := by
  have := h 0 (by simp); simpa using this
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma getElem?_cons_append_last {α : Type*} (a j : α) (l : List α) :
    (a :: (l ++ [j]))[1 + l.length]? = some j := by
  rw [add_comm, List.getElem?_cons_succ, List.getElem?_append_right le_rfl]; simp
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma getElem?_cons_append_mid {α : Type*} (a j : α) (l r : List α) :
    (a :: (l ++ j :: r))[1 + l.length]? = some j := by
  rw [add_comm, List.getElem?_cons_succ, List.getElem?_append_right le_rfl]; simp
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma pjle_t' {s : MState} {a x y t : ℕ} (hf : P[(setpc s a).core.pc]? = some (.core (.pjle x y t)))
    (hc : s.core.ptrs x ≤ s.core.ptrs y) : dstep P (setpc s a) = setpc (tick s) t := by
  rw [ds_pjle_t hf hc]; rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma pjle_f' {s : MState} {a x y t : ℕ} (hf : P[(setpc s a).core.pc]? = some (.core (.pjle x y t)))
    (hc : ¬ s.core.ptrs x ≤ s.core.ptrs y) : dstep P (setpc s a) = setpc (tick s) (a + 1) := by
  rw [ds_pjle_f hf hc]; rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
theorem Exec.detRun {st : Stmt} {s s' : MState} {m : ℕ} (h : Exec st s s' m) :
    ∀ base, Placed P base (st.comp base) → st.WF → s.output = none →
      DetRun P m (setpc s base) (setpc s' (base + st.len)) := by
  induction h with
  | ins i s hp =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some i := hP.head
    have := DetRun.single hf (Plain.isDet hwf) hout
    rw [dstep_plain hf hwf, ains_setpc, setpc_setpc] at this
    simpa [Stmt.len] using this
  | @seq a b s s1 s2 m1 m2 h1 h2 ih1 ih2 =>
    intro base hP hwf hout
    have hP1 := hP.left
    have hP2 := hP.right
    rw [Stmt.comp_length] at hP2
    have r1 := ih1 base hP1 hwf.1 hout
    have r2 := ih2 (base + a.len) hP2 hwf.2 (by rw [h1.output]; exact hout)
    have := r1.trans r2
    simpa [Stmt.len, add_assoc] using this
  | @loopDone x y b s hc =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.pjle x y (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have := DetRun.single hf trivial hout
    rw [pjle_t' hf hc] at this
    simpa [Stmt.len, add_assoc] using this
  | @loopStep x y b s s1 s2 m1 m2 hc h1 h2 ih1 ih2 =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.pjle x y (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have r0 := DetRun.single hf trivial hout
    rw [pjle_f' hf hc] at r0
    have hPb : Placed P (base + 1) (b.comp (base + 1)) := by
      have := (hP.left (l2 := [.core (.pjle 0 0 base)])).right (l1 := [_])
      simpa using this
    have r1 := ih1 (base + 1) hPb hwf (by simpa [tick] using hout)
    have hfj : P[(setpc s1 (base + 1 + b.len)).core.pc]? = some (.core (.pjle 0 0 base)) := by
      have := hP (1 + b.len) (by rw [Stmt.comp_length]; simp [Stmt.len]; omega)
      simp only [setpc_pc]; rw [← add_assoc] at this; rw [this]
      simp only [Stmt.comp, List.singleton_append, List.cons_append]
      rw [← Stmt.comp_length b (base + 1)]
      exact getElem?_cons_append_last _ _ _
    have hout1 : s1.output = none := by rw [h1.output]; simpa [tick] using hout
    have r2 := DetRun.single hfj trivial hout1
    rw [pjle_t' hfj le_rfl] at r2
    have r3 := ih2 base hP hwf (by simpa [tick] using hout1)
    have := ((r0.trans r1).trans (by simpa [setpc, tick] using r2)).trans r3
    simpa [add_comm, add_assoc, add_left_comm] using this
  | @iteT x y a b s s1 m hc h1 ih =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.pjle x y (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have r0 := DetRun.single hf trivial hout
    rw [pjle_t' hf hc] at r0
    have hPa : Placed P (base + b.len + 2) (a.comp (base + b.len + 2)) := by
      have := hP.right (l1 := [.core (.pjle x y (base + b.len + 2))] ++ b.comp (base + 1) ++
        [.core (.pjle 0 0 (base + a.len + b.len + 2))])
      have e : base + ([Instr.core (RAMInstr.pjle x y (base + b.len + 2))] ++ b.comp (base + 1) ++
          [Instr.core (RAMInstr.pjle 0 0 (base + a.len + b.len + 2))]).length = base + b.len + 2 := by
        simp [Stmt.comp_length]; ring
      rw [e] at this
      exact this
    have r1 := ih (base + b.len + 2) hPa hwf.1 (by simpa [tick] using hout)
    have := r0.trans r1
    simpa [Stmt.len, add_comm, add_assoc, add_left_comm] using this
  | @iteF x y a b s s1 m hc h1 ih =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.pjle x y (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have r0 := DetRun.single hf trivial hout
    rw [pjle_f' hf hc] at r0
    have hPb : Placed P (base + 1) (b.comp (base + 1)) := by
      have := ((hP.left (l2 := a.comp (base + b.len + 2))).left
        (l2 := [.core (.pjle 0 0 (base + a.len + b.len + 2))])).right (l1 := [_])
      simpa using this
    have r1 := ih (base + 1) hPb hwf.2 (by simpa [tick] using hout)
    have hfj : P[(setpc s1 (base + 1 + b.len)).core.pc]? =
        some (.core (.pjle 0 0 (base + a.len + b.len + 2))) := by
      have := hP (1 + b.len) (by rw [Stmt.comp_length]; simp [Stmt.len]; omega)
      simp only [setpc_pc]; rw [← add_assoc] at this; rw [this]
      simp only [Stmt.comp, List.singleton_append, List.cons_append, List.append_assoc,
        List.nil_append]
      rw [← Stmt.comp_length b (base + 1)]
      exact getElem?_cons_append_mid _ _ _ _
    have hout1 : s1.output = none := by rw [h1.output]; simpa [tick] using hout
    have r2 := DetRun.single hfj trivial hout1
    rw [pjle_t' hfj le_rfl] at r2
    have := (r0.trans r1).trans r2
    simpa [Stmt.len, setpc, tick, add_comm, add_assoc, add_left_comm] using this
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Rec
open scoped BigOperators
theorem Dseq_inj (k n : ℕ) (hn : 1 ≤ n) (j j' : ℕ) (hj : j < Kc k n) (hj' : j' < Kc k n)
    (h : ∀ i ≤ 3 * k, Dseq k n j i = Dseq k n j' i) : j = j' := by
  rw [← Dseq_val k n hn j hj, ← Dseq_val k n hn j' hj']
  exact oval_congr k n _ _ _ h
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma site_lt (hD : InRange k n D) (r : ℕ) (hr : r < k) : D (1 + r) < n := by
  have := hD (1 + r) (by omega)
  rwa [rad, if_neg (by omega), if_pos (by omega)] at this
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}

def sig (hD : InRange k n D) (r : Fin (D 0)) : Fin n :=
  ⟨D (1 + r), site_lt hD r (lt_of_lt_of_le r.2 (s_le hD))⟩
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma sig_inj (hD : InRange k n D) (hv : validD k D) : Function.Injective (sig hD) := by
  intro r r' h
  have := congrArg Fin.val h
  exact Fin.ext (site_inj hv (s_le hD) r.2 r'.2 this)
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma sig_strictMono (hD : InRange k n D) (hv : validD k D) : StrictMono (sig hD) := by
  intro r r' h
  exact site_strict hv (s_le hD) h r'.2
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
def sigE (hD : InRange k n D) (hv : validD k D) : Fin (D 0) ↪ Fin n := ⟨sig hD, sig_inj hD hv⟩
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
lemma supp_eq (hD : InRange k n D) (hv : validD k D) :
    pairSupport (pairOf n k D) = Finset.univ.map (sigE hD hv) := by
  have hs := s_le hD
  ext i
  rw [mem_pairSupport]
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  by_cases hex : ∃ r < D 0, D (1 + r) = i
  · obtain ⟨r, hr, he⟩ := hex
    have h := pairOf_site hD hv r hr i he.symm
    rw [h.1, h.2]
    refine ⟨fun _ => ⟨⟨r, hr⟩, Fin.ext he⟩, fun _ => ?_⟩
    have hnz := ((hv r (by omega)).2 hr).1
    by_contra hc
    push Not at hc
    apply hnz
    have a := congrArg Fin.val hc.1
    have b := congrArg Fin.val hc.2
    rw [L1_val hD r (by omega)] at a
    rw [L2_val hD r (by omega)] at b
    exact ⟨a, b⟩
  · push Not at hex
    have h := pairOf_off (k := k) i hex
    rw [h.1, h.2]
    simp only [ne_eq, not_true_eq_false, or_self, false_iff, not_exists]
    intro r hr
    exact hex r r.2 (congrArg Fin.val hr)
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
theorem card_pairOf (hD : InRange k n D) (hv : validD k D) :
    (pairSupport (pairOf n k D)).card = D 0 := by
  rw [supp_eq hD hv, Finset.card_map, Finset.card_univ, Fintype.card_fin]
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
theorem recordPair_invalid (im : ℤ → ℤ) (b : ℤ) (h : im b = k + 1) : recordPair n k im b = none := by
  unfold recordPair
  dsimp only
  rw [if_neg]
  rw [h]; omega
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
theorem recordPair_valid (hD : InRange k n D) (hv : validD k D) (im : ℤ → ℤ) (b : ℤ)
    (him : ∀ i ≤ 3 * k, im (b + i) = D i) :
    recordPair n k im b = some (pairOf n k D) := by
  have hs := s_le hD
  have h0 : im b = D 0 := by simpa using him 0 (by omega)
  have hsN : (im b).toNat = D 0 := by rw [h0]; simp
  have hsite : ∀ r : ℕ, r < D 0 → im (b + 1 + r) = D (1 + r) := fun r hr => by
    have := him (1 + r) (by omega); push_cast at this; rw [← this]; ring_nf
  have hl1 : ∀ r : ℕ, r < D 0 → im (b + 1 + k + r) = D (1 + k + r) := fun r hr => by
    have := him (1 + k + r) (by omega); push_cast at this; rw [← this]; ring_nf
  have hl2 : ∀ r : ℕ, r < D 0 → im (b + 1 + 2 * k + r) = D (1 + 2 * k + r) := fun r hr => by
    have := him (1 + 2 * k + r) (by omega); push_cast at this; rw [← this]; ring_nf
  unfold recordPair
  dsimp only
  rw [if_pos]
  swap
  · refine ⟨by rw [h0]; omega, by rw [h0]; omega, ?_, ?_⟩
    · intro r hr
      rw [hsN] at hr
      rw [hsite r hr, hl1 r hr, hl2 r hr]
      have := site_lt hD r (by omega)
      have := l1_lt hD r (by omega)
      have := l2_lt hD r (by omega)
      omega
    · intro r hr
      rw [hsN] at hr
      have e1 := hsite r (by omega)
      have e2 := hsite (r + 1) hr
      have := site_strict hv hs (by omega : r < r + 1) hr
      push_cast at e2 ⊢
      rw [e1, e2]; exact_mod_cast this
  congr 1
  have equiv : ∀ (i : Fin n) (r : ℕ), (r < (im b).toNat ∧ im (b + 1 + r) = ((i : ℕ) : ℤ)) ↔
      (r < D 0 ∧ D (1 + r) = (i : ℕ)) := by
    intro i r
    rw [hsN]
    constructor
    · rintro ⟨hr, he⟩; rw [hsite r hr] at he; exact ⟨hr, by exact_mod_cast he⟩
    · rintro ⟨hr, he⟩; rw [hsite r hr]; exact ⟨hr, by exact_mod_cast he⟩
  refine Prod.ext ?_ ?_ <;> funext i <;> dsimp only
  · by_cases hex : ∃ r < D 0, D (1 + r) = i
    · obtain ⟨r, hr, he⟩ := hex
      rw [(pairOf_site hD hv r hr i he.symm).1]
      split_ifs with h
      · have hf := (equiv i _).1 (Nat.find_spec h)
        have : Nat.find h = r := site_inj hv hs hf.1 hr (hf.2.trans he.symm)
        apply Fin.ext; simp only [L1]; rw [this, hl1 r hr]; simp
      · exact absurd ⟨r, (equiv i r).2 ⟨hr, he⟩⟩ h
    · push Not at hex
      rw [(pairOf_off (k := k) i hex).1]
      split_ifs with h
      · obtain ⟨r, hr⟩ := h
        exact absurd ((equiv i r).1 hr).2 (hex r ((equiv i r).1 hr).1)
      · rfl
  · by_cases hex : ∃ r < D 0, D (1 + r) = i
    · obtain ⟨r, hr, he⟩ := hex
      rw [(pairOf_site hD hv r hr i he.symm).2]
      split_ifs with h
      · have hf := (equiv i _).1 (Nat.find_spec h)
        have : Nat.find h = r := site_inj hv hs hf.1 hr (hf.2.trans he.symm)
        apply Fin.ext; simp only [L2]; rw [this, hl2 r hr]; simp
      · exact absurd ⟨r, (equiv i r).2 ⟨hr, he⟩⟩ h
    · push Not at hex
      rw [(pairOf_off (k := k) i hex).2]
      split_ifs with h
      · obtain ⟨r, hr⟩ := h
        exact absurd ((equiv i r).1 hr).2 (hex r ((equiv i r).1 hr).1)
      · rfl
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1
variable {k n : ℕ} {D : ℕ → ℕ}
theorem code_unique (D D' : ℕ → ℕ) (hD : InRange k n D) (hv : validD k D) (hD' : InRange k n D')
    (hv' : validD k D') (h : pairOf n k D = pairOf n k D') : ∀ i ≤ 3 * k, D i = D' i := by
  have h0 : D 0 = D' 0 := by rw [← card_pairOf hD hv, ← card_pairOf hD' hv', h]
  have hs := s_le hD
  have hs' := s_le hD'
  set S := pairSupport (pairOf n k D) with hS
  have hcard : S.card = D 0 := card_pairOf hD hv
  have mem1 : ∀ r, sig hD r ∈ S := by
    intro r; rw [hS, supp_eq hD hv]; exact Finset.mem_map_of_mem _ (Finset.mem_univ r)
  have mem2 : ∀ r, sig hD' (Fin.cast h0 r) ∈ S := by
    intro r; rw [hS, h, supp_eq hD' hv']; exact Finset.mem_map_of_mem _ (Finset.mem_univ _)
  have e1 := Finset.orderEmbOfFin_unique hcard mem1 (sig_strictMono hD hv)
  have e2 := Finset.orderEmbOfFin_unique hcard mem2
    ((sig_strictMono hD' hv').comp (Fin.cast_strictMono h0))
  have hsite : ∀ r (hr : r < D 0), sig hD ⟨r, hr⟩ = sig hD' ⟨r, h0 ▸ hr⟩ := by
    intro r hr
    have := congrFun (e1.trans e2.symm) ⟨r, hr⟩
    exact this
  have hsite' : ∀ r < D 0, D (1 + r) = D' (1 + r) := fun r hr => congrArg Fin.val (hsite r hr)
  have hlet : ∀ r < D 0, D (1 + k + r) = D' (1 + k + r) ∧ D (1 + 2 * k + r) = D' (1 + 2 * k + r) := by
    intro r hr
    have hr' : r < D' 0 := h0 ▸ hr
    have a := pairOf_site hD hv r hr (sig hD ⟨r, hr⟩) rfl
    have b := pairOf_site hD' hv' r hr' (sig hD ⟨r, hr⟩) (by rw [hsite r hr]; rfl)
    rw [h] at a
    rw [← L1_val hD r (by omega), ← L1_val hD' r (by omega), ← L2_val hD r (by omega),
      ← L2_val hD' r (by omega), ← a.1, ← a.2, b.1, b.2]
    exact ⟨rfl, rfl⟩
  intro i hi
  rcases pos_cases i hi with rfl | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · exact h0
  · by_cases hr0 : r < D 0
    · exact hsite' r hr0
    · rw [((hv r hr).1 (by omega)).1, ((hv' r hr).1 (by omega)).1]
  · by_cases hr0 : r < D 0
    · exact (hlet r hr0).1
    · rw [((hv r hr).1 (by omega)).2.1, ((hv' r hr).1 (by omega)).2.1]
  · by_cases hr0 : r < D 0
    · exact (hlet r hr0).2
    · rw [((hv r hr).1 (by omega)).2.2, ((hv' r hr).1 (by omega)).2.2]
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
lemma recCell_valid (k n j : ℕ) (hv : validD k (Dseq k n j)) (i : ℕ) : recCell k n j i = Dseq k n j i := by
  unfold recCell; split_ifs with h
  · subst h; rfl
  · rfl
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma tens_mul {n : ℕ} (a b : Fin n → Op Bool) :
    tens a * tens b = tens (fun i => a i * b i) := by
  ext x z
  simp only [tens, Matrix.mul_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp [Finset.prod_mul_distrib]
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma tens_trace {n : ℕ} (a : Fin n → Op Bool) :
    (tens a).trace = ∏ i, (a i).trace := by
  simp only [Matrix.trace, Matrix.diag, tens]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma ntr_tens {n : ℕ} (a : Fin n → Op Bool) :
    ntr (tens a) = ∏ i, (a i).trace / 2 := by
  rw [ntr, tens_trace, Finset.prod_div_distrib]
  simp
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma pauliMatrix_eq_tens {n : ℕ} (p : Pauli n) :
    pauliMatrix p = tens (fun i => onePauli (p i)) := rfl
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma onePauli_zero : onePauli 0 = 1 := by
  ext x y; cases x <;> cases y <;> simp [onePauli]
end LindbladStructLearn.FourierAux
namespace LindbladStructLearn.FourierAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn
lemma trace_onePauli_mul (a c : Fin 4) :
    (onePauli a * onePauli c).trace = if a = c then 2 else 0 := by
  fin_cases a <;> fin_cases c <;>
    simp [onePauli, Matrix.trace, Matrix.mul_apply] <;> norm_num
end LindbladStructLearn.FourierAux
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
variable {P : Program}
lemma jle_t' {s : MState} {a r t : ℕ} (hf : P[(setpc s a).core.pc]? = some (.core (.jle r t)))
    (hc : s.core.regs r ≤ 0) : dstep P (setpc s a) = setpc (tick s) t := by
  have hc' := core_fetch hf
  simp only [setpc_pc] at hc'
  rw [dstep_core hf]; unfold RAMStep; simp [hc', hc, setpc, tick]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
lemma jle_f' {s : MState} {a r t : ℕ} (hf : P[(setpc s a).core.pc]? = some (.core (.jle r t)))
    (hc : ¬ s.core.regs r ≤ 0) : dstep P (setpc s a) = setpc (tick s) (a + 1) := by
  have hc' := core_fetch hf
  simp only [setpc_pc] at hc'
  rw [dstep_core hf]; unfold RAMStep; simp [hc', hc, setpc, tick]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
theorem Exec2.detRun {st : Stmt2} {s s' : MState} {m : ℕ} (h : Exec2 st s s' m) :
    ∀ base, Placed P base (st.comp base) → st.WF → s.output = none →
      DetRun P m (setpc s base) (setpc s' (base + st.len)) := by
  induction h with
  | ins i s hp =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some i := hP.head
    have := DetRun.single hf (Plain.isDet hwf) hout
    rw [dstep_plain hf hwf, ains_setpc, setpc_setpc] at this
    simpa [Stmt2.len] using this
  | @seq a b s s1 s2 m1 m2 h1 h2 ih1 ih2 =>
    intro base hP hwf hout
    have hP1 := hP.left
    have hP2 := hP.right
    rw [Stmt2.comp_length] at hP2
    have r1 := ih1 base hP1 hwf.1 hout
    have r2 := ih2 (base + a.len) hP2 hwf.2 (by rw [h1.output]; exact hout)
    have := r1.trans r2
    simpa [Stmt2.len, add_assoc] using this
  | @loopDone x y b s hc =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.pjle x y (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have := DetRun.single hf trivial hout
    rw [pjle_t' hf hc] at this
    simpa [Stmt2.len, add_assoc] using this
  | @loopStep x y b s s1 s2 m1 m2 hc h1 h2 ih1 ih2 =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.pjle x y (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have r0 := DetRun.single hf trivial hout
    rw [pjle_f' hf hc] at r0
    have hPb : Placed P (base + 1) (b.comp (base + 1)) := by
      have := (hP.left (l2 := [.core (.pjle 0 0 base)])).right (l1 := [_])
      simpa using this
    have r1 := ih1 (base + 1) hPb hwf (by simpa [tick] using hout)
    have hfj : P[(setpc s1 (base + 1 + b.len)).core.pc]? = some (.core (.pjle 0 0 base)) := by
      have := hP (1 + b.len) (by rw [Stmt2.comp_length]; simp [Stmt2.len]; omega)
      simp only [setpc_pc]; rw [← add_assoc] at this; rw [this]
      simp only [Stmt2.comp, List.singleton_append, List.cons_append]
      rw [← Stmt2.comp_length b (base + 1)]
      exact getElem?_cons_append_last _ _ _
    have hout1 : s1.output = none := by rw [h1.output]; simpa [tick] using hout
    have r2 := DetRun.single hfj trivial hout1
    rw [pjle_t' hfj le_rfl] at r2
    have r3 := ih2 base hP hwf (by simpa [tick] using hout1)
    have := ((r0.trans r1).trans (by simpa [setpc, tick] using r2)).trans r3
    simpa [add_comm, add_assoc, add_left_comm] using this
  | @iteT x y a b s s1 m hc h1 ih =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.pjle x y (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have r0 := DetRun.single hf trivial hout
    rw [pjle_t' hf hc] at r0
    have hPa : Placed P (base + b.len + 2) (a.comp (base + b.len + 2)) := by
      have := hP.right (l1 := [.core (.pjle x y (base + b.len + 2))] ++ b.comp (base + 1) ++
        [.core (.pjle 0 0 (base + a.len + b.len + 2))])
      have e : base + ([Instr.core (RAMInstr.pjle x y (base + b.len + 2))] ++ b.comp (base + 1) ++
          [Instr.core (RAMInstr.pjle 0 0 (base + a.len + b.len + 2))]).length = base + b.len + 2 := by
        simp [Stmt2.comp_length]; ring
      rw [e] at this
      exact this
    have r1 := ih (base + b.len + 2) hPa hwf.1 (by simpa [tick] using hout)
    have := r0.trans r1
    simpa [Stmt2.len, add_comm, add_assoc, add_left_comm] using this
  | @iteF x y a b s s1 m hc h1 ih =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.pjle x y (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have r0 := DetRun.single hf trivial hout
    rw [pjle_f' hf hc] at r0
    have hPb : Placed P (base + 1) (b.comp (base + 1)) := by
      have := ((hP.left (l2 := a.comp (base + b.len + 2))).left
        (l2 := [.core (.pjle 0 0 (base + a.len + b.len + 2))])).right (l1 := [_])
      simpa using this
    have r1 := ih (base + 1) hPb hwf.2 (by simpa [tick] using hout)
    have hfj : P[(setpc s1 (base + 1 + b.len)).core.pc]? =
        some (.core (.pjle 0 0 (base + a.len + b.len + 2))) := by
      have := hP (1 + b.len) (by rw [Stmt2.comp_length]; simp [Stmt2.len]; omega)
      simp only [setpc_pc]; rw [← add_assoc] at this; rw [this]
      simp only [Stmt2.comp, List.singleton_append, List.cons_append, List.append_assoc,
        List.nil_append]
      rw [← Stmt2.comp_length b (base + 1)]
      exact getElem?_cons_append_mid _ _ _ _
    have hout1 : s1.output = none := by rw [h1.output]; simpa [tick] using hout
    have r2 := DetRun.single hfj trivial hout1
    rw [pjle_t' hfj le_rfl] at r2
    have := (r0.trans r1).trans r2
    simpa [Stmt2.len, setpc, tick, add_comm, add_assoc, add_left_comm] using this

  | @iteRT r a b s s1 m hc h1 ih =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.jle r (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have r0 := DetRun.single hf trivial hout
    rw [jle_t' hf hc] at r0
    have hPa : Placed P (base + b.len + 2) (a.comp (base + b.len + 2)) := by
      have := hP.right (l1 := [.core (.jle r (base + b.len + 2))] ++ b.comp (base + 1) ++
        [.core (.pjle 0 0 (base + a.len + b.len + 2))])
      have e : base + ([Instr.core (RAMInstr.jle r (base + b.len + 2))] ++ b.comp (base + 1) ++
          [Instr.core (RAMInstr.pjle 0 0 (base + a.len + b.len + 2))]).length = base + b.len + 2 := by
        simp [Stmt2.comp_length]; ring
      rw [e] at this
      exact this
    have r1 := ih (base + b.len + 2) hPa hwf.1 (by simpa [tick] using hout)
    have := r0.trans r1
    simpa [Stmt2.len, add_comm, add_assoc, add_left_comm] using this
  | @iteRF r a b s s1 m hc h1 ih =>
    intro base hP hwf hout
    have hf : P[(setpc s base).core.pc]? = some (.core (.jle r (base + b.len + 2))) := by
      simp only [setpc_pc]; exact hP.head
    have r0 := DetRun.single hf trivial hout
    rw [jle_f' hf hc] at r0
    have hPb : Placed P (base + 1) (b.comp (base + 1)) := by
      have := ((hP.left (l2 := a.comp (base + b.len + 2))).left
        (l2 := [.core (.pjle 0 0 (base + a.len + b.len + 2))])).right (l1 := [_])
      simpa using this
    have r1 := ih (base + 1) hPb hwf.2 (by simpa [tick] using hout)
    have hfj : P[(setpc s1 (base + 1 + b.len)).core.pc]? =
        some (.core (.pjle 0 0 (base + a.len + b.len + 2))) := by
      have := hP (1 + b.len) (by rw [Stmt2.comp_length]; simp [Stmt2.len]; omega)
      simp only [setpc_pc]; rw [← add_assoc] at this; rw [this]
      simp only [Stmt2.comp, List.singleton_append, List.cons_append, List.append_assoc,
        List.nil_append]
      rw [← Stmt2.comp_length b (base + 1)]
      exact getElem?_cons_append_mid _ _ _ _
    have hout1 : s1.output = none := by rw [h1.output]; simpa [tick] using hout
    have r2 := DetRun.single hfj trivial hout1
    rw [pjle_t' hfj le_rfl] at r2
    have := (r0.trans r1).trans r2
    simpa [Stmt2.len, setpc, tick, add_comm, add_assoc, add_left_comm] using this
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
namespace LindbladStructLearn.AAux
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma pauliMatrix_zero : pauliMatrix (0 : Pauli n) = 1 := by
  rw [pauliMatrix_eq_tens]
  simp only [Pi.zero_apply, onePauli_zero]
  ext x y
  simp only [tens, Matrix.one_apply]
  rw [Finset.prod_boole]
  simp [funext_iff]
end LindbladStructLearn.AAux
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
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
open LindbladStructLearn.Mach.A1 (recCell validD_congr pairOf_congr)
variable {n k : ℕ}
lemma rec_unique (hn : 1 ≤ n) (j j' : ℕ) (hj : j < Kc k n) (hj' : j' < Kc k n) (hv : validD k (Dseq k n j))
    (hv' : validD k (Dseq k n j')) (h : pairOf n k (Dseq k n j) = pairOf n k (Dseq k n j')) : j = j' :=
  Dseq_inj k n hn j j' hj hj' (code_unique _ _ (Dseq_inRange k n hn j) hv (Dseq_inRange k n hn j') hv' h)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec LindbladStructLearn.Supplement
variable {n k : ℕ}
open Classical in
lemma decode_V (hn : 1 ≤ n) (H : MState) (p : ℤ) (V : ℕ → ℂ)
    (hout : H.output = some p) (hcnt : H.intMem p = Kc k n) (hrec : RecMem n k H.intMem p)
    (Q : Pauli n × Pauli n) (hQ : (pairSupport Q).card ≤ k)
    (hval : ∀ j < Kc k n, validD k (Dseq k n j) → pairOf n k (Dseq k n j) = Q →
      H.core.mem (recA k p j + 3 * k + 1) = (V j).re ∧ H.core.mem (recA k p j + 3 * k + 2) = (V j).im) :
    ∃ j0 < Kc k n, validD k (Dseq k n j0) ∧ pairOf n k (Dseq k n j0) = Q ∧ decode n k H Q = V j0 := by
  obtain ⟨D, hD, hvD, hDQ⟩ := exists_code (by omega) Q hQ
  obtain ⟨j0, hj0, hagree⟩ := Dseq_surj k n hn D hD
  have hD0 := Dseq_inRange k n hn j0
  have hv0 : validD k (Dseq k n j0) := (A1.validD_congr k n D _ hD (fun i hi => (hagree i hi).symm)).mp hvD
  have hQ0 : pairOf n k (Dseq k n j0) = Q := by
    rw [← hDQ]; exact A1.pairOf_congr k n _ _ hD0 hagree
  refine ⟨j0, hj0, hv0, hQ0, ?_⟩
  have hb : ∀ j : ℕ, p + 1 + (j : ℤ) * (3 * k + 3) = recA k p j := fun j => rfl
  have hrp : ∀ j < Kc k n, recordPair n k H.intMem (recA k p j) =
      if validD k (Dseq k n j) then some (pairOf n k (Dseq k n j)) else none := by
    intro j hj
    split_ifs with hv
    · apply recordPair_valid (Dseq_inRange k n hn j) hv
      intro i hi; rw [hrec j hj i hi, A1.recCell_valid k n j hv]
    · apply recordPair_invalid
      have := hrec j hj 0 (by omega)
      simp only [Nat.cast_zero, add_zero] at this
      rw [this]; unfold A1.recCell; simp [hv]
  unfold decode
  rw [hout]
  simp only []
  rw [hcnt, Int.toNat_natCast]
  rw [Finset.sum_eq_single j0]
  · simp only [hb, hrp j0 hj0, if_pos hv0, hQ0]
    rw [if_pos trivial]
    obtain ⟨v1, v2⟩ := hval j0 hj0 hv0 hQ0
    rw [v1, v2]
  · intro j hj hne
    rw [Finset.mem_range] at hj
    simp only [hb, hrp j hj]
    by_cases hv : validD k (Dseq k n j)
    · rw [if_pos hv]
      by_cases h : some (pairOf n k (Dseq k n j)) = some Q
      · exfalso; apply hne
        have hpq : pairOf n k (Dseq k n j) = pairOf n k (Dseq k n j0) := by
          rw [hQ0]; exact Option.some_injective _ h
        exact Dseq_inj k n hn j j0 hj hj0
          (code_unique _ _ (Dseq_inRange k n hn j) hv hD0 hv0 hpq)
      · rw [if_neg h]
    · rw [if_neg hv, if_neg (by simp)]
  · intro h; exact absurd (Finset.mem_range.mpr hj0) h
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec LindbladStructLearn.Supplement
variable {n k : ℕ}
lemma recA_inj (p : ℤ) (j j' : ℕ) (c c' : ℤ) (hc : 0 ≤ c) (hc' : c ≤ 3 * k + 2) (hd : 0 ≤ c') (hd' : c' ≤ 3 * k + 2)
    (h : recA k p j + c = recA k p j' + c') : j = j' ∧ c = c' := by
  unfold recA at h
  have hjj : j = j' := by
    rcases lt_trichotomy j j' with hl | hl | hl
    · exfalso
      have : (j : ℤ) + 1 ≤ j' := by exact_mod_cast hl
      have : ((j : ℤ) + 1) * (3 * k + 3) ≤ (j' : ℤ) * (3 * k + 3) := by
        apply mul_le_mul_of_nonneg_right this; positivity
      nlinarith
    · exact hl
    · exfalso
      have : (j' : ℤ) + 1 ≤ j := by exact_mod_cast hl
      have : ((j' : ℤ) + 1) * (3 * k + 3) ≤ (j : ℤ) * (3 * k + 3) := by
        apply mul_le_mul_of_nonneg_right this; positivity
      nlinarith
  subst hjj
  exact ⟨rfl, by linarith⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec LindbladStructLearn.Mach.CW
open LindbladStructLearn.Supplement
variable {n k : ℕ}
lemma p_lt_recA (p : ℤ) (j : ℕ) : p < recA k p j := by
  unfold recA; have : (0 : ℤ) ≤ j * (3 * k + 3) := by positivity
  omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma placed_mid {P : Program} (A code B : List Instr) (hP : P = A ++ code ++ B) (base : ℕ) (hb : base = A.length) :
    Placed P base code := by
  intro i hi; subst hP hb
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma setpc_self (s : MState) : setpc s s.core.pc = s := by
  cases s; rename_i c i o d w; cases c; rfl
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma l1 (k : ℕ) : (s1 k).length = PRE13a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma recA_gt36 (k : ℕ) (p : ℤ) (hp : 36 ≤ p) (j : ℕ) : 36 < recA k p j := by
  have := p_lt_recA (k := k) p j; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Rec
variable {n k : ℕ}
lemma letter_lt {D : ℕ → ℕ} (hD : InRange k n D) (i : ℕ) (h1 : k + 1 ≤ i) (h2 : i ≤ 3 * k) : D i < 4 := by
  have := hD i h2; simp only [Rec.rad, show i ≠ 0 by omega, if_false, show ¬ i ≤ k by omega] at this; exact this
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Rec
variable {n k : ℕ}
lemma pairOf_snd_zero {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D) :
    (pairOf n k D).2 = 0 ↔ ∀ r < D 0, D (1 + 2 * k + r) = 0 := by
  have hs := s_le hD
  constructor
  · intro h r hr
    have hsite := site_lt hD r (by omega)
    have := (pairOf_site hD hv r hr ⟨D (1 + r), hsite⟩ rfl).2
    rw [h] at this
    have hl := letter_lt (D := D) hD (1 + 2 * k + r) (by omega) (by omega)
    have e := congrArg Fin.val this
    simp [L2] at e
    omega
  · intro h
    funext i
    by_cases hi : ∃ r < D 0, D (1 + r) = (i : ℕ)
    · obtain ⟨r, hr, he⟩ := hi
      rw [(pairOf_site hD hv r hr i he.symm).2]
      apply Fin.ext; simp [L2, h r hr]
    · push Not at hi
      exact (pairOf_off i hi).2
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma pj_det {P : Program} {t : MState} {a x y tg : ℕ} (hf : P[a]? = some (.core (.pjle x y tg)))
    (hc : t.core.ptrs x ≤ t.core.ptrs y) (hout : t.output = none) :
    DetRun P 1 (setpc t a) (setpc (tick t) tg) := by
  have hf' : P[(setpc t a).core.pc]? = some (.core (.pjle x y tg)) := by simpa using hf
  have h := DetRun.single hf' trivial (by simpa using hout)
  rwa [pjle_t' hf' hc] at h
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp p2r
lemma stmt_det {P : Program} {st : Stmt2} {s : MState} {Q : MState → Prop} {c base : ℕ} (h : Runs st s Q c)
    (hP : Placed P base (st.comp base)) (hwf : st.WF) (hout : s.output = none) :
    ∃ u m, DetRun P m (setpc s base) (setpc u (base + st.len)) ∧ m ≤ c ∧ Q u := by
  obtain ⟨u, m, he, hm, hq⟩ := h
  exact ⟨u, m, he.detRun base hP hwf hout, hm, hq⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
lemma ntr_pauli_eq' (Q R : Pauli n) : ntr (pauliMatrix Q * pauliMatrix R) = if Q = R then 1 else 0 := by
  rw [pauliMatrix_eq_tens, pauliMatrix_eq_tens, tens_mul, ntr_tens]
  simp only [trace_onePauli_mul]
  by_cases h : Q = R
  · rw [if_pos h]; subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, Q i ≠ R i := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_neg hi]; simp)
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.CPT
variable {n k : ℕ}
lemma hamVec_eq_zero_of {x : HIdx n k → ℂ} {P : Pauli n × Pauli n}
    (h : ¬ (P.2 = 0 ∧ P.1 ≠ 0 ∧ (support P.1).card ≤ k)) : hamVec x P = 0 := by
  unfold hamVec; rw [dif_neg h]
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
variable {n k : ℕ}

lemma thr_eq (τ : ℝ) (hτ : 0 ≤ τ) (z : ℂ) :
    thrRe τ z.re z.im = (if ‖z‖ ≤ τ then 0 else z).re ∧ thrIm τ z.re z.im = (if ‖z‖ ≤ τ then 0 else z).im := by
  have e : (z.re * z.re + z.im * z.im - τ * τ ≤ 0) ↔ ‖z‖ ≤ τ := by
    have h1 : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by rw [Complex.sq_norm, Complex.normSq_apply]
    constructor
    · intro h
      have : ‖z‖ ^ 2 ≤ τ ^ 2 := by nlinarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hτ (by norm_num)).1 this
    · intro h
      have : ‖z‖ ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      nlinarith
  unfold thrRe thrIm
  by_cases h : ‖z‖ ≤ τ
  · rw [if_pos (e.2 h), if_pos (e.2 h), if_pos h]; simp
  · rw [if_neg (fun h' => h (e.1 h')), if_neg (fun h' => h (e.1 h')), if_neg h]; simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
variable {n k : ℕ}

lemma CInv.frame {Prm : RParams} {s s' : MState} (h : CInv n k Prm s)
    (hp : ∀ q, q < 300 → s'.core.ptrs q = s.core.ptrs q) (hi : ∀ z, 0 ≤ z → s'.intMem z = s.intMem z)
    (hm1 : s'.core.mem 1 = s.core.mem 1) (hm2 : s'.core.mem 2 = s.core.mem 2)
    (hm3 : s'.core.mem 3 = s.core.mem 3) : CInv n k Prm s' := by
  have p12 : s'.core.ptrs 12 = s.core.ptrs 12 := hp 12 (by norm_num)
  refine ⟨by rw [hp 0 (by norm_num)]; exact h.p0, by rw [hp 10 (by norm_num)]; exact h.p10,
    by rw [hp 11 (by norm_num)]; exact h.p11, by rw [hp 14 (by norm_num)]; exact h.p14,
    by rw [hp 18 (by norm_num)]; exact h.p18, by rw [hp 43 (by norm_num)]; exact h.p43,
    by rw [hp 45 (by norm_num)]; exact h.p45, by rw [hp 46 (by norm_num)]; exact h.p46,
    by rw [hp 47 (by norm_num)]; exact h.p47, ?_, ?_, ?_, by rw [p12]; exact h.p12,
    by rw [hm1]; exact h.m1, by rw [hm2]; exact h.m2, by rw [hm3]; exact h.m3,
    by rw [hi 1 (by norm_num)]; exact h.i1, h.hT, h.K_eq⟩
  · intro x y
    rw [hi _ (by positivity), hi _ (by positivity)]; exact h.tab x y
  · intro j hj i hi'
    rw [p12, hi _ (by have := h.p12; unfold recA; positivity)]; exact h.recs j hj i hi'
  · rw [p12, hi _ (by have := h.p12; omega)]; exact h.cnt
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513
variable {n k : ℕ}
lemma pj_det_f {P : Program} {t : MState} {a x y tg : ℕ} (hf : P[a]? = some (.core (.pjle x y tg)))
    (hc : ¬ t.core.ptrs x ≤ t.core.ptrs y) (hout : t.output = none) :
    DetRun P 1 (setpc t a) (setpc (tick t) (a + 1)) := by
  have hf' : P[(setpc t a).core.pc]? = some (.core (.pjle x y tg)) := by simpa using hf
  have h := DetRun.single hf' trivial (by simpa using hout)
  rwa [pjle_f' hf' hc] at h
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513
variable {n k : ℕ}
lemma UPD13_wf : UPD13.WF := by
  simp [UPD13, updBody13, sq, Stmt2.WF, Plain, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu,
    rdi, skp, p2r]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513
variable {n k : ℕ}
lemma tau_eq (j : ℕ) : (1 / 4 : ℝ) * (1 / 2) ^ j = (1 / 2 ^ j : ℝ) / 4 := by
  rw [one_div_pow]; ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513
variable {n k : ℕ}
lemma card_sup_of (hn : 1 ≤ n) (jr : ℕ) (hv : validD k (Dseq k n jr)) (h2 : (pairOf n k (Dseq k n jr)).2 = 0) :
    (support (pairOf n k (Dseq k n jr)).1).card ≤ k := by
  have hc : (pairSupport (pairOf n k (Dseq k n jr))).card ≤ k := by
    rw [card_pairOf (Dseq_inRange k n hn jr) hv]; exact s_le (Dseq_inRange k n hn jr)
  have : support (0 : Pauli n) = ∅ := by ext i; simp [support]
  unfold pairSupport at hc; rw [h2, this, Finset.union_empty] at hc; exact hc
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513
variable {n k : ℕ}
lemma hamVec_pair (x : HIdx n k → ℂ) (P : Pauli n × Pauli n) (h2 : P.2 = 0) (h1 : P.1 ≠ 0)
    (hc : (support P.1).card ≤ k) : hamVec x P = x ⟨P.1, h1, hc⟩ := by
  unfold hamVec; rw [dif_pos ⟨h2, h1, hc⟩]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513
variable {n k : ℕ}
lemma pair_eta (P : Pauli n × Pauli n) (h2 : P.2 = 0) : ((P.1, 0) : Pauli n × Pauli n) = P := by
  rw [← h2]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
lemma qcoef_eq (nc zc : ℕ → ℂ) (j : ℕ) :
    qcoef nc zc j = nc j - ∑ i ∈ Finset.range j, qcoef nc zc i * zc (j - i) := by
  rw [qcoef, Finset.sum_range (fun i => qcoef nc zc i * zc (j - i))]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
lemma qcoef_unique (nc zc a : ℕ → ℂ) (hz : zc 0 = 1)
    (h : ∀ j, nc j = ∑ i ∈ Finset.range (j + 1), a i * zc (j - i)) : ∀ j, a j = qcoef nc zc j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rw [qcoef_eq, h j, Finset.sum_range_succ, Nat.sub_self, hz, mul_one]
    have : ∑ i ∈ Finset.range j, qcoef nc zc i * zc (j - i) = ∑ i ∈ Finset.range j, a i * zc (j - i) :=
      Finset.sum_congr rfl fun i hi => by rw [ih i (Finset.mem_range.1 hi)]
    rw [this]; ring
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
theorem quot_coef (N Z : ℂ → ℂ) (hN : ContDiff ℂ ⊤ N) (hZ : ContDiff ℂ ⊤ Z) (hZ0 : Z 0 = 1) (j : ℕ) :
    ((j.factorial : ℂ))⁻¹ * iteratedDeriv j (fun w => N w / Z w) 0 =
      qcoef (fun i => ((i.factorial : ℂ))⁻¹ * iteratedDeriv i N 0)
        (fun i => ((i.factorial : ℂ))⁻¹ * iteratedDeriv i Z 0) j := by
  set f : ℂ → ℂ := fun w => N w / Z w with hf
  refine qcoef_unique _ _ (fun i => ((i.factorial : ℂ))⁻¹ * iteratedDeriv i f 0) (by simp [hZ0]) ?_ j
  intro j
  have hev : N =ᶠ[nhds 0] (f * Z) := by
    have hc : ∀ᶠ w in nhds (0 : ℂ), Z w ≠ 0 :=
      hZ.continuous.continuousAt.eventually_ne (by rw [hZ0]; exact one_ne_zero)
    filter_upwards [hc] with w hw
    simp only [hf, Pi.mul_apply]; field_simp
  have hfc : ContDiffAt ℂ (j : WithTop ℕ∞) f 0 := by
    have := (hN.contDiffAt (x := 0)).div (hZ.contDiffAt (x := 0)) (by rw [hZ0]; exact one_ne_zero)
    exact this.of_le le_top
  have hZc : ContDiffAt ℂ (j : WithTop ℕ∞) Z 0 := (hZ.contDiffAt).of_le le_top
  rw [hev.iteratedDeriv_eq, iteratedDeriv_mul hfc hZc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [Nat.cast_choose ℂ hij]
  have h1 : ((i.factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h2 : (((j - i).factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h3 : ((j.factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  field_simp
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma ntr_pauliMatrix (R : Pauli n) : ntr (pauliMatrix R) = if R = 0 then 1 else 0 := by
  have := ntr_pauli_eq' R 0
  rwa [pauliMatrix_zero, mul_one] at this
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ}
lemma ntr_one' : ntr (1 : Op (Qubits n)) = 1 := by
  rw [← pauliMatrix_zero, ntr_pauliMatrix, if_pos rfl]
end LindbladStructLearn.Gibbs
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
lemma prog18_eq (k : ℕ) : prog18 k = M18 k ++ tail18 k := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma M18_len (k : ℕ) : (M18 k).length = aT18 k := by
  unfold M18; rw [List.length_set, List.length_set]; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma tail18_eq (k : ℕ) :
    tail18 k = t1 k ++ t2 k ++ t3 k ++ t4 k ++ t5 ++ t6 k ++ t7 k ++ t8 k ++ t9 k ++ t10 k := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma tail18_placed (k : ℕ) (pre code post : List Instr) (h : tail18 k = pre ++ code ++ post)
    (b : ℕ) (hb : aT18 k + pre.length = b) : Placed (prog18 k) b code := by
  subst hb
  refine placed_mid (M18 k ++ pre) code post ?_ _ ?_
  · rw [prog18_eq, h, List.append_assoc, List.append_assoc, List.append_assoc]
  · rw [List.length_append, M18_len]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma tail18_get (k : ℕ) (pre code post : List Instr) (h : tail18 k = pre ++ code ++ post)
    (i b : ℕ) (hb : aT18 k + pre.length + i = b) (c : Instr) (hc : code[i]? = some c) :
    (prog18 k)[b]? = some c := by
  have hi : i < code.length := (List.getElem?_eq_some_iff.1 hc).1
  have := tail18_placed k pre code post h _ rfl i hi
  rw [← hb, this, hc]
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
lemma m3 (k : ℕ) : (t3 k).length = (PRE18b k).len := Stmt2.comp_length _ _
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
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m6 (k : ℕ) : (t6 k).length = (INIT18 k).len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m7 (k : ℕ) : (t7 k).length = 1 := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m8 (k : ℕ) : (t8 k).length = ROUND18.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma m9 (k : ℕ) : (t9 k).length = UPD13.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma pl_ROUND18 (k : ℕ) : Placed (prog18 k) (aRd18 k) (ROUND18.comp (aRd18 k)) :=
  tail18_placed k (t1 k ++ t2 k ++ t3 k ++ t4 k ++ t5 ++ t6 k ++ t7 k) (t8 k) (t9 k ++ t10 k)
    (by simp only [tail18_eq, List.append_assoc]) _
    (by simp only [List.length_append, m1, m2, m3, m4, m5, m6, m7]; unfold aRd18 aI18 aZ18; omega)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma pl_UPD18 (k : ℕ) : Placed (prog18 k) (aU18 k) (UPD13.comp (aU18 k)) :=
  tail18_placed k (t1 k ++ t2 k ++ t3 k ++ t4 k ++ t5 ++ t6 k ++ t7 k ++ t8 k) (t9 k) (t10 k)
    (by simp only [tail18_eq, List.append_assoc]) _
    (by simp only [List.length_append, m1, m2, m3, m4, m5, m6, m7, m8]; unfold aU18 aRd18 aI18 aZ18; omega)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma pl_UPDj18 (k : ℕ) : (prog18 k)[aU18 k + UPD13.len]? = some (.core (.pjle 310 309 (aF18 k))) ∧
    (prog18 k)[aU18 k + UPD13.len + 1]? = some (.core (.pjle 0 0 (aRd18 k))) ∧
    (prog18 k)[aF18 k]? = some (.halt 12) := by
  have h : tail18 k = (t1 k ++ t2 k ++ t3 k ++ t4 k ++ t5 ++ t6 k ++ t7 k ++ t8 k ++ t9 k) ++ t10 k ++ [] := by
    simp only [tail18_eq, List.append_assoc, List.append_nil]
  have hl : aT18 k + (t1 k ++ t2 k ++ t3 k ++ t4 k ++ t5 ++ t6 k ++ t7 k ++ t8 k ++ t9 k).length =
      aU18 k + UPD13.len := by
    simp only [List.length_append, m1, m2, m3, m4, m5, m6, m7, m8, m9]; unfold aU18 aRd18 aI18 aZ18; omega
  refine ⟨tail18_get k _ (t10 k) _ h 0 _ (by rw [hl, Nat.add_zero]) _ rfl,
    tail18_get k _ (t10 k) _ h 1 _ (by rw [hl]) _ rfl,
    tail18_get k _ (t10 k) _ h 2 _ (by rw [hl]; unfold aF18; omega) _ rfl⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma IDXZ_wf18  : IDXZ.WF := by
  simp only [IDXZ, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma CNTs_wf18  : CNTs.WF := by
  simp only [CNTs, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma FILs_wf18  : FILs.WF := by
  simp only [FILs, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma RECb_wf18 (body : Stmt2) (hbody : body.WF) : (RECb body).WF := by
  simp only [RECb, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, hbody]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma RECS_wf18 (body : Stmt2) (hbody : body.WF) : (RECS body).WF := by
  simp only [RECS, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, RECb_wf18, hbody]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma DEGb_wf18  : DEGb.WF := by
  simp only [DEGb, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma IDX_wf18  : IDX.WF := by
  simp only [IDX, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, IDXZ_wf18, CNTs_wf18, FILs_wf18, RECS_wf18, DEGb_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma MEMb_wf18  : MEMb.WF := by
  simp only [MEMb, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma MEMS_wf18 (a L : ℕ) : (MEMS a L).WF := by
  simp only [MEMS, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, MEMb_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma ENT_wf18  : ENT.WF := by
  simp only [ENT, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, MEMS_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma SITE_wf18  : SITE.WF := by
  simp only [SITE, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, ENT_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma NEWL_wf18  : NEWL.WF := by
  simp only [NEWL, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, SITE_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma GCPb_wf18  : GCPb.WF := by
  simp only [GCPb, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma GCP_wf18 (count : ℕ) : (GCP count).WF := by
  simp only [GCP, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, GCPb_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma SRCH_wf18  : SRCH.WF := by
  simp only [SRCH, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma ASr_wf18  : ASr.WF := by
  simp only [ASr, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, SRCH_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma ASB_wf18  : ASB.WF := by
  simp only [ASB, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, ASr_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma UNIb_wf18  : UNIb.WF := by
  simp only [UNIb, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, ASB_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma UNI_wf18  : UNI.WF := by
  simp only [UNI, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, ASB_wf18, UNIb_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma FIND_wf18  : FIND.WF := by
  simp only [FIND, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma CELL_wf18  : CELL.WF := by
  simp only [CELL, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, FIND_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma ROW_wf18  : ROW.WF := by
  simp only [ROW, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, CELL_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma LTBb_wf18  : LTBb.WF := by
  simp only [LTBb, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, ROW_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma LTB_wf18  : LTB.WF := by
  simp only [LTB, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, ROW_wf18, LTBb_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma MULb_wf18 (d a : ℕ) : (MULb d a).WF := by
  simp only [MULb, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma REG_wf18  : REG.WF := by
  simp only [REG, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, MULb_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma NEG_wf18  : NEG.WF := by
  simp only [NEG, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma CSu_wf18  : CSu.WF := by
  simp only [CSu, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, NEG_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma CSj_wf18  : CSj.WF := by
  simp only [CSj, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, CSu_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma CSi_wf18  : CSi.WF := by
  simp only [CSi, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, CSj_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma CSB_wf18  : CSB.WF := by
  simp only [CSB, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, CSi_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma SGj_wf18  : SGj.WF := by
  simp only [SGj, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma TGSGi_wf18  : TGSGi.WF := by
  simp only [TGSGi, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, SGj_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma TGSGw_wf18  : TGSGw.WF := by
  simp only [TGSGw, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, TGSGi_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma TGSG_wf18  : TGSG.WF := by
  simp only [TGSG, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, TGSGw_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma RU_wf18  : RU.WF := by
  simp only [RU, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma RV_wf18  : RV.WF := by
  simp only [RV, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, RU_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma RT_wf18  : RT.WF := by
  simp only [RT, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, RV_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma RBL.ZRO2_wf18  : RBL.ZRO2.WF := by
  simp only [RBL.ZRO2, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma RBL_wf18  : RBL.WF := by
  simp only [RBL, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, RT_wf18, RBL.ZRO2_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma TTc_wf18  : TTc.WF := by
  simp only [TTc, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma PHS_wf18  : PHS.WF := by
  simp only [PHS, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma ST2_wf18 (f : ℕ) : (ST2 f).WF := by
  simp only [ST2, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma TTv_wf18  : TTv.WF := by
  simp only [TTv, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, TTc_wf18, PHS_wf18, ST2_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma TTB_wf18  : TTB.WF := by
  simp only [TTB, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, TTv_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma CFa_wf18  : CFa.WF := by
  simp only [CFa, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma CFB_wf18  : CFB.WF := by
  simp only [CFB, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, CFa_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma clrA18_wf18  : clrA18.WF := by
  simp only [clrA18, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma TMinit_wf18  : TMinit.WF := by
  simp only [TMinit, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, clrA18_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma momBody_wf18  : momBody.WF := by
  simp only [momBody, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma momLoop_wf18  : momLoop.WF := by
  simp only [momLoop, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, momBody_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma storeMom_wf18  : storeMom.WF := by
  simp only [storeMom, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma updI_wf18  : updI.WF := by
  simp only [updI, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma updV_wf18  : updV.WF := by
  simp only [updV, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, updI_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma updLoop_wf18  : updLoop.WF := by
  simp only [updLoop, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, updV_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma swapK_wf18  : swapK.WF := by
  simp only [swapK, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma fUpd_wf18  : fUpd.WF := by
  simp only [fUpd, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma jBodyT_wf18  : jBodyT.WF := by
  simp only [jBodyT, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, momLoop_wf18, storeMom_wf18, updLoop_wf18, swapK_wf18, fUpd_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma TMmain_wf18  : TMmain.WF := by
  simp only [TMmain, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, jBodyT_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma qInner_wf18  : qInner.WF := by
  simp only [qInner, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma qBody_wf18  : qBody.WF := by
  simp only [qBody, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, qInner_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma TMq_wf18  : TMq.WF := by
  simp only [TMq, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, qBody_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma TM_wf18  : TM.WF := by
  simp only [TM, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, TMinit_wf18, TMmain_wf18, TMq_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma CCa_wf18  : CCa.WF := by
  simp only [CCa, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma TMctx_wf18  : TMctx.WF := by
  simp only [TMctx, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma MOBy_wf18  : MOBy.WF := by
  simp only [MOBy, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, TM_wf18, CCa_wf18, TMctx_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma MOB_wf18  : MOB.WF := by
  simp only [MOB, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, MOBy_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma POWb_wf18  : POWb.WF := by
  simp only [POWb, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma POW_wf18  : POW.WF := by
  simp only [POW, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, POWb_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma INCc_wf18  : INCc.WF := by
  simp only [INCc, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma INCrow_wf18  : INCrow.WF := by
  simp only [INCrow, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, INCc_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma ZROb_wf18  : ZROb.WF := by
  simp only [ZROb, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma BTB_wf18  : BTB.WF := by
  simp only [BTB, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, INCrow_wf18, ZROb_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma POWBTB_wf18  : POWBTB.WF := by
  simp only [POWBTB, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, POW_wf18, BTB_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma LEAF2_wf18  : LEAF2.WF := by
  simp only [LEAF2, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, UNI_wf18, LTB_wf18, REG_wf18, CSB_wf18, TGSG_wf18, RBL_wf18, TTB_wf18, CFB_wf18, MOB_wf18, POWBTB_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma CPYb_wf18  : CPYb.WF := by
  simp only [CPYb, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma LEAFC_wf18  : LEAFC.WF := by
  simp only [LEAFC, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, LEAF2_wf18, CPYb_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma INCEXC_wf18  : INCEXC.WF := by
  simp only [INCEXC, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, NEWL_wf18, GCP_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma STEP_wf18  : STEP.WF := by
  simp only [STEP, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, LEAFC_wf18, INCEXC_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma DFS_wf18  : DFS.WF := by
  simp only [DFS, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, NEWL_wf18, GCP_wf18, STEP_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma POW4_wf18  : POW4.WF := by
  simp only [POW4, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma RDFS_wf18  : RDFS.WF := by
  simp only [RDFS, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, DFS_wf18, POW4_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma RB1R_wf18  : RB1R.WF := by
  simp only [RB1R, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, RDFS_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma RL_wf18  : RL.WF := by
  simp only [RL, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, RB1R_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma CPFb_wf18  : CPFb.WF := by
  simp only [CPFb, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma CPF_wf18  : CPF.WF := by
  simp only [CPF, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, CPFb_wf18]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma LOADP_wf18  : LOADP.WF := by
  simp only [LOADP, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma ROUND18_wf18  : ROUND18.WF := by
  simp only [ROUND18, sq, ps, pcp, pin, pde, pad, psb, ild, ist, rld, rst, rcn, rad, rsu, rmu, rdi, skp, Stmt2.WF, Plain, and_self, and_true, true_and, IDX_wf18, RL_wf18, CPF_wf18, LOADP_wf18]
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
lemma toL_eq_zero {z : ℤ} (h0 : 0 ≤ z) (h3 : z ≤ 3) : toL z = 0 ↔ z = 0 := by
  constructor
  · intro h; have := toL_val h0 h3; rw [h] at this; simp at this; omega
  · intro h; subst h; rfl
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n)
lemma Aop_affine (c0 c1 : ι → ℂ) (w : ℂ) (S : Finset ι) :
    Aop Q (fun i => c0 i + w * c1 i) S = Aop Q c0 S + w • Aop Q c1 S := by
  unfold Aop
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_smul, mul_smul]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n)
lemma Aop_scale (c : ι → ℂ) (w : ℂ) (S : Finset ι) :
    Aop Q (fun i => w * c i) S = w • Aop Q c S := by
  have := Aop_affine Q 0 c w S
  simp only [Pi.zero_apply, zero_add] at this
  rw [this]; unfold Aop; simp
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n)
lemma ntrX_differentiable (X B C : Op (Qubits n)) :
    Differentiable ℂ (fun w : ℂ => ntr (X * NormedSpace.exp (B + w • C))) := by
  let _ : NormedRing (Op (Qubits n)) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Op (Qubits n)) := Matrix.linftyOpNormedAlgebra
  let Lc := LinearMap.toContinuousLinearMap (ntrL X)
  intro w
  have h1 : DifferentiableAt ℂ (fun w : ℂ => B + w • C) w := by fun_prop
  have h2 : DifferentiableAt ℂ NormedSpace.exp (B + w • C) :=
    (NormedSpace.exp_analytic (𝕂 := ℂ) (B + w • C)).differentiableAt
  exact Lc.differentiableAt.comp w (h2.comp w h1)
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n)
lemma Zf_affine_differentiable (c0 c1 : ι → ℂ) (X : Op (Qubits n)) (S : Finset ι) :
    Differentiable ℂ (fun w : ℂ => Zf Q (fun i => c0 i + w * c1 i) X S) := by
  unfold Zf
  simp_rw [Aop_affine]
  exact ntrX_differentiable X _ _
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n)
lemma iteratedDeriv_ntr_exp (X A : Op (Qubits n)) (j : ℕ) :
    iteratedDeriv j (fun w : ℂ => ntr (X * NormedSpace.exp (w • A))) =
      fun w => ntr (X * A ^ j * NormedSpace.exp (w • A)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext w
    let _ : NormedRing (Op (Qubits n)) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℂ (Op (Qubits n)) := Matrix.linftyOpNormedAlgebra
    let Lc := LinearMap.toContinuousLinearMap (ntrL (X * A ^ j))
    have h := (hasDerivAt_exp_smul_const' (𝕂 := ℂ) A w)
    have h2 : HasDerivAt (fun u : ℂ => Lc (NormedSpace.exp (u • A))) (Lc (A * NormedSpace.exp (w • A))) w :=
      Lc.hasFDerivAt.comp_hasDerivAt w h
    have e : (fun w : ℂ => ntr (X * A ^ j * NormedSpace.exp (w • A))) =
        (fun w => Lc (NormedSpace.exp (w • A))) := rfl
    rw [e, h2.deriv]
    show ntr (X * A ^ j * (A * NormedSpace.exp (w • A))) = _
    rw [pow_succ]; simp only [mul_assoc]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (Q : ι → Pauli n)
lemma iteratedDeriv_Zf_scale (c : ι → ℂ) (X : Op (Qubits n)) (S : Finset ι) (j : ℕ) :
    iteratedDeriv j (fun w : ℂ => Zf Q (fun i => w * c i) X S) 0 = ntr (X * Aop Q c S ^ j) := by
  unfold Zf
  simp_rw [Aop_scale]
  rw [iteratedDeriv_ntr_exp]
  simp [NormedSpace.exp_zero]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
lemma Zf_line_contDiff (Q : ι → Pauli n) (z : ι → ℂ) (X : Op (Qubits n)) (S : Finset ι) :
    ContDiff ℂ ⊤ (fun w : ℂ => Zf Q (fun i => w * z i) X S) := by
  have h := Zf_affine_differentiable Q 0 z X S
  simp only [Pi.zero_apply, zero_add] at h
  exact h.contDiff
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
lemma Zf_line_zero (Q : ι → Pauli n) (z : ι → ℂ) (X : Op (Qubits n)) (S : Finset ι) :
    Zf Q (fun i => (0 : ℂ) * z i) X S = ntr X := by
  unfold Zf Aop; simp [NormedSpace.exp_zero]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
lemma acoef_eq (P : Pauli n) (Q : ι → Pauli n) (u : ι → ℂ) (S : Finset ι) (j : ℕ) :
    acoef P Q u S j = qcoef (fun i => ((i.factorial : ℂ))⁻¹ * ntr (pauliMatrix P * Aop Q u S ^ i))
      (fun i => ((i.factorial : ℂ))⁻¹ * ntr (1 * Aop Q u S ^ i)) j := by
  unfold acoef Eline
  rw [quot_coef _ _ (Zf_line_contDiff Q u _ S) (Zf_line_contDiff Q u _ S)
    (by rw [Zf_line_zero, ntr_one'])]
  congr 1
  · funext i; rw [iteratedDeriv_Zf_scale]
  · funext i; rw [iteratedDeriv_Zf_scale]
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
lemma WordRep.cast {i j : ℕ} (h : i = j) {F : Finset ι → ℂ} (hF : WordRep i F) : WordRep j F := by
  subst h; exact hF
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
variable {n l : ℕ} (Qs : Fin l → Pauli n)
lemma letAt_not_mem (im : ℤ → ℤ) (k : ℕ) (q s : ℤ) (hs : s ∉ Mach.B.sitesL im q) : Mach.B.letAt im k q s = 0 := by
  unfold Mach.B.letAt
  have : ∀ (L : List ℤ) (acc : ℤ), (∀ r ∈ L, im (q + 1 + r) ≠ s) →
      L.foldl (fun acc r => if im (q + 1 + r) = s then im (q + 1 + k + r) else acc) acc = acc := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      intro acc h
      rw [List.foldl_cons, if_neg (h a List.mem_cons_self)]
      exact ih acc (fun r hr => h r (List.mem_cons_of_mem _ hr))
  apply this
  intro r hr he
  apply hs
  unfold Mach.B.sitesL
  exact List.mem_map.2 ⟨r, hr, he⟩
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj] (T : Finset V) (root : V)
  (b : ℕ)
variable {adj T root b}
@[simp] lemma toFinset_snoc (l : List V) (f : V) : (l ++ [f]).toFinset = insert f l.toFinset := by
  ext x; simp [or_comm]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
lemma letAt_pos (im : ℤ → ℤ) (k : ℕ) (q s : ℤ)
    (hl : ∀ r : ℤ, 0 ≤ r → r < im q → 1 ≤ im (q + 1 + k + r) ∧ im (q + 1 + k + r) ≤ 3)
    (hs : s ∈ Mach.B.sitesL im q) : 1 ≤ Mach.B.letAt im k q s ∧ Mach.B.letAt im k q s ≤ 3 := by
  unfold Mach.B.sitesL at hs
  obtain ⟨r0, hr0, he0⟩ := List.mem_map.1 hs
  unfold Mach.B.letAt
  have key : ∀ (L : List ℤ) (acc : ℤ), (∀ r ∈ L, 0 ≤ r ∧ r < im q) →
      ((1 ≤ acc ∧ acc ≤ 3) ∨ ∃ r ∈ L, im (q + 1 + r) = s) →
      1 ≤ L.foldl (fun acc r => if im (q + 1 + r) = s then im (q + 1 + k + r) else acc) acc ∧
      L.foldl (fun acc r => if im (q + 1 + r) = s then im (q + 1 + k + r) else acc) acc ≤ 3 := by
    intro L
    induction L with
    | nil =>
      intro acc _ h
      rcases h with h | ⟨r, hr, _⟩
      · exact h
      · simp at hr
    | cons a L ih =>
      intro acc hL h
      rw [List.foldl_cons]
      have ha := hl a (hL a List.mem_cons_self).1 (hL a List.mem_cons_self).2
      refine ih _ (fun r hr => hL r (List.mem_cons_of_mem _ hr)) ?_
      split_ifs with hae
      · exact Or.inl ha
      · rcases h with h | ⟨r, hr, hre⟩
        · exact Or.inl h
        · rcases List.mem_cons.1 hr with rfl | hr
          · exact absurd hre hae
          · exact Or.inr ⟨r, hr, hre⟩
  refine key _ 0 (fun r hr => ?_) (Or.inr ⟨r0, hr0, he0⟩)
  simp at hr
  obtain ⟨a, ha, rfl⟩ := hr
  omega
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
  LindbladStructLearn.Supplement.H513
lemma support_recP {n : ℕ} (im : ℤ → ℤ) (k : ℕ) (q : ℤ)
    (hl : ∀ r : ℤ, 0 ≤ r → r < im q → 1 ≤ im (q + 1 + k + r) ∧ im (q + 1 + k + r) ≤ 3) :
    support (recP (n := n) im k q) =
      Finset.univ.filter (fun s : Fin n => ((s : ℕ) : ℤ) ∈ Mach.B.sitesL im q) := by
  ext s
  simp only [support, Finset.mem_filter, Finset.mem_univ, true_and]
  change toL (Mach.B.letAt im k q ((s : ℕ) : ℤ)) ≠ 0 ↔ _
  by_cases hs : ((s : ℕ) : ℤ) ∈ Mach.B.sitesL im q
  · have := letAt_pos im k q _ hl hs
    simp only [hs, iff_true]
    intro h; rw [toL_eq_zero (by omega) this.2] at h; omega
  · simp only [hs, iff_false, not_not]
    rw [letAt_not_mem im k q _ hs]; rfl
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn
lemma Tm_image {n : ℕ} {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι'] (P : Pauli n)
    (Q : ι → Pauli n) (u : ι → ℂ) (Q' : ι' → Pauli n) (u' : ι' → ℂ) (m : ℕ) (S : Finset ι)
    (e : ι → ι') (he : Set.InjOn e S) (hQ : ∀ i ∈ S, Q' (e i) = Q i) (hu : ∀ i ∈ S, u' (e i) = u i) :
    Tm P Q' u' m (S.image e) = Tm P Q u m S := by
  have hA : Aop Q' u' (S.image e) = Aop Q u S := by
    unfold Aop; rw [Finset.sum_image (fun a ha b hb h => he ha hb h)]
    exact Finset.sum_congr rfl fun i hi => by rw [hQ i hi, hu i hi]
  unfold Tm
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [acoef_eq, acoef_eq, hA]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec
lemma foldl_fstep_at (im : ℤ → ℤ) (k : ℕ) (q s : ℤ) (r0 M : ℕ) (hs : im (q + 1 + r0) = s)
    (hu : ∀ r : ℕ, r < M → im (q + 1 + r) = s → r = r0) :
    ∀ N : ℕ, N ≤ M → r0 < N → (List.range N).foldl (fstep im k q s) 0 = im (q + 1 + k + r0) := by
  intro N
  induction N with
  | zero => intro _ h; omega
  | succ N ih =>
    intro hM h
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    unfold fstep
    by_cases hN : N = r0
    · subst hN; rw [if_pos hs]
    · rw [if_neg (fun h' => hN (hu N (by omega) h'))]
      exact ih (by omega) (by omega)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec
lemma letAt_at (im : ℤ → ℤ) (k : ℕ) (q s : ℤ) (r0 : ℕ) (hr0 : (r0 : ℤ) < im q) (hs : im (q + 1 + r0) = s)
    (hu : ∀ r : ℕ, (r : ℤ) < im q → im (q + 1 + r) = s → r = r0) :
    letAt im k q s = im (q + 1 + k + r0) := by
  rw [letAt_eq]
  exact foldl_fstep_at im k q s r0 (im q).toNat hs (fun r hr h => hu r (by omega) h) _ le_rfl (by omega)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec
variable {n k : ℕ}
lemma recP_valid (hn : 1 ≤ n) (im : ℤ → ℤ) (p : ℤ) (h : RecMem n k im p) (jr : ℕ) (hjr : jr < Kc k n)
    (hv : validD k (Dseq k n jr)) :
    Gibbs.recP (n := n) im k (recA k p jr) = (pairOf n k (Dseq k n jr)).1 := by
  set D := Dseq k n jr with hDdef
  set q := recA k p jr with hq
  have hc : ∀ i ≤ 3 * k, im (q + i) = D i := fun i hi => rec_cells im p h jr hjr hv i hi
  have hD := Dseq_inRange k n hn jr
  have hs := s_le hD
  have h0 : im q = D 0 := by have := hc 0 (by omega); simpa using this
  have hsite : ∀ r : ℕ, r < D 0 → im (q + 1 + r) = D (1 + r) := fun r hr => by
    have := hc (1 + r) (by have := lt_of_lt_of_le hr hs; omega); rw [← this]; push_cast; ring_nf
  have hlet : ∀ r : ℕ, r < D 0 → im (q + 1 + k + r) = D (1 + k + r) := fun r hr => by
    have := hc (1 + k + r) (by have := lt_of_lt_of_le hr hs; omega); rw [← this]; push_cast; ring_nf
  funext s
  show Gibbs.toL (letAt im k q ((s : ℕ) : ℤ)) = _
  by_cases hex : ∃ r, r < D 0 ∧ D (1 + r) = (s : ℕ)
  · obtain ⟨r, hr, hre⟩ := hex
    have e1 : letAt im k q ((s : ℕ) : ℤ) = im (q + 1 + k + r) := by
      refine letAt_at im k q _ r (by rw [h0]; exact_mod_cast hr) (by rw [hsite r hr, hre]) ?_
      intro r' hr' he
      have hr'' : r' < D 0 := by rw [h0] at hr'; exact_mod_cast hr'
      rw [hsite r' hr''] at he
      exact site_inj hv hs hr'' hr (by rw [(by exact_mod_cast he : D (1 + r') = (s : ℕ)), hre])
    rw [e1, hlet r hr, (pairOf_site hD hv r hr s hre.symm).1]
    apply Fin.ext; (try simp [Gibbs.toL, L1]) <;> rfl
  · have hns : ((s : ℕ) : ℤ) ∉ sitesL im q := by
      intro hm
      unfold sitesL at hm
      obtain ⟨r, hr, hre⟩ := List.mem_map.1 hm
      have hr2 : ∃ r' : ℕ, (r' : ℤ) < im q ∧ r = (r' : ℤ) := by simpa using hr
      obtain ⟨r', hr', rfl⟩ := hr2
      rw [h0] at hr'
      have hr' : r' < D 0 := by exact_mod_cast hr'
      rw [hsite r' hr'] at hre
      exact hex ⟨r', hr', by exact_mod_cast hre⟩
    rw [Gibbs.letAt_not_mem im k q _ hns, (pairOf_off s (fun r hr he => hex ⟨r, hr, he⟩)).1]
    rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513 LindbladStructLearn.Gibbs
variable {n k : ℕ}
lemma jrQ_spec (hn : 1 ≤ n) (Q : HIdx n k) : jrQ hn Q < Kc k n ∧ validD k (Dseq k n (jrQ hn Q)) ∧
    pairOf n k (Dseq k n (jrQ hn Q)) = (Q.1, 0) :=
  Classical.choose_spec (rec_complete hn (HtoI Q))
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513 LindbladStructLearn.Gibbs
variable {n k : ℕ}
lemma jrQ_inj (hn : 1 ≤ n) {Q Q' : HIdx n k} (h : jrQ hn Q = jrQ hn Q') : Q = Q' := by
  have h1 := (jrQ_spec hn Q).2.2
  have h2 := (jrQ_spec hn Q').2.2
  rw [h] at h1; rw [h1] at h2
  exact Subtype.ext (congrArg Prod.fst h2)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513 LindbladStructLearn.Gibbs
variable {n k : ℕ}
lemma vR_jrQ (hn : 1 ≤ n) (x : HIdx n k → ℂ) (Q : HIdx n k) : vR x (jrQ hn Q) = 2 * x Q := by
  obtain ⟨-, hv, hp⟩ := jrQ_spec hn Q
  unfold vR hv2
  rw [if_pos hv, hp, hamVec_pair x _ rfl Q.2.1 Q.2.2]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513 LindbladStructLearn.Gibbs
variable {n k : ℕ}
lemma vR_ne_iff (hn : 1 ≤ n) (x : HIdx n k → ℂ) (jr : ℕ) (hjr : jr < Kc k n) :
    vR x jr ≠ 0 ↔ ∃ Q, x Q ≠ 0 ∧ jrQ hn Q = jr := by
  constructor
  · intro h
    unfold vR at h
    split_ifs at h with hv
    · unfold hv2 hamVec at h
      split_ifs at h with hP
      · refine ⟨⟨_, hP.2⟩, fun h0 => h (by rw [h0, mul_zero]), ?_⟩
        obtain ⟨hj, hv', hp'⟩ := jrQ_spec hn (⟨_, hP.2⟩ : HIdx n k)
        refine rec_unique hn _ _ hj hjr hv' hv ?_
        rw [hp']; exact pair_eta _ hP.1
      · simp at h
    · exact absurd rfl h
  · rintro ⟨Q, hQ, rfl⟩
    rw [vR_jrQ]; exact mul_ne_zero two_ne_zero hQ
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513 LindbladStructLearn.Gibbs
variable {n k : ℕ}
lemma sq_le_zero_iff (a b : ℝ) : a * a + b * b ≤ 0 ↔ (a = 0 ∧ b = 0) := by
  constructor
  · intro h; constructor <;> nlinarith [mul_self_nonneg a, mul_self_nonneg b]
  · rintro ⟨rfl, rfl⟩; simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513 LindbladStructLearn.Gibbs
variable {n k : ℕ}
lemma actR_iff (hn : 1 ≤ n) (mem : ℤ → ℝ) (p : ℤ) (x : HIdx n k → ℂ) (hval : ValCells k mem p (Kc k n) x)
    (jr : ℕ) (hjr : jr < Kc k n) : actR k mem p jr ↔ ∃ Q, x Q ≠ 0 ∧ jrQ hn Q = jr := by
  rw [← vR_ne_iff hn x jr hjr]
  unfold actR
  rw [(hval jr hjr).1, (hval jr hjr).2, sq_le_zero_iff, Ne, Complex.ext_iff]
  simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513 LindbladStructLearn.Gibbs
variable {n k : ℕ}
lemma actL_eq (hn : 1 ≤ n) (mem : ℤ → ℝ) (p : ℤ) (x : HIdx n k → ℂ) (hval : ValCells k mem p (Kc k n) x) :
    (actL k (Kc k n) mem p).toFinset =
      (Finset.univ.filter (fun Q => x Q ≠ 0)).image (fun Q => recA k p (jrQ hn Q)) := by
  ext a
  simp only [actL, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq,
    Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨jr, ⟨hjr, hact⟩, rfl⟩
    obtain ⟨Q, hQ, rfl⟩ := (actR_iff hn mem p x hval jr hjr).1 hact
    exact ⟨Q, hQ, rfl⟩
  · rintro ⟨Q, hQ, rfl⟩
    have hj := (jrQ_spec hn Q).1
    exact ⟨jrQ hn Q, ⟨hj, (actR_iff hn mem p x hval _ hj).2 ⟨Q, hQ, rfl⟩⟩, rfl⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513 LindbladStructLearn.Gibbs
variable {n k : ℕ}
lemma recA_inj1 (k : ℕ) (p : ℤ) {i j : ℕ} (h : recA k p i = recA k p j) : i = j := by
  unfold recA at h
  have : ((i : ℤ) - j) * (3 * k + 3) = 0 := by linarith
  rcases mul_eq_zero.1 this with h1 | h1
  · omega
  · omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513 LindbladStructLearn.Gibbs
variable {n k : ℕ}
lemma zF_jrQ (hn : 1 ≤ n) (mem : ℤ → ℝ) (p : ℤ) (x : HIdx n k → ℂ) (hval : ValCells k mem p (Kc k n) x)
    (β : ℝ) (Q : HIdx n k) : zF mem k (β / 2) (recA k p (jrQ hn Q)) = zc β x Q := by
  obtain ⟨h1, h2⟩ := hval _ (jrQ_spec hn Q).1
  unfold zF cpx zc
  rw [h1, h2, vR_jrQ]
  apply Complex.ext <;> simp <;> ring
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513 LindbladStructLearn.Gibbs
variable {n k : ℕ}
lemma recP_jrQ (hn : 1 ≤ n) (im : ℤ → ℤ) (p : ℤ) (hrec : RecMem n k im p) (Q : HIdx n k) :
    Gibbs.recP (n := n) im k (recA k p (jrQ hn Q)) = Q.1 := by
  obtain ⟨hj, hv, hp⟩ := jrQ_spec hn Q
  rw [recP_valid hn im p hrec _ hj hv, hp]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513 LindbladStructLearn.Gibbs
variable {n k : ℕ}
lemma size_jrQ (hn : 1 ≤ n) (im : ℤ → ℤ) (p : ℤ) (hrec : RecMem n k im p) (Q : HIdx n k) :
    im (recA k p (jrQ hn Q)) = ((support Q.1).card : ℤ) := by
  obtain ⟨hj, hv, hp⟩ := jrQ_spec hn Q
  have h0 := rec_cells im p hrec _ hj hv 0 (by omega)
  simp only [Nat.cast_zero, add_zero] at h0
  rw [h0, ← card_pairOf (Dseq_inRange k n hn _) hv, hp]
  simp [pairSupport, support_zero']
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513 LindbladStructLearn.Gibbs
variable {n k : ℕ}
theorem FhR_jrQ (hn : 1 ≤ n) (im : ℤ → ℤ) (mem : ℤ → ℝ) (p : ℤ) (hrec : RecMem n k im p)
    (x : HIdx n k → ℂ) (hval : ValCells k mem p (Kc k n) x) (m : ℕ) (β : ℝ) (j : ℕ) (Q : HIdx n k) :
    FhR n k (Kc k n) m im mem p β (jrQ hn Q) = Fh18 β m (yR hn mem p) j x Q := by
  unfold FhR Fh18 yR
  rw [recP_jrQ hn im p hrec Q, actL_eq hn mem p x hval, size_jrQ hn im p hrec Q, Int.toNat_natCast]
  have key := Gibbs.Tm_image (n := n) Q.1 Qh (zc β x) (Gibbs.recP (n := n) im k) (zF mem k (β / 2)) m
    (Finset.univ.filter (fun Q : HIdx n k => x Q ≠ 0)) (fun Q => recA k p (jrQ hn Q))
    (fun a _ b _ h => jrQ_inj hn (recA_inj1 k p h))
    (fun Q' _ => by rw [recP_jrQ hn im p hrec Q']; rfl)
    (fun Q' _ => zF_jrQ hn mem p x hval β Q')
  rw [key]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513 LindbladStructLearn.Gibbs
variable {n k : ℕ}
lemma site_jrQ (hn : 1 ≤ n) (im : ℤ → ℤ) (p : ℤ) (hrec : RecMem n k im p) (Q : HIdx n k) (i : Fin n) :
    i ∈ support Q.1 ↔ ((i : ℕ) : ℤ) ∈ sitesL im (recA k p (jrQ hn Q)) := by
  obtain ⟨hj, hv, hp⟩ := jrQ_spec hn Q
  have hD := Dseq_inRange k n hn (jrQ hn Q)
  have hs := s_le hD
  set D := Dseq k n (jrQ hn Q)
  have hc : ∀ i ≤ 3 * k, im (recA k p (jrQ hn Q) + i) = D i := fun i hi => rec_cells im p hrec _ hj hv i hi
  have h0 : im (recA k p (jrQ hn Q)) = D 0 := by have := hc 0 (by omega); simpa using this
  have h2 : ∀ r < D 0, D (1 + 2 * k + r) = 0 := (pairOf_snd_zero hD hv).1 (by rw [hp])
  have hl : ∀ r : ℤ, 0 ≤ r → r < im (recA k p (jrQ hn Q)) →
      1 ≤ im (recA k p (jrQ hn Q) + 1 + k + r) ∧ im (recA k p (jrQ hn Q) + 1 + k + r) ≤ 3 := by
    intro r hr0 hr
    obtain ⟨r', rfl⟩ : ∃ r' : ℕ, r = r' := ⟨r.toNat, by omega⟩
    rw [h0] at hr
    have hr' : r' < D 0 := by exact_mod_cast hr
    have e := hc (1 + k + r') (by omega)
    rw [show recA k p (jrQ hn Q) + ((1 + k + r' : ℕ) : ℤ) = recA k p (jrQ hn Q) + 1 + k + r' by push_cast; ring] at e
    rw [e]
    have hne : D (1 + k + r') ≠ 0 := fun h => ((hv r' (by omega)).2 hr').1 ⟨h, h2 r' hr'⟩
    have hlt := l1_lt hD r' (by omega)
    constructor <;> omega
  have := support_recP (n := n) im k (recA k p (jrQ hn Q)) hl
  rw [recP_jrQ hn im p hrec Q] at this
  rw [this]; simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513 LindbladStructLearn.Gibbs
variable {n k : ℕ}
lemma length_filter_range18 (K : ℕ) (f : ℕ → Prop) [DecidablePred f] :
    ((List.range K).filter (fun j => decide (f j))).length = ((Finset.range K).filter f).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _), List.toFinset_filter, List.toFinset_range]
  simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513 LindbladStructLearn.Gibbs
variable {n k : ℕ}
theorem cntA_eq (hn : 1 ≤ n) (im : ℤ → ℤ) (mem : ℤ → ℝ) (p : ℤ) (hrec : RecMem n k im p)
    (x : HIdx n k → ℂ) (hval : ValCells k mem p (Kc k n) x) (i : Fin n) :
    cntA k (Kc k n) im mem p ((i : ℕ) : ℤ) =
      ((Finset.univ.filter (fun Q : HIdx n k => x Q ≠ 0)).filter (fun Q => i ∈ support Q.1)).card := by
  unfold cntA
  rw [length_filter_range18]
  symm
  refine Finset.card_bij (fun Q _ => jrQ hn Q) ?_ ?_ ?_
  · intro Q hQ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hQ ⊢
    have hj := (jrQ_spec hn Q).1
    exact ⟨hj, (actR_iff hn mem p x hval _ hj).2 ⟨Q, hQ.1, rfl⟩, (site_jrQ hn im p hrec Q i).1 hQ.2⟩
  · intro a _ b _ h; exact jrQ_inj hn h
  · intro jr hjr
    simp only [Finset.mem_filter, Finset.mem_range] at hjr
    obtain ⟨Q, hQ, rfl⟩ := (actR_iff hn mem p x hval jr hjr.1).1 hjr.2.1
    refine ⟨Q, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hQ, (site_jrQ hn im p hrec Q i).2 hjr.2.2⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513 LindbladStructLearn.Gibbs
variable {n k : ℕ}
theorem degOK_iff (hn : 1 ≤ n) (d : ℕ) (im : ℤ → ℤ) (mem : ℤ → ℝ) (p : ℤ) (hrec : RecMem n k im p)
    (x : HIdx n k → ℂ) (hval : ValCells k mem p (Kc k n) x) :
    degOK n k (Kc k n) d im mem p ↔ degOK18 d x := by
  unfold degOK degOK18
  constructor
  · intro h i
    rw [← cntA_eq hn im mem p hrec x hval i]
    exact h _ (by omega) (by exact_mod_cast i.2)
  · intro h z hz0 hzn
    obtain ⟨i, rfl⟩ : ∃ i : Fin n, ((i : ℕ) : ℤ) = z := ⟨⟨z.toNat, by omega⟩, by simp; omega⟩
    rw [cntA_eq hn im mem p hrec x hval i]
    exact h i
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
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
lemma ham_cases (hn : 1 ≤ n) (jr : ℕ) (hjr : jr < Kc k n) :
    (∃ Q : HIdx n k, jrQ hn Q = jr) ∨ (fR n k jr = 0 ∧ ∀ x : HIdx n k → ℂ, bR x jr = 0 ∧ vR x jr = 0) := by
  by_cases h : validD k (Dseq k n jr) ∧ (pairOf n k (Dseq k n jr)).2 = 0 ∧ (pairOf n k (Dseq k n jr)).1 ≠ 0
  · left
    have hc := card_sup_of hn jr h.1 h.2.1
    refine ⟨⟨_, h.2.2, hc⟩, ?_⟩
    obtain ⟨hj, hv, hp⟩ := jrQ_spec hn (⟨_, h.2.2, hc⟩ : HIdx n k)
    exact rec_unique hn _ _ hj hjr hv h.1 (by rw [hp]; exact pair_eta _ h.2.1)
  · right
    refine ⟨by unfold fR; rw [if_neg h], fun x => ?_⟩
    unfold bR vR hv2
    by_cases hv : validD k (Dseq k n jr)
    · have h0 : hamVec x (pairOf n k (Dseq k n jr)) = 0 :=
        hamVec_eq_zero_of (fun h' => h ⟨hv, h'.1, h'.2.1⟩)
      rw [if_pos hv, if_pos hv, h0]; simp
    · rw [if_neg hv, if_neg hv]; exact ⟨rfl, rfl⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
lemma fR_jrQ (hn : 1 ≤ n) (Q : HIdx n k) : fR n k (jrQ hn Q) = 2 := by
  obtain ⟨-, hv, hp⟩ := jrQ_spec hn Q
  unfold fR; rw [if_pos ⟨hv, by rw [hp], by rw [hp]; exact Q.2.1⟩]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
lemma bR_jrQ (hn : 1 ≤ n) (x : HIdx n k → ℂ) (Q : HIdx n k) : bR x (jrQ hn Q) = x Q := by
  obtain ⟨-, hv, hp⟩ := jrQ_spec hn Q
  unfold bR; rw [if_pos hv, hp, hamVec_pair x _ rfl Q.2.1 Q.2.2]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
lemma setpc_self (s : MState) (a : ℕ) (h : s.core.pc = a) : setpc s a = s := by
  obtain ⟨⟨pc, r, p, m⟩, i, o, d, w⟩ := s
  simp only at h; subst h; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
lemma ROUNDp_ge : ∀ q ∈ ROUNDp, 300 ≤ q := by
  intro q hq
  simp only [ROUNDp, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_insert,
    Finset.mem_singleton] at hq
  rcases hq with ((h | ⟨a, _, rfl⟩) | h) | ⟨a, _, rfl⟩
  · have := DFSp_rng18 q h; omega
  · omega
  · omega
  · omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
lemma recWF18_of (hn : 1 ≤ n) (im : ℤ → ℤ) (p : ℤ) (hrec : RecMem n k im p) (Q : HIdx n k) :
    RecWF18 n k im (recA k p (jrQ hn Q)) := by
  obtain ⟨hj, hv, hp⟩ := jrQ_spec hn Q
  have hD := Dseq_inRange k n hn (jrQ hn Q)
  have hs := s_le hD
  set D := Dseq k n (jrQ hn Q)
  have hc : ∀ i ≤ 3 * k, im (recA k p (jrQ hn Q) + i) = D i := fun i hi => rec_cells im p hrec _ hj hv i hi
  have h0 : im (recA k p (jrQ hn Q)) = D 0 := by have := hc 0 (by omega); simpa using this
  have h2 : ∀ r < D 0, D (1 + 2 * k + r) = 0 := (pairOf_snd_zero hD hv).1 (by rw [hp])
  refine ⟨by omega, by omega, fun r hr0 hr => ?_, fun r hr0 hr => ?_⟩
  · obtain ⟨r', rfl⟩ : ∃ r' : ℕ, r = r' := ⟨r.toNat, by omega⟩
    rw [h0] at hr
    have hr' : r' < D 0 := by exact_mod_cast hr
    have e1 := hc (1 + r') (by omega)
    have e2 := hc (1 + k + r') (by omega)
    rw [show recA k p (jrQ hn Q) + ((1 + r' : ℕ) : ℤ) = recA k p (jrQ hn Q) + 1 + r' by push_cast; ring] at e1
    rw [show recA k p (jrQ hn Q) + ((1 + k + r' : ℕ) : ℤ) = recA k p (jrQ hn Q) + 1 + k + r' by push_cast; ring] at e2
    rw [e1, e2]
    have hne : D (1 + k + r') ≠ 0 := fun h => ((hv r' (by omega)).2 hr').1 ⟨h, h2 r' hr'⟩
    have hlt := l1_lt hD r' (by omega)
    have hsl := site_lt hD r' (by omega)
    refine ⟨by omega, by exact_mod_cast hsl, by omega, by omega⟩
  · obtain ⟨r', rfl⟩ : ∃ r' : ℕ, r = r' := ⟨r.toNat, by omega⟩
    rw [h0] at hr
    have hr' : r' + 1 < D 0 := by exact_mod_cast hr
    have e1 := hc (1 + r') (by omega)
    have e2 := hc (1 + (r' + 1)) (by omega)
    rw [show recA k p (jrQ hn Q) + ((1 + r' : ℕ) : ℤ) = recA k p (jrQ hn Q) + 1 + r' by push_cast; ring] at e1
    rw [show recA k p (jrQ hn Q) + ((1 + (r' + 1) : ℕ) : ℤ) = recA k p (jrQ hn Q) + 1 + ((r' : ℤ) + 1) by
      push_cast; ring] at e2
    rw [e1, e2]
    have := ((hv r' (by omega)).2 (by omega)).2 hr'
    exact_mod_cast this
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
lemma ROUND18_wf : ROUND18.WF := ROUND18_wf18
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
lemma recA_le_K (k : ℕ) (p : ℤ) (j K : ℕ) (h : j < K) : recA k p j + 3 * k + 3 ≤ recA k p K := by
  unfold recA
  have : (j : ℤ) + 1 ≤ K := by exact_mod_cast h
  nlinarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
lemma CInv.frame' {Prm : RParams} {s s' : MState} (h : CInv n k Prm s)
    (hp : ∀ q, q < 300 → s'.core.ptrs q = s.core.ptrs q)
    (hi : ∀ z, 0 ≤ z → z < recA k (s.core.ptrs 12) (Kc k n) → s'.intMem z = s.intMem z)
    (hm1 : s'.core.mem 1 = s.core.mem 1) (hm2 : s'.core.mem 2 = s.core.mem 2)
    (hm3 : s'.core.mem 3 = s.core.mem 3) : CInv n k Prm s' := by
  have p12 : s'.core.ptrs 12 = s.core.ptrs 12 := hp 12 (by norm_num)
  have hpp := h.p12
  have hpl := p_lt_recA (k := k) (s.core.ptrs 12) 0
  have hl : recA k (s.core.ptrs 12) 0 ≤ recA k (s.core.ptrs 12) (Kc k n) := by
    unfold recA; push_cast; nlinarith [(Nat.cast_nonneg (Kc k n) : (0 : ℤ) ≤ Kc k n)]
  refine ⟨by rw [hp 0 (by norm_num)]; exact h.p0, by rw [hp 10 (by norm_num)]; exact h.p10,
    by rw [hp 11 (by norm_num)]; exact h.p11, by rw [hp 14 (by norm_num)]; exact h.p14,
    by rw [hp 18 (by norm_num)]; exact h.p18, by rw [hp 43 (by norm_num)]; exact h.p43,
    by rw [hp 45 (by norm_num)]; exact h.p45, by rw [hp 46 (by norm_num)]; exact h.p46,
    by rw [hp 47 (by norm_num)]; exact h.p47, ?_, ?_, ?_, by rw [p12]; exact h.p12,
    by rw [hm1]; exact h.m1, by rw [hm2]; exact h.m2, by rw [hm3]; exact h.m3,
    by rw [hi 1 (by norm_num) (by omega)]; exact h.i1, h.hT, h.K_eq⟩
  · intro x y
    have hx := x.2; have hy := y.2
    rw [hi _ (by positivity) (by omega), hi _ (by positivity) (by omega)]; exact h.tab x y
  · intro j hj i hi'
    have := recA_le_K k (s.core.ptrs 12) j _ hj
    have := p_lt_recA (k := k) (s.core.ptrs 12) j
    rw [p12, hi _ (by omega) (by omega)]; exact h.recs j hj i hi'
  · rw [p12, hi _ (by omega) (by omega)]; exact h.cnt
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
lemma RLay.frame {K d m : ℕ} {β : ℝ} {s s' : MState} (h : RLay n k K d m β s)
    (hp : ∀ q, q < 300 → s'.core.ptrs q = s.core.ptrs q)
    (hi : ∀ z, -14 ≤ z → z ≤ -2 → s'.intMem z = s.intMem z)
    (ht : ∀ z, 0 ≤ z → z < 36 → s'.intMem z = s.intMem z)
    (hm : ∀ z, 4 ≤ z → z ≤ 6 → s'.core.mem z = s.core.mem z) : RLay n k K d m β s' := by
  have p12 : s'.core.ptrs 12 = s.core.ptrs 12 := hp 12 (by norm_num)
  refine ⟨by rw [hp 0 (by norm_num)]; exact h.p0, by rw [hp 10 (by norm_num)]; exact h.p10,
    by rw [hp 11 (by norm_num)]; exact h.p11, by rw [hp 14 (by norm_num)]; exact h.p14,
    by rw [hp 18 (by norm_num)]; exact h.p18, by rw [hp 45 (by norm_num)]; exact h.p45,
    by rw [hp 46 (by norm_num)]; exact h.p46, by rw [hp 47 (by norm_num)]; exact h.p47,
    by rw [p12]; exact h.p12, ?_, h.hm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by rw [hm 4 (by norm_num) (by norm_num)]; exact h.m4, by rw [hm 5 (by norm_num) (by norm_num)]; exact h.m5,
    by rw [hm 6 (by norm_num) (by norm_num)]; exact h.m6⟩
  · intro x y
    have hx := x.2; have hy := y.2
    rw [ht _ (by positivity) (by omega), ht _ (by positivity) (by omega)]; exact h.tab x y
  all_goals simp only [hi (-2) (by norm_num) (by norm_num), hi (-3) (by norm_num) (by norm_num), hi (-4) (by norm_num) (by norm_num), hi (-5) (by norm_num) (by norm_num), hi (-6) (by norm_num) (by norm_num), hi (-7) (by norm_num) (by norm_num), hi (-8) (by norm_num) (by norm_num), hi (-9) (by norm_num) (by norm_num), hi (-10) (by norm_num) (by norm_num), hi (-11) (by norm_num) (by norm_num), hi (-12) (by norm_num) (by norm_num), hi (-13) (by norm_num) (by norm_num), hi (-14) (by norm_num) (by norm_num), p12]
  exacts [h.c2, h.c3, h.c4, h.c5, h.c6, h.c7, h.c8, h.c9, h.c10, h.c11, h.c12, h.c13, h.c14]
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
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
lemma thr_zero (τ : ℝ) : thrRe τ 0 0 = 0 ∧ thrIm τ 0 0 = 0 := by
  unfold thrRe thrIm; constructor <;> split_ifs <;> rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
variable {n k : ℕ}
theorem round18_step (hn : 1 ≤ n) (hk : 1 ≤ k) (Prm : RParams) (d m : ℕ) (β : ℝ) (yh : HIdx n k → ℂ)
    (D0 : List ℝ) (T : ℕ) (hT : Prm.T = T) (j : ℕ) (hj : j < T) (x : HIdx n k → ℂ) (V : MState)
    (hD : DInv18 hn Prm d m β yh D0 j x V) (x' : HIdx n k → ℂ)
    (hx' : x' = roundVec ((1 / 2 ^ j : ℝ) / 4) (x - Fhg d β m yh j x)) :
    ∃ c u, DetRun (prog18 k) c V u ∧ c ≤ ROUNDcost n k (Kc k n) d m + updCost (Kc k n) + 2 ∧
      ((j + 1 < T ∧ DInv18 hn Prm d m β yh D0 (j + 1) x' u) ∨
       (j + 1 = T ∧ u.core.pc = aF18 k ∧ u.output = none ∧ u.durations = D0 ∧
        ∀ Q : HIdx n k, decode n k (haltSt u 12) (Q.1, 0) = x' Q)) := by
  set p := V.core.ptrs 12 with hp
  set K := Kc k n with hK
  have hp36 : 36 ≤ p := hD.C.p12
  have hrA : ∀ jr : ℕ, 36 < recA k p jr := recA_gt36 k p hp36
  have hbk : ∀ jr : ℕ, bkA jr ≤ -2 := fun jr => by unfold bkA; omega
  have hL := hD.L
  have hnd : (0 : ℤ) ≤ (n : ℤ) * d := by positivity
  have hkd : (0 : ℤ) ≤ (k : ℤ) * d := by positivity
  have hi2 : V.intMem (-2) = recA k p K := hL.c2
  have hi14 : recA k p K ≤ V.intMem (-14) := by
    rw [hL.c14, hL.c8, hL.c7, hL.c4, hL.c3, hL.c2]; push_cast; nlinarith
  
  have hwf : ∀ jr < K, facR V.core.mem jr ≠ 0 → RecWF18 n k V.intMem (recA k p jr) := by
    intro jr hjr hf
    have e : facR V.core.mem jr = fR n k jr := hD.fac jr hjr
    rcases ham_cases hn jr hjr with ⟨Q, rfl⟩ | ⟨h0, -⟩
    · exact recWF18_of hn _ p hD.C.recs Q
    · exact absurd (e.trans h0) hf
  have hact : ∀ jr < K, actR k V.core.mem p jr → facR V.core.mem jr ≠ 0 := by
    intro jr hjr ha
    obtain ⟨Q, -, rfl⟩ := (actR_iff hn _ p x hD.val jr hjr).1 ha
    have e : facR V.core.mem (jrQ hn Q) = fR n k (jrQ hn Q) := hD.fac _ hjr
    rw [e, fR_jrQ]; norm_num
  have hrun := ROUND18_run V n k K d m β hL hwf hact
  obtain ⟨u1, m1, d1, hm1, o1, du1, -, pf1, -, i1, mf1, val1⟩ :=
    stmt_det hrun (pl_ROUND18 k) ROUND18_wf hD.out
  rw [setpc_self V _ hD.pc] at d1
  have u1p : ∀ q, q < 300 → u1.core.ptrs q = V.core.ptrs q :=
    fun q hq => pf1 q (fun h => by have := ROUNDp_ge q h; omega)
  have u1i : ∀ a, a < recA k p K → u1.intMem a = V.intMem a := fun a ha => i1 a (by rw [hi2]; exact ha)
  have u1m : ∀ a, a < recA k p K → (∀ jr < K, a ≠ recA k p jr + 3 * k + 1 ∧ a ≠ recA k p jr + 3 * k + 2) →
      u1.core.mem a = V.core.mem a := fun a ha hne => mf1 a (by omega) hne
  have u1neg : ∀ a, a ≤ 36 → u1.core.mem a = V.core.mem a := by
    intro a ha
    refine u1m a (by have := hrA K; omega) (fun jr _ => ?_)
    have := hrA jr; constructor <;> omega
  
  have hdeg := degOK_iff hn d V.intMem V.core.mem p hD.C.recs x hD.val
  set W : ℕ → ℂ := fun jr => cAt u1.core.mem (recA k p jr + 3 * k + 1) with hW
  have hWQ : ∀ Q : HIdx n k, W (jrQ hn Q) = Fhg d β m yh j x Q := by
    intro Q
    have hj := (jrQ_spec hn Q).1
    rw [hW]; dsimp only; rw [val1 _ hj]
    have e : facR V.core.mem (jrQ hn Q) = fR n k (jrQ hn Q) := hD.fac _ hj
    unfold Fhg
    by_cases hg : degOK18 d x
    · rw [if_pos ⟨by rw [e, fR_jrQ]; norm_num, hdeg.2 hg⟩, if_pos hg, FhR_jrQ hn _ _ p hD.C.recs x hD.val,
        hD.E]
    · rw [if_neg (fun h => hg (hdeg.1 h.2)), if_neg hg]
  have hW0 : ∀ jr < K, fR n k jr = 0 → W jr = 0 := by
    intro jr hjr h0
    rw [hW]; dsimp only; rw [val1 _ hjr, if_neg]
    intro h; apply h.1
    show V.core.mem (bkA jr) = 0
    rw [hD.fac jr hjr, h0]
  
  set R := setpc u1 (aU18 k) with hR
  have eR : setpc R (aU18 k) = R := by rw [hR, setpc_setpc]
  have R12 : R.core.ptrs 12 = p := by rw [hR]; exact u1p 12 (by norm_num)
  have Rj : R.intMem (-1) = (j : ℤ) := by
    show u1.intMem (-1) = _; rw [u1i _ (by have := hrA K; omega)]; exact hD.ij
  have RT : R.intMem 1 = (T : ℤ) := by
    show u1.intMem 1 = _; rw [u1i _ (by have := hrA K; omega), hD.C.i1, hT]
  have Rτ : R.core.mem (-1) = 1 / 4 * (1 / 2) ^ j := by
    show u1.core.mem (-1) = _; rw [u1neg _ (by norm_num)]; exact hD.mt
  have hrunU := UPD13_run k K R p R12 hp36 (by show u1.core.ptrs 14 = _; rw [u1p 14 (by norm_num)]; exact hD.C.p14)
    (by show u1.core.ptrs 18 = _; rw [u1p 18 (by norm_num)]; exact hD.C.p18) (j : ℤ) (T : ℤ) _ Rj RT Rτ
  have Ro : R.output = none := by rw [hR, setpc_output, o1]; exact hD.out
  obtain ⟨u, m2, d2, hm2, i2, o2, du2, pf2, p309, p310, mt2, rec2, fr2⟩ :=
    stmt_det hrunU (pl_UPD18 k) UPD13_wf Ro
  rw [eR] at d2
  have d12 := d1.trans d2
  have uo : u.output = none := by rw [o2]; exact Ro
  have up : ∀ q, q < 300 → u.core.ptrs q = V.core.ptrs q := fun q hq => by
    rw [pf2 q hq]; exact u1p q hq
  have u12 : u.core.ptrs 12 = p := up 12 (by norm_num)
  have Rm : R.core.mem = u1.core.mem := by rw [hR, setpc_mem18]
  
  have τ0 : (0 : ℝ) ≤ 1 / 4 * (1 / 2) ^ j := by positivity
  have hnew : ∀ jr < K,
      thrRe (1 / 4 * (1 / 2) ^ j) (R.core.mem (bkA jr - 1) - R.core.mem (recA k p jr + 3 * k + 1))
          (R.core.mem (bkA jr - 2) - R.core.mem (recA k p jr + 3 * k + 2)) = (bR x' jr).re ∧
      thrIm (1 / 4 * (1 / 2) ^ j) (R.core.mem (bkA jr - 1) - R.core.mem (recA k p jr + 3 * k + 1))
          (R.core.mem (bkA jr - 2) - R.core.mem (recA k p jr + 3 * k + 2)) = (bR x' jr).im := by
    intro jr hjr
    have eb1 : R.core.mem (bkA jr - 1) = (bR x jr).re := by
      rw [Rm, u1neg _ (by have := hbk jr; omega)]; exact (hD.bk jr hjr).1
    have eb2 : R.core.mem (bkA jr - 2) = (bR x jr).im := by
      rw [Rm, u1neg _ (by have := hbk jr; omega)]; exact (hD.bk jr hjr).2
    have ev1 : R.core.mem (recA k p jr + 3 * k + 1) = (W jr).re := by rw [Rm]; rfl
    have ev2 : R.core.mem (recA k p jr + 3 * k + 2) = (W jr).im := by
      rw [Rm]; show u1.core.mem _ = u1.core.mem _; congr 1; ring
    rw [eb1, eb2, ev1, ev2]
    rcases ham_cases hn jr hjr with ⟨Q, rfl⟩ | ⟨h0, hz⟩
    · rw [bR_jrQ, bR_jrQ, hWQ, hx', tau_eq]
      unfold roundVec; simp only [Pi.sub_apply]
      have := thr_eq ((1 / 2 ^ j : ℝ) / 4) (by positivity) (x Q - Fhg d β m yh j x Q)
      simp only [Complex.sub_re, Complex.sub_im] at this
      exact this
    · rw [(hz x).1, (hz x').1, hW0 jr hjr h0]
      simpa using thr_zero (1 / 4 * (1 / 2) ^ j)
  
  have hfr : ∀ z, z ≠ -1 → (-1 < z) → (∀ jr < K, z ≠ recA k p jr + 3 * k + 1 ∧
      z ≠ recA k p jr + 3 * k + 2) → u.core.mem z = R.core.mem z := by
    intro z hz1 hz2 hz3
    apply fr2 z hz1
    intro jr hjr
    have := hbk jr
    exact ⟨by omega, by omega, by omega, (hz3 jr hjr).1, (hz3 jr hjr).2⟩
  have hlow : ∀ z : ℤ, 0 ≤ z → z ≤ 36 → u.core.mem z = V.core.mem z := by
    intro z h0 h36
    rw [hfr z (by omega) (by omega) (fun jr _ => by have := hrA jr; constructor <;> omega), Rm, u1neg z h36]
  have hEc : ∀ jr < K, ∀ c : ℤ, 1 ≤ c → c ≤ 2 → u.core.mem (recA k p jr + c) = V.core.mem (recA k p jr + c) := by
    intro jr hjr c hc1 hc2
    have hne : ∀ jr' < K, recA k p jr + c ≠ recA k p jr' + 3 * k + 1 ∧ recA k p jr + c ≠ recA k p jr' + 3 * k + 2 := by
      intro jr' _
      constructor
      · intro e
        have := (recA_inj (k := k) p jr jr' c (3 * k + 1) (by omega) (by omega) (by omega) (by omega)
          (by linarith)).2
        omega
      · intro e
        have := (recA_inj (k := k) p jr jr' c (3 * k + 2) (by omega) (by omega) (by omega) (by omega)
          (by linarith)).2
        omega
    have hlt : recA k p jr + c < recA k p K := by have := recA_le_K k p jr K hjr; omega
    rw [hfr _ (by have := hrA jr; omega) (by have := hrA jr; omega) hne, Rm, u1m _ hlt hne]
  have hyR : ∀ mem' : ℤ → ℝ, (∀ jr < K, ∀ c : ℤ, 1 ≤ c → c ≤ 2 → mem' (recA k p jr + c) = V.core.mem (recA k p jr + c)) →
      yR hn mem' p = yh := by
    intro mem' hm'
    rw [← hD.E]
    funext Q
    have hj := (jrQ_spec hn Q).1
    unfold yR cAt
    rw [hm' _ hj 1 le_rfl (by norm_num), show recA k p (jrQ hn Q) + 1 + 1 = recA k p (jrQ hn Q) + 2 by ring,
      hm' _ hj 2 (by norm_num) le_rfl]
  have uint : ∀ z, z ≠ -1 → z < recA k p K → u.intMem z = V.intMem z := by
    intro z hz1 hz
    rw [i2, Function.update_of_ne hz1]; exact u1i z hz
  have udur : u.durations = D0 := by rw [du2]; rw [hR, setpc_durations18, du1]; exact hD.dur
  have hm123 : ∀ z : ℤ, 1 ≤ z → z ≤ 6 → u.core.mem z = V.core.mem z := fun z h1 h6 => hlow z (by omega) (by omega)
  have hCu : ∀ u' : MState, u'.core.ptrs = u.core.ptrs → u'.intMem = u.intMem → u'.core.mem = u.core.mem →
      CInv n k Prm u' := by
    intro u' e1 e2 e3
    refine CInv.frame' hD.C (fun q hq => by rw [e1]; exact up q hq)
      (fun z hz0 hzK => by rw [e2]; exact uint z (by omega) hzK) ?_ ?_ ?_
    · rw [e3, hm123 1 (by norm_num) (by norm_num)]
    · rw [e3, hm123 2 (by norm_num) (by norm_num)]
    · rw [e3, hm123 3 (by norm_num) (by norm_num)]
  have dL := pl_UPDj18 k
  rcases Nat.lt_or_ge (j + 1) T with hlt | hge
  ·
    have c1 : ¬ u.core.ptrs 310 ≤ u.core.ptrs 309 := by rw [p310, p309]; push_cast; omega
    have d3 := pj_det_f dL.1 c1 uo
    have d4 := pj_det (P := prog18 k) (t := tick u) dL.2.1 le_rfl uo
    refine ⟨_, _, (d12.trans d3).trans d4, by omega, Or.inl ⟨hlt, ?_⟩⟩
    set u2 := setpc (tick (tick u)) (aRd18 k) with hu2
    have u2m : u2.core.mem = u.core.mem := rfl
    have u2p : u2.core.ptrs = u.core.ptrs := rfl
    have u2i : u2.intMem = u.intMem := rfl
    have u212 : u2.core.ptrs 12 = p := u12
    refine ⟨rfl, uo, hCu u2 u2p u2i u2m, ?_, ?_, ?_, ?_, ?_, ?_, ?_, udur⟩
    · refine RLay.frame hL (fun q hq => by rw [u2p]; exact up q hq)
        (fun z h1 h2 => by rw [u2i]; exact uint z (by omega) (by have := hrA K; omega))
        (fun z h1 h2 => by rw [u2i]; exact uint z (by omega) (by have := hrA K; omega))
        (fun z h1 h2 => by rw [u2m]; exact hm123 z (by omega) h2)
    · rw [u2i, i2]; simp
    · rw [u2m, mt2, pow_succ]; ring
    · intro jr hjr
      rw [u2m, (rec2 jr hjr).1, Rm, u1neg _ (by have := hbk jr; omega)]; exact hD.fac jr hjr
    · intro jr hjr
      rw [u2m, (rec2 jr hjr).2.1, (rec2 jr hjr).2.2.1]
      exact hnew jr hjr
    · intro jr hjr
      rw [u2m, u212, (rec2 jr hjr).2.2.2.1, (rec2 jr hjr).2.2.2.2, (hnew jr hjr).1, (hnew jr hjr).2]
      have hf : (if ((T : ℤ) ≤ (j : ℤ) + 1) then (1 : ℝ) else R.core.mem (bkA jr)) = fR n k jr := by
        rw [if_neg (by omega), Rm, u1neg _ (by have := hbk jr; omega)]; exact hD.fac jr hjr
      rw [hf]
      rcases ham_cases hn jr hjr with ⟨Q, rfl⟩ | ⟨h0, hz⟩
      · rw [bR_jrQ, vR_jrQ, fR_jrQ]
        refine ⟨?_, ?_⟩ <;> simp [mul_comm]
      · rw [h0, (hz x').2]; simp
    · rw [u212]; exact hyR u2.core.mem (fun jr hjr c h1 h2 => by rw [u2m]; exact hEc jr hjr c h1 h2)
  ·
    have hjT : j + 1 = T := by omega
    have c1 : u.core.ptrs 310 ≤ u.core.ptrs 309 := by rw [p310, p309]; push_cast; omega
    have d3 := pj_det dL.1 c1 uo
    refine ⟨_, _, d12.trans d3, by omega, Or.inr ⟨hjT, rfl, uo, udur, ?_⟩⟩
    intro Q
    obtain ⟨H, hH⟩ : ∃ H, haltSt (setpc (tick u) (aF18 k)) 12 = H := ⟨_, rfl⟩
    rw [hH]
    have Hout : H.output = some p := by
      rw [← hH]; show some (u.core.ptrs 12) = some p; rw [u12]
    have Hint : H.intMem = u.intMem := by rw [← hH]; rfl
    have Hmem : H.core.mem = u.core.mem := by rw [← hH]; rfl
    have Hp : H.core.ptrs = u.core.ptrs := by rw [← hH]; rfl
    have H12 : H.core.ptrs 12 = p := by rw [Hp, u12]
    have hCH : CInv n k Prm H := hCu H Hp Hint Hmem
    have hcnt : H.intMem p = K := by have := hCH.cnt; rw [H12] at this; exact this
    have hrec : RecMem n k H.intMem p := by
      have := hCH.recs; rw [H12] at this; exact this
    have hQc : (pairSupport ((Q.1, 0) : Pauli n × Pauli n)).card ≤ k := by
      simp only [pairSupport, support_zero', Finset.union_empty]; exact Q.2.2
    obtain ⟨j0, hj0, hv0, hq0, hd0⟩ := decode_V hn H p
      (fun j => ⟨H.core.mem (recA k p j + 3 * k + 1), H.core.mem (recA k p j + 3 * k + 2)⟩) Hout hcnt hrec
      _ hQc (fun j _ _ _ => ⟨rfl, rfl⟩)
    rw [hd0]
    obtain ⟨hjq, hvq, hpq⟩ := jrQ_spec hn Q
    have e0 : j0 = jrQ hn Q := rec_unique hn _ _ hj0 hjq hv0 hvq (by rw [hq0, hpq])
    subst e0
    have n1 := (hnew _ hj0).1
    have n2 := (hnew _ hj0).2
    rw [bR_jrQ] at n1 n2
    apply Complex.ext
    · show H.core.mem _ = _
      rw [Hmem, (rec2 _ hj0).2.2.2.1, if_pos (by omega), mul_one, n1]
    · show H.core.mem _ = _
      rw [Hmem, (rec2 _ hj0).2.2.2.2, if_pos (by omega), mul_one, n2]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open Classical
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
  LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H513
  LindbladStructLearn.Gibbs LindbladStructLearn.Supplement.H511
theorem _root_.solution :
    ∀ {n : ℕ} {k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (Prm : RParams) (d m : ℕ) (β : ℝ) (yh : HIdx n k → ℂ)
    (D0 : List ℝ) (T : ℕ) (hT : Prm.T = T) (j : ℕ) (hj : j < T) (x : HIdx n k → ℂ) (V : MState)
    (hD : DInv18 hn Prm d m β yh D0 j x V) (x' : HIdx n k → ℂ)
    (hx' : x' = roundVec ((1 / 2 ^ j : ℝ) / 4) (x - Fhg d β m yh j x)),
    ∃ c u, DetRun (prog18 k) c V u ∧ c ≤ ROUNDcost n k (Kc k n) d m + updCost (Kc k n) + 2 ∧
      ((j + 1 < T ∧ DInv18 hn Prm d m β yh D0 (j + 1) x' u) ∨
       (j + 1 = T ∧ u.core.pc = aF18 k ∧ u.output = none ∧ u.durations = D0 ∧
        ∀ Q : HIdx n k, decode n k (haltSt u 12) (Q.1, 0) = x' Q)) :=
  @LindbladStructLearn.Mach.B.round18_step
end LindbladStructLearn.Mach.B
