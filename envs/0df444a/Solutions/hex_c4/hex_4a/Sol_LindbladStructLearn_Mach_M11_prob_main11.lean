-- Prove2me | solution 1 for LindbladStructLearn.Mach.M11.prob_main11
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:35:53.254191+00:00
-- url     : https://prove2.me/submissions/079f7469-755f-44f6-ad16-7c0697a64c67

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Definitions.hex_d5.hex_8d.Def_LindbladStructLearn_Urs
import Definitions.hex_e6.hex_1f.Def_LindbladStructLearn_Learner11
import Theorems.hex_fb.hex_3a.Thm_LindbladStructLearn_Mach_M11_init_round11
import Theorems.hex_42.hex_7b.Thm_LindbladStructLearn_Mach_M11_rounds_prob11
import Theorems.hex_44.hex_55.Thm_LindbladStructLearn_Mach_M11_start_main11
import Theorems.hex_5c.hex_56.Thm_LindbladStructLearn_CPT_evolution_isChannel
import Theorems.hex_8d.hex_7c.Thm_LindbladStructLearn_Mach_B_phase1_good
import Theorems.hex_2f.hex_91.Thm_LindbladStructLearn_Mach_B_phase1P

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section

namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma mass_succ (N : ℕ) (s : MState) (E : MState → Prop) :
    mass P n evo (N + 1) s E = ((branches P n evo s).map fun b => b.1 * mass P n evo N b.2 E).sum :=
  rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}

lemma mass_det {s s' : MState} (h : branches P n evo s = [(1, s')]) (N : ℕ) (E : MState → Prop) :
    mass P n evo (N + 1) s E = mass P n evo N s' E := by
  rw [mass_succ, h]; simp
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma branches_halted {s : MState} (h : Halted s) : branches P n evo s = [(1, s)] := by
  unfold branches Halted at *
  simp [h]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}

lemma mass_det_run (f : MState → MState) (m : ℕ) (s : MState)
    (h : ∀ i < m, branches P n evo (f^[i] s) = [(1, f^[i+1] s)]) (N : ℕ) (E : MState → Prop) :
    mass P n evo (N + m) s E = mass P n evo N (f^[m] s) E := by
  induction m generalizing N with
  | zero => rfl
  | succ m ih =>
    rw [show N + (m + 1) = (N + 1) + m by ring, ih (fun i hi => h i (by omega)) (N + 1)]
    exact mass_det (h m (by omega)) N E
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma branches_det (P : Program) (s : MState) (ins : Instr) (hpc : P[s.core.pc]? = some ins)
    (hdet : IsDet ins) (hout : s.output = none) :
    branches P n evo s = [(1, dstep P s)] := by
  unfold branches dstep
  simp only [hout, Option.isSome_none, Bool.false_eq_true, if_false]
  rw [hpc]
  cases ins <;> simp_all [IsDet]
end LindbladStructLearn.Mach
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
open LindbladTolerant.Testing LindbladStructLearn
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma DetRun.mass {m : ℕ} {s s' : MState} (h : DetRun P m s s') (N : ℕ) (E : MState → Prop) :
    mass P n evo (N + m) s E = mass P n evo N s' E := by
  rw [← h.2]
  apply mass_det_run (dstep P) m s
  intro i hi
  obtain ⟨hout, ins, hpc, hdet⟩ := h.1 i hi
  rw [Function.iterate_succ_apply']
  exact branches_det P _ ins hpc hdet hout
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
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma branches_halt {s : MState} {a : ℕ} (h : P[s.core.pc]? = some (.halt a)) (hout : s.output = none) :
    branches P n evo s = [(1, haltSt s a)] := by
  unfold branches; simp only [hout, Option.isSome_none, Bool.false_eq_true, if_false]; rw [h]
  simp only [haltSt]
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
lemma pjle_t' {s : MState} {a x y t : ℕ} (hf : P[(setpc s a).core.pc]? = some (.core (.pjle x y t)))
    (hc : s.core.ptrs x ≤ s.core.ptrs y) : dstep P (setpc s a) = setpc (tick s) t := by
  rw [ds_pjle_t hf hc]; rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma S0_len (k : ℕ) : (S0 k).len = 71 := by
  simp [S0, seqs, tableEntries, Stmt.len, iload, pset, padd, istore, rconst, preal, rdiv]
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma S2_len (k : ℕ) : (S2 k).len = 95 := by
  simp [S2, body2, copyBody, validBody, within, beyond, inval, odoBody, seqs, Stmt.len, iload, pset,
    padd, istore, pinc, pdec, pcopy, skip]
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.A1
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma S3_len (k : ℕ) : (S3 k).len = 106 := by
  simp [S3, body3, core3, sampBody, siteBody, caseE, seqs, Stmt.len, iload, pset, padd, psub, istore, pinc,
    rconst, rmul, radd, rsub, rstore, skip]
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Rec
open scoped BigOperators
theorem Dseq_inj (k n : ℕ) (hn : 1 ≤ n) (j j' : ℕ) (hj : j < Kc k n) (hj' : j' < Kc k n)
    (h : ∀ i ≤ 3 * k, Dseq k n j i = Dseq k n j' i) : j = j' := by
  rw [← Dseq_val k n hn j hj, ← Dseq_val k n hn j' hj']
  exact oval_congr k n _ _ _ h
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Rec
open scoped BigOperators
theorem Kc_pos (k n : ℕ) (hn : 1 ≤ n) : 0 < Kc k n :=
  Finset.prod_pos (fun i _ => rad_pos k n hn i)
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
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma ext_toIdx_of_local {k : ℕ} (lam : Pauli n × Pauli n → ℂ) (hloc : IsKLocal k lam)
    (P : Pauli n × Pauli n) (hP : P.1 ≠ 0) : ext (toIdx (k := k) lam) P = lam P := by
  unfold ext
  split_ifs with h
  · rfl
  · by_contra hne
    exact h ⟨hP, hloc P hP (Ne.symm hne)⟩
end LindbladStructLearn.AAux
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Supplement (wexp)
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma wexp_succ (N : ℕ) (s : MState) (f : MState → ℝ≥0∞) :
    wexp P n evo (N + 1) s f = ((branches P n evo s).map fun b => b.1 * wexp P n evo N b.2 f).sum := rfl
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Supplement (wexp)
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma wexp_det {s s' : MState} (h : branches P n evo s = [(1, s')]) (N : ℕ) (f : MState → ℝ≥0∞) :
    wexp P n evo (N + 1) s f = wexp P n evo N s' f := by
  rw [wexp_succ, h]; simp
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Supplement (wexp)
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma wexp_halted {s : MState} (h : Halted s) (N : ℕ) (f : MState → ℝ≥0∞) : wexp P n evo N s f = f s := by
  induction N with
  | zero => rfl
  | succ N ih => rw [wexp_det (branches_halted h), ih]
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Supplement (wexp)
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma wexp_det_run (g : MState → MState) (m : ℕ) (s : MState)
    (h : ∀ i < m, branches P n evo (g^[i] s) = [(1, g^[i+1] s)]) (N : ℕ) (f : MState → ℝ≥0∞) :
    wexp P n evo (N + m) s f = wexp P n evo N (g^[m] s) f := by
  induction m generalizing N with
  | zero => rfl
  | succ m ih =>
    rw [show N + (m + 1) = (N + 1) + m by ring, ih (fun i hi => h i (by omega)) (N + 1)]
    exact wexp_det (h m (by omega)) N f
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Supplement (wexp)
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma DetRun.wexp {m : ℕ} {s s' : MState} (h : DetRun P m s s') (N : ℕ) (f : MState → ℝ≥0∞) :
    wexp P n evo (N + m) s f = wexp P n evo N s' f := by
  rw [← h.2]
  apply wexp_det_run (dstep P) m s
  intro i hi
  obtain ⟨hout, ins, hpc, hdet⟩ := h.1 i hi
  rw [Function.iterate_succ_apply']
  exact branches_det P _ ins hpc hdet hout
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Supplement (wexp)
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma w_jt {t : MState} {a x y tg : ℕ} (hf : P[a]? = some (.core (.pjle x y tg)))
    (hc : t.core.ptrs x ≤ t.core.ptrs y) (hout : t.output = none) (N : ℕ) (f : MState → ℝ≥0∞) :
    wexp P n evo (N + 1) (setpc t a) f = wexp P n evo N (setpc (tick t) tg) f := by
  have h := branches_det (n := n) (evo := evo) P (setpc t a) _ hf trivial hout
  rw [wexp_det h, pjle_t' hf hc]
end LindbladStructLearn.Mach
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
open scoped BigOperators
lemma sum_append {M : Type*} [AddCommMonoid M] (a b : ℕ) (F : (Fin (a + b) → Fin 2) → M) :
    ∑ c : Fin (a + b) → Fin 2, F c = ∑ c1 : Fin a → Fin 2, ∑ c2 : Fin b → Fin 2, F (Fin.append c1 c2) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv a b) (fun p => F (Fin.append p.1 p.2)) F (fun p => rfl)).symm
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma prog_length (k : ℕ) : (A1.prog k).length = 298 := by
  simp [A1.prog, Stmt.comp_length, A1.S0_len, A1.S2_len, A1.S3_len, A1.S1, A1.a1, A1.a2, A1.a3]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma len_A (k : ℕ) (ins : Instr) : (((A1.prog k).take 297).set 0 ins).length = 297 := by
  rw [List.length_set, List.length_take, prog_length]; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma roundCode_length (k : ℕ) : (roundCode k).length = (RPre k).len + 6 + RPostX.len + 1 := by
  simp [roundCode, Stmt2.comp_length, coinCode]; omega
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
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma prog55_eq (k : ℕ) : prog55 k = (((A1.prog k).take 297).set 0 (.core (.pjle 0 0 (aPRE k)))) ++
    (COPY.comp 297 ++ [.halt 12] ++ roundCode k ++ (PRE k).comp (aPRE k) ++ [.core (.pjle 0 0 71)]) := by
  simp [prog55]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma prog55_agrees (k : ℕ) : A1.Agrees (prog55 k) k := by
  intro i h1 h2
  rw [prog55_eq, List.getElem?_append_left (by rw [len_A]; exact h2), List.getElem?_set_ne (by omega),
    List.getElem?_take_of_lt h2]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma placed_COPY (k : ℕ) : Placed (prog55 k) 297 (COPY.comp 297) :=
  placed_mid (((A1.prog k).take 297).set 0 (.core (.pjle 0 0 (aPRE k)))) _ ([.halt 12] ++ roundCode k ++ (PRE k).comp (aPRE k) ++ [.core (.pjle 0 0 71)])
    (by simp [prog55]) 297 (by rw [len_A])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma placed_PRE (k : ℕ) : Placed (prog55 k) (aPRE k) ((PRE k).comp (aPRE k)) :=
  placed_mid (((A1.prog k).take 297).set 0 (.core (.pjle 0 0 (aPRE k))) ++ COPY.comp 297 ++ [.halt 12] ++
    roundCode k) ((PRE k).comp (aPRE k)) [.core (.pjle 0 0 71)] (by simp [prog55]) (aPRE k)
    (by simp only [List.length_append, len_A, Stmt2.comp_length, roundCode_length, aPRE, aJ, aPost, aCoin, aR, aH,
      List.length_singleton]; omega)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma prog55_jmp71 (k : ℕ) : (prog55 k)[aPRE k + (PRE k).len]? = some (.core (.pjle 0 0 71)) := by
  have := placed_mid (P := prog55 k) (((A1.prog k).take 297).set 0 (.core (.pjle 0 0 (aPRE k))) ++ COPY.comp 297 ++
    [.halt 12] ++ roundCode k ++ (PRE k).comp (aPRE k)) [.core (.pjle 0 0 71)] [] (by simp [prog55])
    (aPRE k + (PRE k).len)
    (by simp only [List.length_append, len_A, Stmt2.comp_length, roundCode_length, aPRE, aJ, aPost, aCoin, aR, aH,
      List.length_singleton]; omega)
  have h0 := this 0 (by simp)
  simpa using h0
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
variable {n : ℕ}
lemma jN_spec (X : ℝ) : X ≤ 2 ^ jN X := Nat.find_spec (j_exists X)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
variable {n : ℕ}
lemma jN_pos (X : ℝ) (hX : 1 < X) : 1 ≤ jN X := by
  by_contra h; push_neg at h
  have h0 : jN X = 0 := by omega
  have := jN_spec X; rw [h0] at this; norm_num at this; linarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
variable {n : ℕ}
lemma locFourier_expVec (lam : Pauli n × Pauli n → ℂ) {k : ℕ} (hloc : IsKLocal k lam) (t : ℝ) (a : Idx n k) :
    expVec t (toIdx lam) a = locFourier (evolution (lindbladSuper lam) t) a.1 := by
  unfold expVec
  rw [show lindbladSuper (ext (toIdx (k := k) lam)) = lindbladSuper lam from ?_]
  unfold lindbladSuper
  refine Finset.sum_congr rfl (fun P hP => ?_)
  rw [LindbladStructLearn.AAux.ext_toIdx_of_local lam hloc P (Finset.mem_filter.1 hP).2]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
variable {n : ℕ}
lemma prm_teta (k n T : ℕ) (t η δ : ℝ) : (prmOf k n T t η δ).teta = t * η := rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
variable {n : ℕ}
lemma X_gt (k n T : ℕ) (hn : 1 ≤ n) (t η δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) : 1 < (prmOf k n T t η δ).X := by
  unfold RParams.X prmOf
  simp only
  have hK : (1 : ℝ) ≤ (Kc k n : ℝ) := by exact_mod_cast Kc_pos k n hn
  have hT : (1 : ℝ) ≤ ((max (T : ℤ) 1 : ℤ) : ℝ) := by exact_mod_cast le_max_right _ _
  rw [lt_div_iff₀ hδ]; nlinarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
variable {n : ℕ}
lemma m_pos (k n T : ℕ) (hn : 1 ≤ n) (t η δ : ℝ) (htη : 0 < t * η) (hδ : 0 < δ) (hδ1 : δ < 1) :
    0 < (prmOf k n T t η δ).m := by
  unfold RParams.m RParams.J
  have := jN_pos _ (X_gt k n T hn t η δ hδ hδ1)
  have : (1 : ℝ) ≤ (jN (prmOf k n T t η δ).X : ℝ) := by exact_mod_cast this
  rw [prm_teta]; positivity
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
variable {n : ℕ}

lemma rounds_tail (k n T : ℕ) (hn : 1 ≤ n) (t η δ : ℝ) (htη : 0 < t * η) (hδ : 0 < δ) (hδ1 : δ < 1) :
    (T : ℝ) * (Kc k n * (4 * Real.exp (-((3 * (t * η) / 8) ^ 2 * (prmOf k n T t η δ).m / 48)))) ≤ δ / 2 := by
  set X := (prmOf k n T t η δ).X with hX
  set J := jN X
  have hJ := jN_spec X
  have hm : (prmOf k n T t η δ).m = J * 768 / ((t * η) * (t * η)) := by
    unfold RParams.m RParams.J; rw [prm_teta]
  have ht0 : t ≠ 0 := by rintro rfl; simp at htη
  have hη0 : η ≠ 0 := by rintro rfl; simp at htη
  have he : (3 * (t * η) / 8) ^ 2 * (prmOf k n T t η δ).m / 48 = 9 / 4 * J := by
    rw [hm]; field_simp; ring
  rw [he]
  have h2 : Real.exp (-(9 / 4 * (J : ℝ))) ≤ (1 / 2) ^ J := by
    rw [show -(9 / 4 * (J : ℝ)) = (J : ℝ) * (-(9 / 4)) by ring, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (Real.exp_pos _).le
    have := Real.add_one_le_exp (9 / 4 : ℝ)
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have h3 : ((1 : ℝ) / 2) ^ J ≤ 1 / X := by
    rw [div_pow, one_pow]
    exact one_div_le_one_div_of_le (by linarith [X_gt k n T hn t η δ hδ hδ1]) hJ
  have hK : (0 : ℝ) < Kc k n := by exact_mod_cast Kc_pos k n hn
  have hT1 : (T : ℝ) ≤ ((max (T : ℤ) 1 : ℤ) : ℝ) := by
    have : (T : ℤ) ≤ max (T : ℤ) 1 := le_max_left _ _
    exact_mod_cast this
  have hTp : (0 : ℝ) < ((max (T : ℤ) 1 : ℤ) : ℝ) := by
    have : (1 : ℤ) ≤ max (T : ℤ) 1 := le_max_right _ _
    have : (1 : ℝ) ≤ ((max (T : ℤ) 1 : ℤ) : ℝ) := by exact_mod_cast this
    linarith
  have hXe : X = (Kc k n : ℝ) * ((max (T : ℤ) 1 : ℤ) : ℝ) * 8 / δ := rfl
  calc (T : ℝ) * (Kc k n * (4 * Real.exp (-(9 / 4 * (J : ℝ)))))
      ≤ (T : ℝ) * (Kc k n * (4 * (1 / X))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ hK.le
        linarith [h2.trans h3]
    _ = (T : ℝ) / ((max (T : ℤ) 1 : ℤ) : ℝ) * (δ / 2) := by
        rw [hXe]; field_simp; ring
    _ ≤ 1 * (δ / 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [div_le_one hTp]; exact hT1
    _ = δ / 2 := one_mul _
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma getElem?_set_ne' {α : Type} (l : List α) (z i : ℕ) (a : α) (h : i ≠ z) : (l.set z a)[i]? = l[i]? := by
  rw [List.getElem?_set]; simp [Ne.symm h]
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma coreProgram_set (Q : Program) (z : ℕ) (a : Instr) (i : ℕ) (h : i ≠ z) :
    (coreProgram (Q.set z a))[i]? = (coreProgram Q)[i]? := by
  unfold coreProgram
  rw [List.getElem?_map, List.getElem?_map, getElem?_set_ne' _ _ _ _ h]
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma ramStep_eq (R R' : RAMProgram) (c : RAMConfig) (h : R[c.pc]? = R'[c.pc]?) : RAMStep R c = RAMStep R' c := by
  unfold RAMStep; rw [h]
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma branches_set_ne (Q : Program) (z : ℕ) (a : Instr) (s : MState) (h : s.core.pc ≠ z) :
    branches (Q.set z a) n evo s = branches Q n evo s := by
  have h1 := getElem?_set_ne' Q z s.core.pc a h
  have h2 := ramStep_eq (coreProgram (Q.set z a)) (coreProgram Q) s.core (coreProgram_set Q z a _ h)
  unfold branches
  simp only [h1, h2]
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}

lemma branches_halted_succ (P : Program) (s : MState) (hout : s.output = none) :
    ∀ b ∈ branches P n evo s, Halted b.2 → b.2.core.pc = s.core.pc + 1 := by
  intro b hb hH
  unfold branches at hb
  simp only [hout, Option.isSome_none, Bool.false_eq_true, if_false] at hb
  unfold Halted at hH
  revert hb
  rcases hP : P[s.core.pc]? with _ | ins
  · simp; intro hb; rw [hb] at hH; simp [hout] at hH
  · rcases ins with c | _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [hP]
    · intro hb; simp at hb; rw [hb] at hH; simp [hout] at hH
    · intro hb; simp at hb; rw [hb] at hH; simp [hout] at hH
    · intro hb; simp at hb; rw [hb] at hH; simp [hout] at hH
    · intro hb; simp at hb; rw [hb] at hH; simp [hout] at hH
    · intro hb; simp at hb; rw [hb] at hH; simp [hout] at hH
    · intro hb; simp at hb; rw [hb] at hH; simp [hout] at hH
    · intro hb; simp at hb; rcases hb with hb | hb <;> (rw [hb] at hH; simp [hout] at hH)
    · split_ifs
      · intro hb; simp at hb; rw [hb] at hH; simp [hout] at hH
      · intro hb; simp only [List.mem_map] at hb
        obtain ⟨w, _, rfl⟩ := hb
        simp [hout] at hH
    · intro hb; simp at hb; rw [hb]
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}

lemma wexp_mono1 (Q : Program) (f : MState → ℝ≥0∞) (hf : ∀ s, s.output = none → f s = 0) :
    ∀ N (s : MState), wexp Q n evo N s f ≤ wexp Q n evo (N + 1) s f := by
  intro N
  induction N with
  | zero =>
    intro s
    by_cases hs : Halted s
    · rw [wexp_halted hs, wexp_halted hs]
    · have : s.output = none := by unfold Halted at hs; simpa using hs
      show f s ≤ _; rw [hf s this]; exact bot_le
  | succ N ih =>
    intro s
    rw [wexp_succ, wexp_succ]
    apply List.sum_le_sum
    intro b _
    exact mul_le_mul_right (ih b.2) _
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma wexp_mono (Q : Program) (f : MState → ℝ≥0∞) (hf : ∀ s, s.output = none → f s = 0)
    (s : MState) {N M : ℕ} (h : N ≤ M) : wexp Q n evo N s f ≤ wexp Q n evo M s f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact (ih (by omega)).trans (wexp_mono1 Q f hf _ s)
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma setpc_self (s : MState) : setpc s s.core.pc = s := by
  cases s; rename_i c i o d w; cases c; rfl
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma resume_halt (s : MState) (a tg : ℕ) (hout : s.output = none) :
    resume tg (haltSt s a) = setpc (tick s) tg := by
  cases s; rename_i c i o d w; cases c; simp_all [resume, haltSt, setpc, tick]
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
theorem sim_wexp (Q : Program) (z a tg : ℕ) (hz : Q[z]? = some (.core (.pjle 0 0 tg)))
    (f : MState → ℝ≥0∞) (hf : ∀ s, s.output = none → f s = 0) (m : ℕ) :
    ∀ W (s : MState), s.output = none →
      wexp (Q.set z (.halt a)) n evo W s (simG (n := n) (evo := evo) Q z tg m f) ≤ wexp Q n evo (W + m) s f := by
  classical
  have hzl : z < Q.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at hz; cases hz
  have hPz : (Q.set z (.halt a))[z]? = some (.halt a) := by
    rw [List.getElem?_set_self hzl]
  intro W
  induction W with
  | zero =>
    intro s hs
    show simG Q z tg m f s ≤ _
    simp [simG, hs]
  | succ W ih =>
    intro s hs
    by_cases hpc : s.core.pc = z
    · have hb := branches_halt (n := n) (evo := evo) (P := Q.set z (.halt a)) (s := s) (a := a)
        (by rw [hpc]; exact hPz) hs
      rw [wexp_det hb, wexp_halted (by simp [Halted, haltSt])]
      have hG : simG (n := n) (evo := evo) Q z tg m f (haltSt s a) = wexp Q n evo m (setpc (tick s) tg) f := by
        simp only [simG, haltSt, Option.isSome_some, true_and, hpc, if_true]
        rw [← resume_halt s a tg hs]; rfl
      rw [hG, show W + 1 + m = (W + m) + 1 by ring, ← setpc_self s, hpc,
        w_jt hz le_rfl hs]
      have : tick (setpc s z) = setpc (tick s) z := rfl
      rw [show setpc (tick (setpc s z)) tg = setpc (tick s) tg by
        cases s; rename_i c i o d w; cases c; rfl]
      exact wexp_mono Q f hf _ (by omega)
    · rw [show W + 1 + m = (W + m) + 1 by ring, wexp_succ, wexp_succ, branches_set_ne Q z _ s hpc]
      apply List.sum_le_sum
      intro b hb
      apply mul_le_mul_right
      by_cases hb2 : b.2.output = none
      · exact ih b.2 hb2
      · have hH : Halted b.2 := by unfold Halted; cases h : b.2.output <;> simp_all
        have hpc2 := branches_halted_succ Q s hs b hb hH
        rw [wexp_halted hH]
        have : simG (n := n) (evo := evo) Q z tg m f b.2 = 0 := by
          simp only [simG]; rw [if_neg]; rintro ⟨-, h2⟩; omega
        rw [this]; exact bot_le
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma wexp_supp (f : MState → ℝ≥0∞) : ∀ N s, wexp P n evo N s f = ((supp P n evo N s).map fun c => c.1 * f c.2).sum := by
  intro N
  induction N with
  | zero => intro s; simp [supp, wexp]
  | succ N ih =>
    intro s
    rw [wexp_succ, supp, List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
    congr 1
    apply List.map_congr_left
    intro b _
    rw [ih, Function.comp_apply, List.map_map, ← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro c _
    simp [mul_assoc]
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
lemma mass_eq_wexp (E : MState → Prop) [DecidablePred E] :
    ∀ N s, mass P n evo N s E = wexp P n evo N s (fun y => if E y then 1 else 0) := by
  intro N
  induction N with
  | zero => intro s; simp only [mass, wexp]; congr
  | succ N ih =>
    intro s
    rw [mass_succ, wexp_succ]
    congr 1
    apply List.map_congr_left
    intro b _
    rw [ih]
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
open Classical in
lemma list_sum_ind (L : List (ℝ≥0∞ × MState)) (f : MState → ℝ≥0∞) :
    (L.map fun c => c.1 * f c.2).sum =
      ∑ y ∈ (L.map Prod.snd).toFinset, f y * (L.map fun c => c.1 * (if c.2 = y then 1 else 0)).sum := by
  induction L with
  | nil => simp
  | cons c L ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons, mul_add]
    rw [Finset.sum_add_distrib]
    have h1 : ∑ y ∈ insert c.2 (L.map Prod.snd).toFinset, f y * (c.1 * if c.2 = y then 1 else 0) = c.1 * f c.2 := by
      rw [Finset.sum_eq_single c.2]
      · simp [mul_comm]
      · intro y _ hy; simp [Ne.symm hy]
      · intro h; exact absurd (Finset.mem_insert_self _ _) h
    rw [h1]
    congr 1
    by_cases hc : c.2 ∈ (L.map Prod.snd).toFinset
    · rw [Finset.insert_eq_of_mem hc]
    · rw [Finset.sum_insert hc]
      have : (L.map fun c' => c'.1 * (if c'.2 = c.2 then 1 else 0)).sum = 0 := by
        rw [List.sum_eq_zero]
        intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨c', hc', rfl⟩ := hx
        have : c'.2 ≠ c.2 := by
          intro h; apply hc; rw [List.mem_toFinset, List.mem_map]; exact ⟨c', hc', h⟩
        simp [this]
      rw [this, mul_zero, zero_add]
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
open Classical in
theorem wexp_of_mass {ι : Type} [Fintype ι] (N : ℕ) (s : MState) (w : ι → ℝ≥0∞) (H : ι → MState)
    (hm : ∀ E : MState → Prop, mass P n evo N s E = ∑ i, w i * (if E (H i) then 1 else 0))
    (f : MState → ℝ≥0∞) : wexp P n evo N s f = ∑ i, w i * f (H i) := by
  set L := supp P n evo N s
  set Y := (L.map Prod.snd).toFinset
  have hmy : ∀ y, (L.map fun c => c.1 * (if c.2 = y then 1 else 0)).sum = ∑ i, w i * (if H i = y then 1 else 0) := by
    intro y
    have := hm (fun z => z = y)
    rw [mass_eq_wexp, wexp_supp] at this
    simpa using this
  rw [wexp_supp, list_sum_ind]
  rw [Finset.sum_congr rfl (fun y _ => by rw [hmy y])]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hY : H i ∈ Y
  · rw [Finset.sum_eq_single (H i)]
    · simp [mul_comm]
    · intro y _ hy; simp [Ne.symm hy]
    · intro h; exact absurd hY h
  · have h0 : w i = 0 := by
      have := hmy (H i)
      have hl : (L.map fun c => c.1 * (if c.2 = H i then 1 else 0)).sum = 0 := by
        rw [List.sum_eq_zero]
        intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨c', hc', rfl⟩ := hx
        have : c'.2 ≠ H i := by
          intro h; apply hY; rw [List.mem_toFinset, List.mem_map]; exact ⟨c', hc', h⟩
        simp [this]
      rw [hl] at this
      have h2 : w i * (if H i = H i then 1 else 0) ≤ ∑ j, w j * (if H j = H i then 1 else 0) :=
        Finset.single_le_sum (f := fun j => w j * (if H j = H i then 1 else 0)) (fun _ _ => bot_le)
          (Finset.mem_univ i)
      rw [← this] at h2
      simpa using h2
    rw [h0]; simp
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma len55 (k : ℕ) : (prog55 k).length = aPRE k + (PRE k).len + 1 := by
  simp only [prog55, List.length_append, len_A, Stmt2.comp_length, roundCode_length, List.length_singleton,
    aPRE, aJ, aPost, aCoin, aR, aH]; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma aH_lt_aJ (k : ℕ) : aH < aJ k := by unfold aJ aPost aCoin aR; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma aJ_lt_aT (k : ℕ) : aJ k < aT13 k := by rw [aT13, len55]; unfold aPRE; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma aH_gt (k : ℕ) : 297 < aH := by
  unfold aH; have : 0 < COPY.len := by simp [COPY, sq, Stmt2.len]
  omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
lemma placed_transfer {P P' : Program} {base : ℕ} {code : List Instr} (h : Placed P' base code)
    (he : ∀ i < code.length, P[base + i]? = P'[base + i]?) : Placed P base code := by
  intro i hi; rw [he i hi]; exact h i hi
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
lemma WordRep.sum {j : ℕ} {κ : Type*} (s : Finset κ) (F : κ → Finset ι → ℂ)
    (h : ∀ a ∈ s, WordRep j (F a)) : WordRep j (fun Y => ∑ a ∈ s, F a Y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using WordRep.zero (ι := ι) j
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self _ _)
    have h2 := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    have := h1.add h2
    simpa [Finset.sum_insert ha] using this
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
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
lemma uc_ge_one : ∀ m : ℕ, 1 ≤ uc m
  | 0 => by simp [uc]
  | m + 1 => by have := uc_ge_one m; simp only [uc]; linarith
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
lemma uD_nonneg : ∀ m : ℕ, 0 ≤ uD m
  | 0 => by simp [uD]
  | m + 1 => by have := uD_nonneg m; simp only [uD]; positivity
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
lemma uB_nonneg : ∀ m : ℕ, 0 ≤ uB m
  | 0 => le_rfl
  | m + 1 => by
    have := uB_nonneg m
    simp only [uB]; positivity
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
lemma CG_nonneg (m : ℕ) : 0 ≤ CG m := by
  have := uB_nonneg m; unfold CG; positivity
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open Classical
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma KK_pos (k : ℕ) : 0 < KK k := by
  have := uD_nonneg k; have := uc_ge_one k; have := CG_nonneg k
  unfold KK; positivity
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
lemma uS_nonneg (m : ℕ) (M : ℝ) (hM : 0 ≤ M) : 0 ≤ uS m M := by
  induction m with
  | zero => simp [uS]
  | succ m ih =>
    simp only [uS]
    exact add_nonneg hM (mul_nonneg (by positivity) (mul_nonneg ih hM))
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped BigOperators
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs
variable {α : Type*} [LinearOrder α]
lemma uL_nonneg (m : ℕ) (M : ℝ) (hM : 0 ≤ M) : 0 ≤ uL m M := by
  induction m with
  | zero => simp [uL]
  | succ m ih =>
    simp only [uL]
    have := uS_nonneg m M hM
    exact add_nonneg zero_le_one (mul_nonneg (by positivity) (add_nonneg (mul_nonneg ih hM) this))
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
lemma CK_nonneg (k : ℕ) : 0 ≤ CK k :=
  mul_nonneg (uL_nonneg _ _ (by positivity)) (by positivity)
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
lemma KK_le_KKq (k : ℕ) : KK k ≤ KKq k := by
  have e1 : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9; linarith
  have e3 : Real.exp 3 ≤ 21 := by
    have h : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h]
    have := Real.exp_one_lt_d9
    have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    calc Real.exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 := by gcongr
      _ ≤ 21 := by norm_num
  have hu : 0 ≤ uc k * 16 ^ k := mul_nonneg (le_trans zero_le_one (uc_ge_one k)) (by positivity)
  have hD := uD_nonneg k
  unfold KK KKq
  have a1 : 48 * Real.exp 1 * k * (uc k * 16 ^ k) ≤ 48 * 3 * k * (uc k * 16 ^ k) := by
    have : 0 ≤ (k : ℝ) * (uc k * 16 ^ k) := by positivity
    nlinarith
  have a2 : 384 * Real.exp 3 * k ^ 2 * uD k * (uc k * 16 ^ k) ^ 2 ≤
      384 * 21 * k ^ 2 * uD k * (uc k * 16 ^ k) ^ 2 := by
    have : 0 ≤ (k : ℝ) ^ 2 * uD k * (uc k * 16 ^ k) ^ 2 := by positivity
    nlinarith
  linarith
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
lemma c0K_pos (k : ℕ) (hk : 1 ≤ k) : 0 < c0K k := by
  have := lt_of_lt_of_le (KK_pos k) (KK_le_KKq k)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold c0K
  exact lt_min (by positivity) (by positivity)
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
lemma c0K_le_one (k : ℕ) (hk : 1 ≤ k) : c0K k ≤ 1 := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine (min_le_right _ _).trans ?_
  rw [div_le_one (by positivity)]; linarith
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
lemma one_le_C1K (k : ℕ) (hk : 1 ≤ k) : 1 ≤ C1K k := by
  have h0 := c0K_pos k hk
  have h1 := c0K_le_one k hk
  have := CK_nonneg k
  have h256 : (1 : ℝ) ≤ 256 ^ k := one_le_pow₀ (by norm_num)
  unfold C1K
  rw [le_div_iff₀ h0]
  nlinarith
end LindbladStructLearn.Urs
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable {n k : ℕ}
lemma pairOf_congr {D D' : ℕ → ℕ} (hs : D 0 ≤ k) (h : ∀ i ≤ 3 * k, D' i = D i) :
    pairOf n k D' = pairOf n k D := by
  have h0 : D' 0 = D 0 := h 0 (by omega)
  have hp : ∀ i : Fin n, (∃ r, r < D' 0 ∧ D' (1 + r) = (i : ℕ)) ↔ (∃ r, r < D 0 ∧ D (1 + r) = (i : ℕ)) := by
    intro i; rw [h0]
    constructor
    · rintro ⟨r, hr, e⟩; exact ⟨r, hr, by rw [← h (1 + r) (by omega)]; exact e⟩
    · rintro ⟨r, hr, e⟩; exact ⟨r, hr, by rw [h (1 + r) (by omega)]; exact e⟩
  unfold pairOf
  ext i
  · dsimp only
    by_cases hi : ∃ r, r < D 0 ∧ D (1 + r) = (i : ℕ)
    · have hi' := (hp i).2 hi
      rw [dif_pos hi', dif_pos hi]
      have hf : Nat.find hi' = Nat.find hi := by
        rw [Nat.find_eq_iff]
        refine ⟨?_, fun m hm => ?_⟩
        · obtain ⟨a, b⟩ := Nat.find_spec hi
          exact ⟨by rw [h0]; exact a, by rw [h (1 + Nat.find hi) (by omega)]; exact b⟩
        · rintro ⟨a, b⟩
          exact Nat.find_min hi hm ⟨by rw [← h0]; exact a, by rw [← h (1 + m) (by rw [h0] at a; omega)]; exact b⟩
      have hl : Nat.find hi < D 0 := (Nat.find_spec hi).1
      simp only [hf, h (1 + k + Nat.find hi) (by omega)]
    · rw [dif_neg (fun h' => hi ((hp i).1 h')), dif_neg hi]
  · dsimp only
    by_cases hi : ∃ r, r < D 0 ∧ D (1 + r) = (i : ℕ)
    · have hi' := (hp i).2 hi
      rw [dif_pos hi', dif_pos hi]
      have hf : Nat.find hi' = Nat.find hi := by
        rw [Nat.find_eq_iff]
        refine ⟨?_, fun m hm => ?_⟩
        · obtain ⟨a, b⟩ := Nat.find_spec hi
          exact ⟨by rw [h0]; exact a, by rw [h (1 + Nat.find hi) (by omega)]; exact b⟩
        · rintro ⟨a, b⟩
          exact Nat.find_min hi hm ⟨by rw [← h0]; exact a, by rw [← h (1 + m) (by rw [h0] at a; omega)]; exact b⟩
      have hl : Nat.find hi < D 0 := (Nat.find_spec hi).1
      simp only [hf, h (1 + 2 * k + Nat.find hi) (by omega)]
    · rw [dif_neg (fun h' => hi ((hp i).1 h')), dif_neg hi]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable {n k : ℕ}
lemma validD_congr {D D' : ℕ → ℕ} (h : ∀ i ≤ 3 * k, D' i = D i) (hv : validD k D) : validD k D' := by
  intro r hr
  rw [h 0 (by omega), h (1 + r) (by omega), h (1 + k + r) (by omega), h (1 + 2 * k + r) (by omega)]
  refine ⟨(hv r hr).1, fun h1 => ⟨((hv r hr).2 h1).1, fun h2 => ?_⟩⟩
  rw [h (1 + (r + 1)) (by omega)]
  exact ((hv r hr).2 h1).2 h2
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma EF.step {k n : ℕ} {p : ℤ} {s0 s s' : MState} (h : EF k n p s0 s)
    (hP : ∀ q, Kp q → s'.core.ptrs q = s.core.ptrs q) (hR : ∀ q, Kr q → s'.core.regs q = s.core.regs q)
    (hI : ∀ w, ¬ InZones k w → s'.intMem w = s.intMem w)
    (hM : ∀ w, NotMb k n p w → s'.core.mem w = s.core.mem w) : EF k n p s0 s' :=
  ⟨fun q hq => (hP q hq).trans (h.ptrs q hq), fun q hq => (hR q hq).trans (h.regs q hq),
    fun w hw => (hI w hw).trans (h.int w hw), fun w hw => (hM w hw).trans (h.mem w hw)⟩
end LindbladStructLearn.Mach.M11.PB
namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
lemma EF.tick {k n : ℕ} {p : ℤ} {s0 s : MState} (h : EF k n p s0 s) : EF k n p s0 (Mach.tick s) :=
  ⟨h.ptrs, h.regs, h.int, h.mem⟩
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
lemma FrM.trans {y1 y2 y3 : MState} (h1 : FrM k y1 y2) (h2 : FrM k y2 y3) : FrM k y1 y3 :=
  ⟨fun q hq => (h2.1 q hq).trans (h1.1 q hq), fun q hq => (h2.2.1 q hq).trans (h1.2.1 q hq),
    fun a ha => (h2.2.2 a ha).trans (h1.2.2 a ha)⟩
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
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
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
lemma prog11_eq (k : ℕ) : prog11 k = M11p k ++ tail11 k := rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma M11p_len (k : ℕ) : (M11p k).length = aT11 k := by simp [M11p, aT11]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma aJ_lt_aT11 (k : ℕ) : aJ k < aT11 k := aJ_lt_aT k
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma get11 (k i : ℕ) (hi : i < aT11 k) (h0 : i ≠ 0) (hH : i ≠ aH) (hJ : i ≠ aJ k) :
    (prog11 k)[i]? = (prog55 k)[i]? := by
  rw [prog11_eq, List.getElem?_append_left (by rw [M11p_len]; exact hi)]
  unfold M11p
  rw [List.getElem?_set_ne (Ne.symm hJ), List.getElem?_set_ne (Ne.symm hH), List.getElem?_set_ne (Ne.symm h0)]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma getB1 (k i : ℕ) (hi : i < aT11 k) (h0 : i ≠ 0) (hH : i ≠ aH) (hJ : i ≠ aJ k) :
    (paux1_11 k)[i]? = (prog55 k)[i]? := by
  unfold paux1_11; rw [List.getElem?_set_ne (Ne.symm hH), get11 k i hi h0 hH hJ]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma prog11_len (k : ℕ) : aT11 k ≤ (prog11 k).length := by
  rw [prog11_eq, List.length_append, M11p_len]; omega
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma prog11_get_mod (k : ℕ) :
    (prog11 k)[0]? = some (.core (.pjle 0 0 (aT11 k))) ∧
    (prog11 k)[aH]? = some (.core (.pjle 0 0 (aI11 k))) ∧
    (prog11 k)[aJ k]? = some (.core (.pjle 0 0 (aU11 k))) := by
  have hl : (prog55 k).length = aT11 k := rfl
  have h1 : 0 < aT11 k := by have := aJ_lt_aT11 k; omega
  have h2 := aJ_lt_aT11 k
  have h3 := aH_lt_aJ k
  refine ⟨?_, ?_, ?_⟩
  · rw [prog11_eq, List.getElem?_append_left (by rw [M11p_len]; exact h1)]
    unfold M11p
    rw [List.getElem?_set_ne (by have := aH_gt k; omega), List.getElem?_set_ne (by have := aH_gt k; omega),
      List.getElem?_set_self (by rw [hl]; exact h1)]
  · rw [prog11_eq, List.getElem?_append_left (by rw [M11p_len]; omega)]
    unfold M11p
    rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by simp [hl]; omega)]
  · rw [prog11_eq, List.getElem?_append_left (by rw [M11p_len]; omega)]
    unfold M11p
    rw [List.getElem?_set_self (by simp [hl]; omega)]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma paux1_11_halt (k : ℕ) : (paux1_11 k)[aH]? = some (.halt 12) := by
  unfold paux1_11
  rw [List.getElem?_set_self (by have := prog11_len k; have := aH_lt_aJ k; have := aJ_lt_aT11 k; omega)]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma paux1_11_agrees (k : ℕ) : LindbladStructLearn.Mach.A1.Agrees (paux1_11 k) k := by
  intro i h1 h2
  rw [getB1 k i (by have := aJ_lt_aT11 k; have := aH_lt_aJ k; have := aH_gt k; omega) (by omega)
    (by have := aH_gt k; omega) (by have := aH_lt_aJ k; have := aH_gt k; omega)]
  exact prog55_agrees k i h1 h2
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma paux1_11_PRE (k : ℕ) : Placed (paux1_11 k) (aPRE k) ((PRE k).comp (aPRE k)) := by
  refine placed_transfer (placed_PRE k) fun i hi => ?_
  rw [Stmt2.comp_length] at hi
  have := aJ_lt_aT11 k; have := aH_lt_aJ k; have := len55 k
  rw [getB1 k _ (by rw [aT11]; omega) (by unfold aPRE at *; omega) (by unfold aPRE at *; omega)
    (by unfold aPRE at *; omega)]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma paux1_11_jmp71 (k : ℕ) : (paux1_11 k)[aPRE k + (PRE k).len]? = some (.core (.pjle 0 0 71)) := by
  have := aJ_lt_aT11 k; have := aH_lt_aJ k; have := len55 k
  rw [getB1 k _ (by rw [aT11]; omega) (by unfold aPRE at *; omega) (by unfold aPRE at *; omega)
    (by unfold aPRE at *; omega)]
  exact prog55_jmp71 k
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma paux1_11_COPY (k : ℕ) : Placed (paux1_11 k) 297 (COPY.comp 297) := by
  refine placed_transfer (placed_COPY k) fun i hi => ?_
  rw [Stmt2.comp_length] at hi
  have := aJ_lt_aT11 k; have := aH_lt_aJ k
  have e : aH = 297 + COPY.len := rfl
  rw [getB1 k _ (by omega) (by omega) (by omega) (by omega)]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma m1 (k : ℕ) : (PRE11a.comp (aT11 k)).length = PRE11a.len := Stmt2.comp_length _ _
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma T11_spec {g ε : ℝ} (hε : 0 < ε) (hg : ε < g) :
    (∀ j < T11 g ε, (2 : ℝ) ^ j * ε < g) ∧ g ≤ (2 : ℝ) ^ (T11 g ε) * ε := by
  have hg0 : 0 < g := by linarith
  have hpos : 0 < g / ε := div_pos hg0 hε
  constructor
  · intro j hj
    have h1 : (j : ℝ) < Real.logb 2 (g / ε) := Nat.lt_ceil.1 hj
    have h2 : (2 : ℝ) ^ (j : ℝ) < 2 ^ Real.logb 2 (g / ε) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h1
    rw [Real.rpow_logb (by norm_num) (by norm_num) hpos, Real.rpow_natCast] at h2
    rw [lt_div_iff₀ hε] at h2; linarith
  · have h1 : Real.logb 2 (g / ε) ≤ (T11 g ε : ℝ) := Nat.le_ceil _
    have h2 : (2 : ℝ) ^ Real.logb 2 (g / ε) ≤ 2 ^ (T11 g ε : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    rw [Real.rpow_logb (by norm_num) (by norm_num) hpos, Real.rpow_natCast] at h2
    rw [div_le_iff₀ hε] at h2; linarith
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
lemma T11_pos {g ε : ℝ} (hε : 0 < ε) (hg : ε < g) : 1 ≤ T11 g ε := by
  by_contra hc
  have h0 : T11 g ε = 0 := by omega
  have := (T11_spec hε hg).2
  rw [h0] at this; simp at this; linarith
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13
variable {n k : ℕ}
lemma ffin11_zero (lam : Pauli n × Pauli n → ℂ) (ε : ℝ) (s : MState) (h : s.output = none) :
    ffin11 n k lam ε s = 0 := by
  unfold ffin11; rw [if_neg]; rintro ⟨h1, -⟩; unfold Halted at h1; rw [h] at h1; simp at h1
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13
variable {n k : ℕ}
lemma c0K11_pos (hk : 1 ≤ k) : 0 < c0K11 k := Urs.c0K_pos k hk
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13
variable {n k : ℕ}
lemma one_le_C1K11 (hk : 1 ≤ k) : 1 ≤ C1K11 k := Urs.one_le_C1K k hk
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13
variable {n k : ℕ}
lemma teta11 (hk : 1 ≤ k) (g ε : ℝ) (hg : 0 < g) (d : ℕ) (hd : 1 ≤ d) :
    c0K11 k / g * eta11 k g ε d = (1 / 2) ^ T11 g ε / (d * C1K11 k) := by
  have hc0 := c0K11_pos hk
  have hC1 := one_le_C1K11 hk
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  unfold eta11
  field_simp
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13 LindbladStructLearn.Mach.A1
variable {n k : ℕ}
lemma ffin11_eq (lam : Pauli n × Pauli n → ℂ) (ε : ℝ) :
    (fun y => by classical exact if (Halted y ∧ b1Norm (decodeLindblad n k y - lam) ≤ ε ∧
      ∀ Q : Pauli n × Pauli n, ‖decodeLindblad n k y Q - lam Q‖ ≤ ε) then (1 : ℝ≥0∞) else 0) =
      ffin11 n k lam ε := by
  funext y; unfold ffin11; rfl
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13 LindbladStructLearn.Mach.A1
variable {n k : ℕ}
lemma rec_unique (hn : 1 ≤ n) (jr jr' : ℕ) (hj : jr < Kc k n) (hj' : jr' < Kc k n)
    (hv : validD k (Dseq k n jr)) (hv' : validD k (Dseq k n jr'))
    (h : pairOf n k (Dseq k n jr) = pairOf n k (Dseq k n jr')) : jr = jr' :=
  Dseq_inj k n hn jr jr' hj hj'
    (code_unique _ _ (Dseq_inRange k n hn jr) hv (Dseq_inRange k n hn jr') hv' h)
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13 LindbladStructLearn.Mach.A1
variable {n k : ℕ}
lemma rec_exists (hn : 1 ≤ n) (Q : Pauli n × Pauli n) (hQ : (pairSupport Q).card ≤ k) :
    ∃ jr, jr < Kc k n ∧ validD k (Dseq k n jr) ∧ pairOf n k (Dseq k n jr) = Q := by
  obtain ⟨D, hD, hv, hp⟩ := exists_code (k := k) (by omega) Q hQ
  obtain ⟨jr, hjr, hag⟩ := Dseq_surj k n hn D hD
  refine ⟨jr, hjr, validD_congr hag hv, ?_⟩
  rw [pairOf_congr (s_le hD) hag, hp]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13 LindbladStructLearn.Mach.A1
variable {n k : ℕ}
lemma elH_eq (hn : 1 ≤ n) (H : MState) (a : Idx n k) (jr : ℕ) (hj : jr < Kc k n)
    (hv : validD k (Dseq k n jr)) (hp : pairOf n k (Dseq k n jr) = a.1) : elH k H a = Ehat k H jr := by
  classical
  have hh : ∃ jr, jr < Kc k n ∧ validD k (Dseq k n jr) ∧ pairOf n k (Dseq k n jr) = a.1 := ⟨jr, hj, hv, hp⟩
  unfold elH
  rw [dif_pos hh]
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec hh
  rw [rec_unique hn _ jr h1 hj h2 hv (by rw [h3, hp])]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13 LindbladStructLearn.Mach.A1
variable {n k : ℕ}
lemma Ehat_elOf (H : MState) (jr : ℕ) : Ehat k H jr = elOf k (H.core.ptrs 12) H jr := by
  unfold elOf rdC Ehat
  apply Complex.ext <;> simp [show recA k (H.core.ptrs 12) jr + 1 + 1 = recA k (H.core.ptrs 12) jr + 2 by ring]
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13 LindbladStructLearn.Mach.A1
variable {n k : ℕ}
open Classical in
set_option maxHeartbeats 16000000 in
theorem prob_main11 (hn : 1 ≤ n) (hk : 1 ≤ k) (g ε δ : ℝ) (hg : 0 < g) (hε : 0 < ε)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hεg : ε < g) (lam : Pauli n × Pauli n → ℂ) (hlam : IsLindbladParams lam)
    (hloc : IsKLocal k lam) (hB1 : b1Norm lam ≤ g) (d : ℕ) (hd : 1 ≤ d)
    (hdeg : ApproxDegLe (ε / (100 * 16 ^ k)) lam d)
    (h : 0 < (prmOf k n (T11 g ε) (c0K11 k / g) (eta11 k g ε d) δ).teta) (Cr : ℕ)
    (hN : ∀ v0, maxbp v0 n ≤ nbits (Kc k n) →
      roundCost n k (prmOf k n (T11 g ε) (c0K11 k / g) (eta11 k g ε d) δ) h v0 ≤ Cr)
    (N : ℕ) (hNt : Ntot11 k n d g ε δ Cr ≤ N) :
    1 - ENNReal.ofReal δ ≤ mass (prog11 k) n (fun τ => evolution (lindbladSuper lam) τ) N
      (goalInput n d g ε δ) (fun s => Halted s ∧ b1Norm (decodeLindblad n k s - lam) ≤ ε ∧
        ∀ Q : Pauli n × Pauli n, ‖decodeLindblad n k s Q - lam Q‖ ≤ ε) := by
  set t : ℝ := c0K11 k / g with htdef
  set η : ℝ := eta11 k g ε d with hηdef
  set T := T11 g ε with hTdef
  set evo : ℝ → Super (Qubits n) (Qubits n) := fun τ => evolution (lindbladSuper lam) τ with hevo
  set Prm := prmOf k n T t η δ with hPrm
  have hc0 := c0K11_pos hk
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ht : 0 < t := by rw [htdef]; positivity
  have htηe : t * η = (1 / 2) ^ T / (d * C1K11 k) := teta11 hk g ε hg d hd
  have htη : 0 < t * η := by rw [htηe]; have := one_le_C1K11 hk; positivity
  set f := ffin11 n k lam ε with hf
  have hfz : ∀ s, s.output = none → f s = 0 := ffin11_zero lam ε
  rw [mass_eq_wexp, ffin11_eq]
  
  obtain ⟨m0, x, d0r, hm0, xo, xd, x10, xI, x1, x2, x3, -⟩ := start_main11 k n d g ε δ hε hεg hd
  
  obtain ⟨HG, hmass, -, hfacts⟩ := phase1P (P := paux1_11 k) k n T (paux1_11_agrees k) (paux1_11_PRE k)
    (paux1_11_jmp71 k) (paux1_11_COPY k) (paux1_11_halt k) hk hn t η δ ht htη hδ evo (Mval k n t η δ) rfl x xo
    xd x10 xI x1 x2 x3
  set W1 := phase1Cost k n t η δ
  set mR := initCost11 k n (Kc k n) T + 1 + T * Br11 k n Cr with hmR
  have hsplit : Ntot11 k n d g ε δ Cr = (W1 + mR) + (50 + 10 * T) := by
    unfold Ntot11; rw [hmR]; ring
  have hmono := wexp_mono (n := n) (evo := evo) (prog11 k) f hfz (goalInput n d g ε δ) hNt
  refine le_trans ?_ hmono
  have hm0' : m0 ≤ 50 + 10 * T := hm0
  obtain ⟨d', hd'⟩ : ∃ d', Ntot11 k n d g ε δ Cr = (W1 + mR + d') + m0 := ⟨50 + 10 * T - m0, by omega⟩
  rw [hd', d0r.wexp]
  refine le_trans ?_ (wexp_mono (n := n) (evo := evo) (prog11 k) f hfz _ (Nat.le_add_right (W1 + mR) d'))
  
  have hsim := sim_wexp (n := n) (evo := evo) (prog11 k) aH 12 (aI11 k) (prog11_get_mod k).2.1 f hfz mR W1
    (setpc x (aPRE k)) (by simpa using xo)
  refine le_trans ?_ hsim
  have hlaw := wexp_of_mass (P := paux1_11 k) (n := n) (evo := evo) W1 (setpc x (aPRE k)) _ HG (hmass W1 le_rfl)
    (simG (n := n) (evo := evo) (prog11 k) aH (aI11 k) mR f)
  show _ ≤ wexp (paux1_11 k) n evo W1 (setpc x (aPRE k)) _
  rw [hlaw]
  
  have hm := m_pos k n T hn t η δ htη hδ hδ1
  set q : ℝ := Kc k n * (4 * Real.exp (-((3 * (t * η) / 8) ^ 2 * Prm.m / 48))) with hq
  have hTq : (T : ℝ) * q ≤ δ / 2 := rounds_tail k n T hn t η δ htη hδ hδ1
  have hΦ : IsChannel (evo t) := LindbladStructLearn.CPT.evolution_isChannel lam hlam t ht.le
  have hgood := phase1_good k n hn t η δ htη hδ hδ1 evo hΦ
  have hT0 : 1 ≤ T := T11_pos hε hεg
  have hpt : ∀ G : Fin (Mval k n t η δ) → Rd n, (∏ i, wtt evo t (G i).1 (G i).2) *
      (if ∀ jr < Kc k n, validD k (Dseq k n jr) →
        ‖tsum k n (Mval k n t η δ) G jr * (1 / (Mval k n t η δ : ℂ)) - locFourier (evo t) (pairOf n k (Dseq k n jr))‖ ≤ t * η / 8
        then ENNReal.ofReal (1 - T * q) else 0) ≤
      (∏ i, wtt evo t (G i).1 (G i).2) * simG (n := n) (evo := evo) (prog11 k) aH (aI11 k) mR f (HG G) := by
    intro G
    gcongr
    split_ifs with hG
    swap; · exact bot_le
    obtain ⟨f1, f2, -, f4⟩ := hfacts G
    have hS : simG (n := n) (evo := evo) (prog11 k) aH (aI11 k) mR f (HG G) =
        wexp (prog11 k) n evo mR (resume (aI11 k) (HG G)) f := by
      unfold simG; rw [if_pos ⟨by rw [f1.out]; rfl, f1.pc⟩]
    rw [hS]
    set el : Idx n k → ℂ := elH k (HG G) with hel
    have hel1 : ∀ jr < Kc k n, ∀ h : isIdxD k (Dseq k n jr),
        elOf k ((HG G).core.ptrs 12) (HG G) jr = el (idxOf hn jr h) := by
      intro jr hjr h
      rw [hel, elH_eq hn (HG G) _ jr hjr h.1 rfl, Ehat_elOf]
    have hel2 : ‖el - expVec t (toIdx lam)‖ ≤ t * η := by
      rw [pi_norm_le_iff_of_nonneg htη.le]
      intro a
      obtain ⟨jr, hjr, hv, hp⟩ := rec_exists hn a.1 a.2.2
      rw [Pi.sub_apply, hel, elH_eq hn (HG G) a jr hjr hv hp, f4 jr hjr hv, locFourier_expVec lam hloc t a]
      have := hG jr hjr hv
      rw [hp] at this
      refine this.trans ?_
      linarith
    obtain ⟨mi, V0, di, hmi, hD0⟩ := init_round11 hn hk Prm g ε d hd el (HG G) f1 rfl rfl hel1
    have hcI : initCost11 k n (Kc k n) (T11 g ε) = initCost11 k n (Kc k n) T := rfl
    rw [hcI] at hmi
    obtain ⟨M', hM'⟩ : ∃ M', mR = M' + mi := ⟨mR - mi, by omega⟩
    rw [hM', di.wexp]
    have hr := rounds_prob11 hn hk g ε δ hg hε hδ hδ1 hεg lam hlam hloc hB1 d hd hdeg h Cr hN el hel2
      (HG G).durations evo T 0 (by omega) hT0 (fun _ _ => 0) (fun i hi => absurd hi (by omega)) V0 hD0
    have hTT : (T : ℕ) * Br11 k n Cr ≤ M' := by omega
    exact hr.trans (wexp_mono (prog11 k) f hfz V0 hTT)
  refine le_trans ?_ (Finset.sum_le_sum (fun G _ => hpt G))
  
  have hTq0 : 0 ≤ 1 - (T : ℝ) * q := by linarith
  have e1 : ∀ G : Fin (Mval k n t η δ) → Rd n, (∏ i, wtt evo t (G i).1 (G i).2) *
      (if ∀ jr < Kc k n, validD k (Dseq k n jr) →
        ‖tsum k n (Mval k n t η δ) G jr * (1 / (Mval k n t η δ : ℂ)) - locFourier (evo t) (pairOf n k (Dseq k n jr))‖ ≤ t * η / 8
        then ENNReal.ofReal (1 - T * q) else 0) =
      ENNReal.ofReal (1 - T * q) * ((∏ i, wtt evo t (G i).1 (G i).2) *
      (if ∀ jr < Kc k n, validD k (Dseq k n jr) →
        ‖tsum k n (Mval k n t η δ) G jr * (1 / (Mval k n t η δ : ℂ)) - locFourier (evo t) (pairOf n k (Dseq k n jr))‖ ≤ t * η / 8
        then 1 else 0)) := by
    intro G; split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun G _ => e1 G), ← Finset.mul_sum]
  calc 1 - ENNReal.ofReal δ = ENNReal.ofReal (1 - δ) := by
        rw [ENNReal.ofReal_sub _ hδ.le, ENNReal.ofReal_one]
    _ ≤ ENNReal.ofReal ((1 - (T : ℝ) * q) * (1 - δ / 2)) := by
        apply ENNReal.ofReal_le_ofReal; nlinarith
    _ = ENNReal.ofReal (1 - (T : ℝ) * q) * ENNReal.ofReal (1 - δ / 2) := ENNReal.ofReal_mul hTq0
    _ ≤ _ := by gcongr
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

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13 LindbladStructLearn.Mach.A1
open Classical in
theorem _root_.solution :
    ∀ {n : ℕ} {k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (g ε δ : ℝ) (hg : 0 < g) (hε : 0 < ε)
    (hδ : 0 < δ) (hδ1 : δ < 1) (hεg : ε < g) (lam : Pauli n × Pauli n → ℂ) (hlam : IsLindbladParams lam)
    (hloc : IsKLocal k lam) (hB1 : b1Norm lam ≤ g) (d : ℕ) (hd : 1 ≤ d)
    (hdeg : ApproxDegLe (ε / (100 * 16 ^ k)) lam d)
    (h : 0 < (prmOf k n (T11 g ε) (c0K11 k / g) (eta11 k g ε d) δ).teta) (Cr : ℕ)
    (hN : ∀ v0, maxbp v0 n ≤ nbits (Kc k n) →
      roundCost n k (prmOf k n (T11 g ε) (c0K11 k / g) (eta11 k g ε d) δ) h v0 ≤ Cr)
    (N : ℕ) (hNt : Ntot11 k n d g ε δ Cr ≤ N),
    1 - ENNReal.ofReal δ ≤ mass (prog11 k) n (fun τ => evolution (lindbladSuper lam) τ) N
      (goalInput n d g ε δ) (fun s => Halted s ∧ b1Norm (decodeLindblad n k s - lam) ≤ ε ∧
        ∀ Q : Pauli n × Pauli n, ‖decodeLindblad n k s Q - lam Q‖ ≤ ε) :=
  @LindbladStructLearn.Mach.M11.prob_main11
end LindbladStructLearn.Mach.M11
