-- Prove2me | solution 1 for LindbladStructLearn.Mach.B.STEP_run
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:45:20.714911+00:00
-- url     : https://prove2.me/submissions/6fa11a5e-3e60-45f4-a377-34144b11815b

import Mathlib
import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
import Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
import Definitions.hex_c0.hex_ee.Def_LindbladStructLearn_Learner18
import Theorems.hex_70.hex_3b.Thm_LindbladStructLearn_Mach_B_INCEXC_run
import Theorems.hex_7a.hex_a1.Thm_LindbladStructLearn_Mach_B_LEAFC_run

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
lemma Placed.right {base : ℕ} {l1 l2 : List Instr} (h : Placed P base (l1 ++ l2)) :
    Placed P (base + l1.length) l2 := by
  intro i hi
  rw [add_assoc, h (l1.length + i) (by simp; omega), List.getElem?_append_right (by omega)]
  simp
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
lemma FrP.mono {s t : MState} {S S' : Set ℕ} (h : FrP s t S) (hS : S ⊆ S') : FrP s t S' :=
  ⟨h.intMem, h.mem, h.regs, fun q hq => h.ptrs q (fun h' => hq (hS h')), h.output, h.durations⟩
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
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
variable {adj}
lemma card_nbhd_le (Δ : ℕ) {C T : Finset V} (hdeg : ∀ i ∈ C, ((T.filter (adj i)).erase i).card ≤ Δ) :
    (nbhd adj C T \ C).card ≤ Δ * C.card := by
  have hsub : nbhd adj C T \ C ⊆ C.biUnion (fun i => (T.filter (adj i)).erase i) := by
    intro j hj
    rw [Finset.mem_sdiff] at hj
    rcases (Finset.mem_filter.1 hj.1).2 with h | ⟨a, ha, hab⟩
    · exact absurd h hj.2
    · refine Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_erase.2 ⟨?_, ?_⟩⟩
      · rintro rfl; exact hj.2 ha
      · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hj.1).1, hab⟩
  calc (nbhd adj C T \ C).card ≤ (C.biUnion (fun i => (T.filter (adj i)).erase i)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ i ∈ C, ((T.filter (adj i)).erase i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ C, Δ := Finset.sum_le_sum hdeg
    _ = Δ * C.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
end LindbladStructLearn.Gibbs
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
lemma sitesL_congr (im im' : ℤ → ℤ) (q W : ℤ) (h : ∀ a, a < W → im a = im' a) (hq : q < W)
    (hr : ∀ r : ℕ, r < (im q).toNat → q + 1 + r < W) : sitesL im q = sitesL im' q := by
  rw [sitesL_eq, sitesL_eq, ← h q hq]
  refine List.map_congr_left fun r hr' => ?_
  exact h _ (hr r (List.mem_range.1 hr'))
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma RecBelow_congr {im im' : ℤ → ℤ} {k : ℕ} {q W : ℤ} (h : ∀ a < W, im a = im' a)
    (hq : RecBelow im k q W) : RecBelow im' k q W := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  have e := h q (by omega)
  exact ⟨by omega, by omega, h3, h4⟩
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
lemma siteEnt_eq (im : ℤ → ℤ) (SC SB x : ℤ) :
    siteEnt im SC SB x = (List.range (im (SC + x)).toNat).map (fun j : ℕ => im (im (SB + x) + j)) := by
  unfold siteEnt; simp [List.flatMap_singleton', List.map_map, Function.comp_def]; rw [fm_eq, List.map_map]; rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma siteEnt_congr (im im' : ℤ → ℤ) (SC SB x : ℤ) (h1 : im (SC + x) = im' (SC + x))
    (h2 : im (SB + x) = im' (SB + x))
    (h3 : ∀ j : ℤ, 0 ≤ j → j < im (SC + x) → im (im (SB + x) + j) = im' (im (SB + x) + j)) :
    siteEnt im SC SB x = siteEnt im' SC SB x := by
  rw [siteEnt_eq, siteEnt_eq, ← h1, ← h2]
  refine List.map_congr_left fun j hj => h3 j (by omega) ?_
  have := List.mem_range.1 hj; omega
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
open LindbladStructLearn.Gibbs (St)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma FrameAt_congr {im im' : ℤ → ℤ} {fr : ℤ} {m B : ℕ} {σ : St ℤ} (hc : CapOK m B σ)
    (h : ∀ a, fr ≤ a → a < fr + (3 + m + 2 * B : ℕ) → im' a = im a) (hF : FrameAt im fr (3 + m) (3 + m + B) σ) :
    FrameAt im' fr (3 + m) (3 + m + B) σ := by
  obtain ⟨h1, h2, h3⟩ := hc
  refine ⟨?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [h fr le_rfl (by push_cast; omega)]; exact hF.lc
  · rw [h _ (by omega) (by push_cast; omega)]; exact hF.lf
  · rw [h _ (by omega) (by push_cast; omega)]; exact hF.le
  · rw [h _ (by omega) (by push_cast; omega)]; exact hF.c i hi
  · rw [h _ (by omega) (by push_cast; omega)]; exact hF.f i hi
  · rw [h _ (by omega) (by push_cast; omega)]; exact hF.e i hi
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Gibbs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux LindbladStructLearn.FourierAux
variable {n : ℕ} {ι : Type*} [DecidableEq ι]
lemma sitesL_congr {im im' : ℤ → ℤ} {k : ℕ} {q W : ℤ} (h : ∀ a < W, im a = im' a)
    (hq : Mach.B.RecBelow im k q W) : Mach.B.sitesL im q = Mach.B.sitesL im' q := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  rw [Mach.B.sitesL_eq, Mach.B.sitesL_eq, ← h q (by omega)]
  refine List.map_congr_left fun r hr => ?_
  have := List.mem_range.1 hr
  exact h _ (by omega)
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj] {T : Finset V} {root : V} {b : ℕ}
lemma dstep_leaf (newL : St V → V → List V) (g : Finset V → ℂ) (σ : St V) (rest : List (St V)) (a : ℂ)
    (hl : σ.F = [] ∨ σ.C.length = b) : dstep b newL g (σ :: rest, a) = (rest, a + g σ.C.toFinset) := by
  simp only [dstep, if_pos hl]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Gibbs
open scoped BigOperators
variable {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj] {T : Finset V} {root : V} {b : ℕ}
lemma dstep_split (newL : St V → V → List V) (g : Finset V → ℂ) (σ : St V) (rest : List (St V)) (a : ℂ)
    (f : V) (Ft : List V) (hF : σ.F = f :: Ft) (hb : σ.C.length ≠ b) :
    dstep b newL g (σ :: rest, a) = (incS σ f (newL σ f) :: excS σ f :: rest, a) := by
  have hnl : ¬(σ.F = [] ∨ σ.C.length = b) := by
    rintro (h | h)
    · rw [hF] at h; exact List.cons_ne_nil _ _ h
    · exact hb h
  simp only [dstep, if_neg hnl]
  rw [hF]
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma Runs.sq_append {Q R : MState → Prop} {c1 c2 : ℕ} :
    ∀ (l1 l2 : List Stmt2) (s : MState), l1 ≠ [] → l2 ≠ [] → Runs (sq l1) s R c1 →
      (∀ s', R s' → Runs (sq l2) s' Q c2) → Runs (sq (l1 ++ l2)) s Q (c1 + c2) := by
  intro l1
  induction l1 generalizing c1 with
  | nil => intro _ _ h; exact absurd rfl h
  | cons a t ih =>
    intro l2 s _ h2 ha hb
    cases t with
    | nil =>
      obtain ⟨b, l2', rfl⟩ := List.exists_cons_of_ne_nil h2
      exact Runs.seq ha hb
    | cons b t' =>
      obtain ⟨s', m, he, hm, hR⟩ := ha
      cases he with
      | seq he1 he2 =>
        rename_i s1 m1 m2
        obtain ⟨s'', m', he', hm', hQ⟩ := ih (c1 := m2) l2 s1 (List.cons_ne_nil _ _) h2 ⟨s', m2, he2, le_rfl, hR⟩ hb
        exact ⟨s'', m1 + m', Exec2.seq he1 he', by omega, hQ⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma Runs.sq_append_le {Q R : MState → Prop} {c1 c2 c : ℕ} (l1 l2 : List Stmt2) (s : MState)
    (h1 : l1 ≠ []) (h2 : l2 ≠ []) (ha : Runs (sq l1) s R c1) (hb : ∀ s', R s' → Runs (sq l2) s' Q c2)
    (hc : c1 + c2 ≤ c) : Runs (sq (l1 ++ l2)) s Q c :=
  (Runs.sq_append l1 l2 s h1 h2 ha hb).mono (fun _ h => h) hc
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma gb_cons_succ (a : ℤ) (L : List ℤ) (i : ℕ) : (a :: L)[i + 1]! = L[i]! := by
  simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ)
lemma siteEnt_congrW {im im' : ℤ → ℤ} {W SC SB x : ℤ} (h : ∀ a < W, im a = im' a) (h1 : SC + x < W)
    (h2 : SB + x < W) (h3 : ∀ j : ℤ, 0 ≤ j → j < im (SC + x) → im (SB + x) + j < W) :
    siteEnt im SC SB x = siteEnt im' SC SB x :=
  siteEnt_congr im im' SC SB x (h _ h1) (h _ h2) (fun j hj0 hj1 => h _ (h3 j hj0 hj1))
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ)
lemma newLm_congr {im im' : ℤ → ℤ} {W : ℤ} (h : ∀ a < W, im a = im' a) (k : ℕ) (rA SC SB : ℤ)
    (C F E : List ℤ) (f : ℤ) (hq : RecBelow im k (recOf rA f) W)
    (hx : ∀ x ∈ sitesL im (recOf rA f), SC + x < W ∧ SB + x < W ∧
      ∀ j : ℤ, 0 ≤ j → j < im (SC + x) → im (SB + x) + j < W) :
    newLm im rA SC SB C F E f = newLm im' rA SC SB C F E f := by
  unfold newLm
  rw [← LindbladStructLearn.Gibbs.sitesL_congr h hq]
  apply List.foldl_ext
  intro acc x hx'
  rw [siteEnt_congrW h (hx x hx').1 (hx x hx').2.1 (hx x hx').2.2]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ)
lemma recOf_mem (rA : ℤ) (S : List ℤ) (f : ℤ) (hf : f ∈ insert (0 : ℤ) S.toFinset) : recOf rA f ∈ rA :: S := by
  unfold recOf
  split_ifs with h
  · exact List.mem_cons_self
  · rcases Finset.mem_insert.1 hf with h' | h'
    · exact absurd h' h
    · exact List.mem_cons_of_mem _ (List.mem_toFinset.1 h')
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ)
lemma sitesL_length (im : ℤ → ℤ) (q : ℤ) : (sitesL im q).length = (im q).toNat := by
  simp [sitesL]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ)
lemma siteEnt_length (im : ℤ → ℤ) (SC SB x : ℤ) : (siteEnt im SC SB x).length = (im (SC + x)).toNat := by
  simp [siteEnt]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ)
lemma deg_adjZ {n : ℕ} (im : ℤ → ℤ) (k d : ℕ) (rA SC SB : ℤ) (S : List ℤ) (hS0 : ∀ q ∈ S, 0 < q)
    (hrecK : ∀ q ∈ rA :: S, 0 ≤ im q ∧ im q ≤ k)
    (hsite : ∀ q ∈ rA :: S, ∀ x ∈ sitesL im q, 0 ≤ x ∧ x < n)
    (hidx : ∀ x : ℤ, 0 ≤ x → x < n → ∀ t, t ∈ siteEnt im SC SB x ↔ t ∈ S ∧ x ∈ sitesL im t)
    (hcnt : ∀ x : ℤ, 0 ≤ x → x < n → 0 ≤ im (SC + x) ∧ im (SC + x) ≤ d) :
    ∀ i ∈ insert (0 : ℤ) S.toFinset,
      (((insert (0 : ℤ) S.toFinset).filter (adjZ im rA i)).erase i).card ≤ k * d + 1 := by
  intro i hi
  have hri := recOf_mem rA S i hi
  set Ls := (sitesL im (recOf rA i)).flatMap (siteEnt im SC SB) with hLs
  have hsub : (((insert (0 : ℤ) S.toFinset).filter (adjZ im rA i)).erase i) ⊆ insert 0 Ls.toFinset := by
    intro j hj
    obtain ⟨_, hj⟩ := Finset.mem_erase.1 hj
    obtain ⟨hjT, s, hs1, hs2⟩ := Finset.mem_filter.1 hj
    rcases Finset.mem_insert.1 hjT with rfl | hjS
    · exact Finset.mem_insert_self _ _
    · have hjS' := List.mem_toFinset.1 hjS
      have hj0 : j ≠ 0 := (hS0 j hjS').ne'
      rw [recOf, if_neg hj0] at hs2
      obtain ⟨h0, hn⟩ := hsite _ hri s hs1
      exact Finset.mem_insert_of_mem
        (List.mem_toFinset.2 (List.mem_flatMap.2 ⟨s, hs1, (hidx s h0 hn j).2 ⟨hjS', hs2⟩⟩))
  have hlen : Ls.length ≤ k * d := by
    rw [hLs, List.length_flatMap]
    have h1 : ∀ x ∈ (sitesL im (recOf rA i)).map (fun x => (siteEnt im SC SB x).length), x ≤ d := by
      intro x hx
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
      obtain ⟨h0, hn⟩ := hsite _ hri s hs
      rw [siteEnt_length]
      have := hcnt s h0 hn
      omega
    have h2 := List.sum_le_card_nsmul _ d h1
    rw [List.length_map, sitesL_length, smul_eq_mul] at h2
    have h3 : (im (recOf rA i)).toNat ≤ k := by have := hrecK _ hri; omega
    calc _ ≤ (im (recOf rA i)).toNat * d := h2
      _ ≤ k * d := Nat.mul_le_mul_right _ h3
  calc _ ≤ (insert 0 Ls.toFinset).card := Finset.card_le_card hsub
    _ ≤ Ls.toFinset.card + 1 := Finset.card_insert_le _ _
    _ ≤ Ls.length + 1 := by have := List.toFinset_card_le Ls; omega
    _ ≤ k * d + 1 := by omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ)
lemma capOK_of_good {V : Type*} [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj] {T : Finset V} {r : V}
    {m Δ : ℕ} (hdeg : ∀ i ∈ T, ((T.filter (adj i)).erase i).card ≤ Δ) {σ : St V}
    (hg : Good adj T r m σ) (hE : σ.E.Nodup) :
    σ.C.length ≤ m ∧ σ.F.length ≤ m * (Δ + 1) ∧ σ.E.length ≤ m * (Δ + 1) := by
  have hC := hg.len
  have hdegC : ∀ i ∈ σ.C.toFinset, ((T.filter (adj i)).erase i).card ≤ Δ := fun i hi => hdeg i (hg.sub hi)
  have hb := LindbladStructLearn.Gibbs.card_nbhd_le (adj := adj) Δ hdegC
  have hCc : σ.C.toFinset.card ≤ m := (List.toFinset_card_le _).trans hC
  have hFE := hg.bdry
  have hF : σ.F.length = σ.F.toFinset.card := (List.toFinset_card_of_nodup hg.nodupF).symm
  have hE' : σ.E.length = σ.E.toFinset.card := (List.toFinset_card_of_nodup hE).symm
  have hFs : σ.F.toFinset.card ≤ Δ * σ.C.toFinset.card := by
    rw [← hFE] at hb; exact (Finset.card_le_card Finset.subset_union_left).trans hb
  have hEs : σ.E.toFinset.card ≤ Δ * σ.C.toFinset.card := by
    rw [← hFE] at hb; exact (Finset.card_le_card Finset.subset_union_right).trans hb
  have hm : Δ * σ.C.toFinset.card ≤ m * (Δ + 1) := by nlinarith
  exact ⟨hC, by omega, by omega⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ)
lemma LEAFcost_mono (k : ℕ) {l l' : ℕ} (m : ℕ) (h : l ≤ l') : LEAFcost k l m ≤ LEAFcost k l' m := by
  have h2 : 2 ^ l ≤ 2 ^ l' := Nat.pow_le_pow_right (by norm_num) h
  unfold LEAFcost TMcost
  simp only []
  gcongr
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ)
lemma LEAFi_mono (k : ℕ) {l l' : ℕ} (h : l ≤ l') : LEAFi k l ≤ LEAFi k l' := by
  have h2 : 2 ^ l ≤ 2 ^ l' := Nat.pow_le_pow_right (by norm_num) h
  unfold LEAFi
  gcongr
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma LEAFp_rng : ∀ q ∈ LEAFp, 500 ≤ q ∧ q < 700 := by
  intro q hq
  simp only [LEAFp, UNIp, LTBp, BTp, REGp, CSp, TGSGp, RBp, TTp, CFp, MOBp, TMPtrs, mainPtrs, qPtrs,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hq
  omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma NEWLp_rng : ∀ q ∈ NEWLp, 716 ≤ q ∧ q ≤ 735 := by
  intro q hq
  simp only [NEWLp, Finset.mem_insert, Finset.mem_singleton] at hq
  omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma DFSp_rng : ∀ q ∈ DFSp, (500 ≤ q ∧ q < 700) ∨ (709 ≤ q ∧ q ≤ 749) := by
  intro q hq
  simp only [DFSp, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with (h | h) | h
  · exact Or.inl (LEAFp_rng q h)
  · have := NEWLp_rng q h; omega
  · omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma notDFSp {q : ℕ} (h : q < 500 ∨ (700 ≤ q ∧ q < 709)) : q ∉ DFSp := fun hq => by
  have := DFSp_rng q hq; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma LCp_sub : ∀ q, q ∉ DFSp → q ∉ LCp := by
  intro q hq h; apply hq
  simp only [LCp, DFSp, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h ⊢
  rcases h with h | h
  · exact Or.inl (Or.inl h)
  · right; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma INCp_sub : ∀ q, q ∉ DFSp → q ∉ INCp := by
  intro q hq h; apply hq
  simp only [INCp, GCPp, DFSp, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h ⊢
  rcases h with (h | h) | h
  · exact Or.inl (Or.inr h)
  · right; omega
  · right; omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma notDFSr {q : ℕ} (h : q ∉ DFSr) : q ∉ LEAFr ∧ q ≠ 700 ∧ q ≠ 701 := by
  simp only [DFSr, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at h
  exact h
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma StackAt_head {im : ℤ → ℤ} {STK : ℤ} {m B : ℕ} {σ : St ℤ} {rest : List (St ℤ)}
    (h : StackAt im STK m B (σ :: rest)) :
    FrameAt im (STK + (rest.length : ℤ) * ((3 + m + 2 * B : ℕ) : ℤ)) (3 + m) (3 + m + B) σ := by
  have := h 0 (by simp)
  simpa using this
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma StackAt_tail {im : ℤ → ℤ} {STK : ℤ} {m B : ℕ} {σ : St ℤ} {rest : List (St ℤ)}
    (h : StackAt im STK m B (σ :: rest)) : StackAt im STK m B rest := by
  intro i hi
  have := h (i + 1) (by simp; omega)
  simp only [List.length_cons, List.getElem_cons_succ] at this
  convert this using 3
  omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma StackAt_congr {im im' : ℤ → ℤ} {STK : ℤ} {m B : ℕ} {stk : List (St ℤ)}
    (hc : ∀ τ ∈ stk, CapOK m B τ)
    (h : ∀ a, STK ≤ a → a < STK + (stk.length : ℤ) * ((3 + m + 2 * B : ℕ) : ℤ) → im' a = im a)
    (hS : StackAt im STK m B stk) : StackAt im' STK m B stk := by
  intro i hi
  refine FrameAt_congr (hc _ (List.getElem_mem hi)) (fun a h1 h2 => h a ?_ ?_) (hS i hi)
  · have : (0 : ℤ) ≤ ((stk.length - 1 - i : ℕ) : ℤ) * ((3 + m + 2 * B : ℕ) : ℤ) := by positivity
    omega
  · have e : ((stk.length - 1 - i : ℕ) : ℤ) + 1 ≤ stk.length := by omega
    have := mul_le_mul_of_nonneg_right e (by positivity : (0 : ℤ) ≤ ((3 + m + 2 * B : ℕ) : ℤ))
    nlinarith
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma StackAt_push2 {im : ℤ → ℤ} {STK : ℤ} {m B : ℕ} {τ1 τ2 : St ℤ} {rest : List (St ℤ)}
    (hS : StackAt im STK m B rest)
    (h2 : FrameAt im (STK + (rest.length : ℤ) * ((3 + m + 2 * B : ℕ) : ℤ)) (3 + m) (3 + m + B) τ2)
    (h1 : FrameAt im (STK + ((rest.length : ℤ) + 1) * ((3 + m + 2 * B : ℕ) : ℤ)) (3 + m) (3 + m + B) τ1) :
    StackAt im STK m B (τ1 :: τ2 :: rest) := by
  intro i hi
  match i, hi with
  | 0, _ => simpa [add_comm] using h1
  | 1, _ => simpa using h2
  | j + 2, hj =>
    have := hS j (by simp at hj; omega)
    simp only [List.getElem_cons_succ]
    convert this using 3
    simp only [List.length_cons]
    omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma SP_noLoop : (sq SP).NoLoop := by simp [SP, sq, Stmt2.NoLoop, Plain]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma SP_steps (y : MState) : (sq SP).steps y ≤ 14 :=
  (Stmt2.steps_le_msteps _ y).trans (by simp [SP, sq, Stmt2.msteps])
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval)
attribute [local simp] ps pcp pin pde pad psb ild ist rld rst rcn rad rsu rmu rdi skp
lemma SP_fin (y : MState) :
    let u := (sq SP).fin y
    let fr := y.core.ptrs 710 - y.core.ptrs 704
    u.intMem = y.intMem ∧ u.core.mem = y.core.mem ∧ u.core.regs = y.core.regs ∧ u.output = y.output ∧
    u.durations = y.durations ∧
    (∀ q, q ≠ 709 → q ≠ 710 → q ≠ 740 → q ≠ 741 → q ≠ 742 → q ≠ 743 → q ≠ 744 → q ≠ 745 → q ≠ 746 →
      u.core.ptrs q = y.core.ptrs q) ∧
    u.core.ptrs 709 = y.core.ptrs 709 - 1 ∧ u.core.ptrs 710 = fr ∧ u.core.ptrs 741 = y.intMem fr ∧
    u.core.ptrs 743 = y.intMem (fr + 1) ∧ u.core.ptrs 745 = y.intMem (fr + 1 + 1) ∧
    u.core.ptrs 740 = fr + 1 + 1 + 1 ∧ u.core.ptrs 742 = fr + y.core.ptrs 712 ∧
    u.core.ptrs 744 = fr + y.core.ptrs 713 := by
  intro u fr
  have E : u = (sq SP).fin y := rfl
  simp only [SP, sq, Stmt2.fin, pde, psb, ild, pcp, pin, pad] at E
  simp [ains, Function.update_apply] at E
  rw [E]
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun q a b c d e f g h i => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (try simp [Function.update_apply, *])
  all_goals rfl
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval Wt Tm recP)
lemma n600r : (600 : ℕ) ∉ LEAFr := by simp [LEAFr, MOBr, TMRegs, mainRegs, qRegs]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval Wt Tm recP)
lemma n709LC : (709 : ℕ) ∉ LCp := by
  intro h; simp only [LCp, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h
  · have := LEAFp_rng _ h; omega
  · omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval Wt Tm recP)
lemma n710LC : (710 : ℕ) ∉ LCp := by
  intro h; simp only [LCp, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h
  · have := LEAFp_rng _ h; omega
  · omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval Wt Tm recP)
variable {s0 : MState} {n k d m : ℕ} {rA SC SB LCb NLb W STK : ℤ} {β : ℝ} {S : List ℤ}
lemma DH.recK (H : DH s0 n k d m rA SC SB LCb NLb W STK β S) :
    ∀ q ∈ rA :: S, 0 ≤ s0.intMem q ∧ s0.intMem q ≤ k := fun q hq => by
  obtain ⟨⟨h1, h2, -, -⟩, -⟩ := H.hrec q hq; exact ⟨h1, h2⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval Wt Tm recP)
variable {s0 : MState} {n k d m : ℕ} {rA SC SB LCb NLb W STK : ℤ} {β : ℝ} {S : List ℤ}
lemma DH.deg (H : DH s0 n k d m rA SC SB LCb NLb W STK β S) :
    ∀ i ∈ insert (0 : ℤ) S.toFinset,
      (((insert (0 : ℤ) S.toFinset).filter (adjZ s0.intMem rA i)).erase i).card ≤ k * d + 1 :=
  deg_adjZ (n := n) s0.intMem k d rA SC SB S H.hS0 H.recK H.hsite H.hidx H.hcnt
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval Wt Tm recP)
variable {s0 : MState} {n k d m : ℕ} {rA SC SB LCb NLb W STK : ℤ} {β : ℝ} {S : List ℤ}
lemma DH.cap (H : DH s0 n k d m rA SC SB LCb NLb W STK β S) {σ : St ℤ}
    (h : Good (adjZ s0.intMem rA) (insert 0 S.toFinset) 0 m σ ∧ PrS σ) : CapOK m (capB k d m) σ := by
  obtain ⟨c1, c2, c3⟩ := capOK_of_good H.deg h.1 h.2.2
  have e : m * (k * d + 1 + 1) = capB k d m := by unfold capB; ring
  rw [e] at c2 c3
  exact ⟨c1, c2, c3⟩
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval Wt Tm recP)
variable {s0 : MState} {n k d m : ℕ} {rA SC SB LCb NLb W STK : ℤ} {β : ℝ} {S : List ℤ}
lemma DH.memS (H : DH s0 n k d m rA SC SB LCb NLb W STK β S) {σ : St ℤ} {Ct : List ℤ}
    (h : Good (adjZ s0.intMem rA) (insert 0 S.toFinset) 0 m σ) (hC : σ.C = 0 :: Ct) :
    ∀ q ∈ rA :: Ct, q ∈ rA :: S := by
  intro q hq
  rcases List.mem_cons.1 hq with rfl | hq
  · exact List.mem_cons_self
  · have hnd := h.nodupC; rw [hC] at hnd
    have hq0 : q ≠ 0 := fun e => (List.nodup_cons.1 hnd).1 (e ▸ hq)
    have hT := h.sub (List.mem_toFinset.2 (by rw [hC]; exact List.mem_cons_of_mem _ hq))
    rcases Finset.mem_insert.1 hT with e | e
    · exact absurd e hq0
    · exact List.mem_cons_of_mem _ (List.mem_toFinset.1 e)
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval Wt Tm recP)
theorem STEP_leaf {s0 : MState} {n k d m : ℕ} {rA SC SB LCb NLb W STK : ℤ} {β : ℝ} {S : List ℤ}
    (H : DH s0 n k d m rA SC SB LCb NLb W STK β S) (σ : St ℤ) (rest : List (St ℤ)) (a : ℂ) (y : MState)
    (hP : PInv s0 k d m LCb W STK σ rest a y)
    (hgσ : Good (adjZ s0.intMem rA) (insert 0 S.toFinset) 0 m σ ∧ PrS σ)
    (hgr : ∀ τ ∈ rest, Good (adjZ s0.intMem rA) (insert 0 S.toFinset) 0 m τ ∧ PrS τ) :
    Runs LEAFC y (fun u => MInv s0 k d m LCb W STK rest (a + gF n s0.intMem s0.core.mem k β rA m σ.C.toFinset) u)
      (LEAFcost k m m + 7 * m + 12) := by
  obtain ⟨yo, yd, yp, yr, yi, ym, y709, y710, y740, y741, y742, y743, y744, y745, hfr, hrest, yacc⟩ := hP
  obtain ⟨Ct, hCt⟩ := hgσ.2.1
  have hm1 := H.hm
  have hlen : Ct.length + 1 ≤ m := by have := hgσ.1.len; rw [hCt] at this; simpa using this
  have hmS := H.memS hgσ.1 hCt
  have hnd := hgσ.1.nodupC; rw [hCt] at hnd
  set B := capB k d m with hB
  set FS : ℤ := ((3 + m + 2 * B : ℕ) : ℤ) with hFS
  have hFS0 : (0 : ℤ) ≤ (rest.length : ℤ) * FS := by positivity
  have hLi := LEAFi_mono k (show Ct.length ≤ m by omega)
  have hLi' : (LEAFi k Ct.length : ℤ) ≤ LEAFi k m := by exact_mod_cast hLi
  have hWS := H.hWS
  have hLN := H.hLN
  have hNW := H.hNW
  have hkd : (0 : ℤ) ≤ k * d := by positivity
  have hp : ∀ q, q < 500 ∨ (700 ≤ q ∧ q < 709) → y.core.ptrs q = s0.core.ptrs q :=
    fun q hq => yp q (notDFSp hq)
  have hL := LEAFC_run (n := n) y k m (y.core.ptrs 710) rA LCb W β Ct s0.intMem s0.core.mem y740
    (by rw [y741, hCt]; simp) (by rw [hp 707 (by omega), H.h707]) (by rw [hp 700 (by omega), H.h700])
    (by rw [hp 706 (by omega), H.h706]) (by rw [hp 703 (by omega), H.h703])
    (by rw [hp 10 (by omega), H.h10]) (by rw [hp 11 (by omega), H.h11]) (by rw [hp 18 (by omega), H.h18])
    (by rw [hp 45 (by omega), H.h45]) (by rw [hp 46 (by omega), H.h46]) (by rw [hp 47 (by omega), H.h47])
    (by rw [yr 600 (by simp [DFSr, n600r]), H.h600r])
    (fun i hi => by
      have := hfr.c (i + 1) (by rw [hCt]; simp; omega)
      rw [hCt, gb_cons_succ] at this
      rw [← this]; congr 1; push_cast; ring)
    ⟨H.h36, by omega, by omega⟩ yi ym H.hTab (List.nodup_cons.1 hnd).2 (List.nodup_cons.1 hnd).1
    (fun q hq => H.hrec q (hmS q hq)) (fun q hq => H.hsite q (hmS q hq)) (fun q hq => H.hlet q (hmS q hq))
  refine (hL.mono (fun u hu => ?_) (by
    have := LEAFcost_mono k m (show Ct.length ≤ m by omega); omega))
  obtain ⟨uo, ud, up, ur, ui, um, uv⟩ := hu
  refine ⟨by rw [uo, yo], by rw [ud, yd], fun q hq => by rw [up q (LCp_sub q hq), yp q hq],
    fun q hq => by
      obtain ⟨h1, h2, h3⟩ := notDFSr hq
      rw [ur q h1 h2 h3, yr q hq],
    fun a ha => by rw [ui a (Or.inl ha), yi a ha], fun a ha => by rw [um a (Or.inl ha), ym a ha],
    by rw [up 709 n709LC, y709], by rw [up 710 n710LC, y710],
    StackAt_congr (fun τ hτ => H.cap (hgr τ hτ)) (fun a h1 _ => ui a (Or.inr (by omega))) hrest, ?_⟩
  rw [uv, yacc]
  simp only [gF, hCt]
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval Wt Tm recP)
lemma n712 : (712 : ℕ) ∉ DFSp := by
  intro h; simp only [DFSp, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with (h | h) | h
  · have := LEAFp_rng _ h; omega
  · have := NEWLp_rng _ h; omega
  · omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval Wt Tm recP)
lemma n713 : (713 : ℕ) ∉ DFSp := by
  intro h; simp only [DFSp, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with (h | h) | h
  · have := LEAFp_rng _ h; omega
  · have := NEWLp_rng _ h; omega
  · omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval Wt Tm recP)
theorem STEP_inc {s0 : MState} {n k d m : ℕ} {rA SC SB LCb NLb W STK : ℤ} {β : ℝ} {S : List ℤ}
    (H : DH s0 n k d m rA SC SB LCb NLb W STK β S) (σ : St ℤ) (rest : List (St ℤ)) (a : ℂ) (y : MState)
    (hP : PInv s0 k d m LCb W STK σ rest a y) (f : ℤ) (Ft : List ℤ) (hF : σ.F = f :: Ft)
    (hgσ : Good (adjZ s0.intMem rA) (insert 0 S.toFinset) 0 m σ ∧ PrS σ)
    (hgr : ∀ τ ∈ rest, Good (adjZ s0.intMem rA) (insert 0 S.toFinset) 0 m τ ∧ PrS τ)
    (hgi : Good (adjZ s0.intMem rA) (insert 0 S.toFinset) 0 m (incS σ f (nLf s0.intMem rA SC SB σ f)) ∧
      PrS (incS σ f (nLf s0.intMem rA SC SB σ f)))
    (hge : Good (adjZ s0.intMem rA) (insert 0 S.toFinset) 0 m (excS σ f) ∧ PrS (excS σ f)) :
    Runs INCEXC y (fun u => MInv s0 k d m LCb W STK
      (incS σ f (nLf s0.intMem rA SC SB σ f) :: excS σ f :: rest) a u)
      (NEWLc k d m + 14 * frameS k d m + 60) := by
  obtain ⟨yo, yd, yp, yr, yi, ym, y709, y710, y740, y741, y742, y743, y744, y745, hfr, hrest, yacc⟩ := hP
  have hm1 := H.hm
  have hWS := H.hWS
  have hLN := H.hLN
  have hNW := H.hNW
  have h36 := H.h36
  have hkd : (0 : ℤ) ≤ k * d := by positivity
  have hLi : (0 : ℤ) ≤ LEAFi k m := by positivity
  have hFS0 : (0 : ℤ) ≤ (rest.length : ℤ) * ((3 + m + 2 * capB k d m : ℕ) : ℤ) := by positivity
  have hp : ∀ q, q < 500 ∨ (700 ≤ q ∧ q < 709) → y.core.ptrs q = s0.core.ptrs q :=
    fun q hq => yp q (notDFSp hq)
  have hfT : f ∈ insert (0 : ℤ) S.toFinset := by
    have h1 : f ∈ σ.F.toFinset ∪ σ.E.toFinset :=
      Finset.mem_union_left _ (List.mem_toFinset.2 (by rw [hF]; exact List.mem_cons_self))
    rw [hgσ.1.bdry] at h1
    exact (Finset.mem_filter.1 (Finset.mem_sdiff.1 h1).1).1
  have hrf := recOf_mem rA S f hfT
  obtain ⟨⟨r1, r2, r3, r4⟩, r5⟩ := H.hrec _ hrf
  have hRy : RecBelow y.intMem k (recOf rA f) LCb :=
    RecBelow_congr (fun a ha => (yi a ha).symm) (H.hrec _ hrf).1
  have hsitesy : sitesL y.intMem (recOf rA f) = sitesL s0.intMem (recOf rA f) :=
    LindbladStructLearn.Gibbs.sitesL_congr (fun a ha => yi a ha) hRy
  have hx : ∀ x ∈ sitesL y.intMem (recOf rA f), SC + x < LCb ∧ SB + x < LCb ∧
      ∀ j : ℤ, 0 ≤ j → j < y.intMem (SC + x) → y.intMem (SB + x) + j < LCb := by
    intro x hx
    rw [hsitesy] at hx
    obtain ⟨x0, xn⟩ := H.hsite _ hrf x hx
    obtain ⟨b1, b2, -, b4⟩ := H.hidxB x x0 xn
    refine ⟨b1, b2, fun j hj0 hj1 => ?_⟩
    rw [yi _ b1] at hj1
    rw [yi _ b2]
    exact b4 j hj0 hj1
  have eL : newLm y.intMem rA SC SB σ.C σ.F σ.E f = nLf s0.intMem rA SC SB σ f :=
    newLm_congr (fun a ha => yi a ha) k rA SC SB σ.C σ.F σ.E f hRy hx
  have hI := INCEXC_run y k d m (capB k d m) (y.core.ptrs 710) rA SC SB NLb σ f Ft hF rfl
    (by rw [hp 704 (by omega), H.h704]; rfl) (by rw [yp 712 n712, H.h712])
    (by rw [yp 713 n713, H.h713]) y740 y741 y742 y743 y744 y745
    (by rw [hp 700 (by omega), H.h700]) (by rw [hp 701 (by omega), H.h701]) (by rw [hp 702 (by omega), H.h702])
    (by rw [hp 708 (by omega), H.h708]) (by rw [hp 10 (by omega), H.h10]) hfr
    (by rw [eL]; exact H.cap hgi) (H.cap hge)
    (by rw [yi _ (by omega)]; exact ⟨r1, r2⟩)
    (fun x hx' => by
      rw [hsitesy] at hx'
      obtain ⟨x0, xn⟩ := H.hsite _ hrf x hx'
      rw [yi _ (H.hidxB x x0 xn).1]
      exact H.hcnt x x0 xn)
    (by omega) (fun r h0 h1 => by omega)
    (fun x hx' => by
      obtain ⟨b1, b2, b4⟩ := hx x hx'
      exact ⟨by omega, by omega, fun j h0 h1 => by have := b4 j h0 h1; omega⟩)
  obtain ⟨cC, cF, cE⟩ := H.cap hgσ
  refine hI.mono (fun u hu => ?_) ?_
  · obtain ⟨um, ur, uo, ud, up, u709, u710, ui, hexc, hinc⟩ := hu
    rw [eL] at hinc
    rw [y710] at hexc hinc u710
    refine ⟨by rw [uo, yo], by rw [ud, yd], fun q hq => by rw [up q (INCp_sub q hq), yp q hq],
      fun q hq => by rw [ur, yr q hq],
      fun a ha => by rw [ui a (Or.inl (by omega)) (Or.inl (by omega)), yi a ha],
      fun a ha => by rw [um, ym a ha], by rw [u709, y709]; simp only [List.length_cons]; push_cast; ring,
      by rw [u710]; simp only [List.length_cons]; push_cast; ring, ?_, by rw [ur, yacc]⟩
    refine StackAt_push2 (StackAt_congr (fun τ hτ => H.cap (hgr τ hτ))
      (fun a h1 h2 => ui a (Or.inl (by omega)) (Or.inr (by omega))) hrest) hexc ?_
    have e : STK + ((rest.length : ℤ) + 1) * ((3 + m + 2 * capB k d m : ℕ) : ℤ) =
        STK + (rest.length : ℤ) * ((3 + m + 2 * capB k d m : ℕ) : ℤ) + ((3 + m + 2 * capB k d m : ℕ) : ℤ) := by ring
    rw [e]; exact hinc
  · have hkdB : k * d ≤ capB k d m := by unfold capB; nlinarith
    have hX : σ.C.length + σ.F.length + σ.E.length + k * d ≤ m + 2 * capB k d m + k * d := by omega
    have h1 : d * ((σ.C.length + σ.F.length + σ.E.length + k * d) * 9 + 24 + 2) ≤
        d * ((m + 2 * capB k d m + k * d) * 9 + 30) := Nat.mul_le_mul_left _ (by omega)
    have h2 : k * (d * ((σ.C.length + σ.F.length + σ.E.length + k * d) * 9 + 24 + 2) + 9 + 2) ≤
        k * (d * ((m + 2 * capB k d m + k * d) * 9 + 30) + 12) := Nat.mul_le_mul_left _ (by omega)
    unfold INCcost NEWLc frameS
    omega
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval Wt Tm recP)
lemma notDFSp_SP {q : ℕ} (hq : q ∉ DFSp) : q ≠ 709 ∧ q ≠ 710 ∧ q ≠ 740 ∧ q ≠ 741 ∧ q ≠ 742 ∧ q ≠ 743 ∧
    q ≠ 744 ∧ q ≠ 745 ∧ q ≠ 746 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · rintro rfl; apply hq; simp only [DFSp, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; simp
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval Wt Tm recP)
set_option maxHeartbeats 1000000 in
theorem STEP_run {s0 : MState} {n k d m : ℕ} {rA SC SB LCb NLb W STK : ℤ} {β : ℝ} {S : List ℤ}
    (H : DH s0 n k d m rA SC SB LCb NLb W STK β S) (σ : St ℤ) (rest : List (St ℤ)) (a : ℂ) (u : MState)
    (hI : MInv s0 k d m LCb W STK (σ :: rest) a u)
    (hgs : ∀ τ ∈ σ :: rest, Good (adjZ s0.intMem rA) (insert 0 S.toFinset) 0 m τ ∧ PrS τ)
    (hgn : ∀ τ ∈ (LindbladStructLearn.Gibbs.dstep m (nLf s0.intMem rA SC SB) (gF n s0.intMem s0.core.mem k β rA m) (σ :: rest, a)).1,
      Good (adjZ s0.intMem rA) (insert 0 S.toFinset) 0 m τ ∧ PrS τ) :
    Runs STEP u (fun u' => MInv s0 k d m LCb W STK
      (LindbladStructLearn.Gibbs.dstep m (nLf s0.intMem rA SC SB) (gF n s0.intMem s0.core.mem k β rA m) (σ :: rest, a)).1
      (LindbladStructLearn.Gibbs.dstep m (nLf s0.intMem rA SC SB) (gF n s0.intMem s0.core.mem k β rA m) (σ :: rest, a)).2 u')
      (STEPb k d m) := by
  obtain ⟨uo, ud, up, ur, ui, um, u709, u710, ustk, uacc⟩ := hI
  have hgσ := hgs σ List.mem_cons_self
  have hgr : ∀ τ ∈ rest, Good (adjZ s0.intMem rA) (insert 0 S.toFinset) 0 m τ ∧ PrS τ :=
    fun τ hτ => hgs τ (List.mem_cons_of_mem _ hτ)
  have hl : STEP = sq (SP ++ [.ite 743 10 LEAFC (.ite 703 741 LEAFC INCEXC)]) := rfl
  rw [hl]
  refine Runs.sq_append_le SP _ u (by simp [SP]) (by simp)
    (Runs.of_fin SP_noLoop (Q := fun z => z = (sq SP).fin u) rfl (SP_steps u)) (fun z hz => ?_)
    (c2 := STEPb k d m - 14) (by unfold STEPb; omega)
  obtain ⟨zi, zm, zr, zo, zd, zp, z709, z710, z741, z743, z745, z740, z742, z744⟩ := SP_fin u
  rw [← hz] at zi zm zr zo zd zp z709 z710 z741 z743 z745 z740 z742 z744
  clear hz
  have hfrm := StackAt_head ustk
  have e704 : u.core.ptrs 704 = ((3 + m + 2 * capB k d m : ℕ) : ℤ) := by
    rw [up 704 (notDFSp (by omega)), H.h704]; rfl
  have hfr' : u.core.ptrs 710 - u.core.ptrs 704 =
      STK + (rest.length : ℤ) * ((3 + m + 2 * capB k d m : ℕ) : ℤ) := by
    rw [u710, e704]; simp only [List.length_cons]; push_cast; ring
  rw [hfr'] at z710 z741 z743 z745 z740 z742 z744
  have p741 : z.core.ptrs 741 = σ.C.length := by rw [z741]; exact hfrm.lc
  have p743 : z.core.ptrs 743 = σ.F.length := by rw [z743]; exact hfrm.lf
  have p745 : z.core.ptrs 745 = σ.E.length := by rw [z745]; convert hfrm.le using 2; ring
  have hP : PInv s0 k d m LCb W STK σ rest a z := by
    refine ⟨by rw [zo, uo], by rw [zd, ud], fun q hq => ?_, fun q hq => by rw [zr, ur q hq],
      fun a ha => by rw [zi, ui a ha], fun a ha => by rw [zm, um a ha], by rw [z709, u709]; simp, z710,
      by rw [z740, z710]; ring, p741, ?_, p743, ?_, p745,
      by rw [zi, z710]; exact hfrm, by rw [zi]; exact StackAt_tail ustk, by rw [zr, uacc]⟩
    · obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := notDFSp_SP hq
      rw [zp q a1 a2 a3 a4 a5 a6 a7 a8 a9, up q hq]
    · rw [z742, z710, up 712 n712, H.h712]
    · rw [z744, z710, up 713 n713, H.h713]
  have z10 : z.core.ptrs 10 = 0 := by rw [hP.2.2.1 10 (notDFSp (by omega)), H.h10]
  have z703 : z.core.ptrs 703 = m := by rw [hP.2.2.1 703 (notDFSp (by omega)), H.h703]
  have hlen := hgσ.1.len
  show Runs (.ite 743 10 LEAFC (.ite 703 741 LEAFC INCEXC)) z _ _
  have hLc := LEAFcost_mono k m (le_refl m)
  cases hFσ : σ.F with
  | nil =>
    rw [LindbladStructLearn.Gibbs.dstep_leaf _ _ σ rest a (Or.inl hFσ)]
    refine (Runs.ite_t (by rw [p743, hFσ, z10]; simp) (STEP_leaf H σ rest a (tick z) hP hgσ hgr)).mono
      (fun _ h => h) (by unfold STEPb; omega)
  | cons f Ft =>
    have h743 : ¬ z.core.ptrs 743 ≤ z.core.ptrs 10 := by rw [p743, hFσ, z10]; simp
    by_cases hCm : σ.C.length = m
    · rw [LindbladStructLearn.Gibbs.dstep_leaf _ _ σ rest a (Or.inr hCm)]
      refine Runs.mono (Runs.ite_f h743 ((Runs.ite_t (by show z.core.ptrs 703 ≤ z.core.ptrs 741; rw [z703, p741, hCm])
        (STEP_leaf H σ rest a (tick (tick z)) hP hgσ hgr)).mono (fun _ h => h) le_rfl)) (fun _ h => h)
        (by unfold STEPb; omega)
    · have hlt : σ.C.length < m := lt_of_le_of_ne hlen hCm
      have e := LindbladStructLearn.Gibbs.dstep_split (nLf s0.intMem rA SC SB) (gF n s0.intMem s0.core.mem k β rA m)
        σ rest a f Ft hFσ hCm
      rw [e] at hgn ⊢
      have hgi := hgn _ List.mem_cons_self
      have hge := hgn _ (List.mem_cons_of_mem _ List.mem_cons_self)
      refine Runs.mono (Runs.ite_f h743 (Runs.mono (Runs.ite_f
        (by show ¬ z.core.ptrs 703 ≤ z.core.ptrs 741; rw [z703, p741]; omega)
        ((STEP_inc H σ rest a (tick (tick z)) hP f Ft hFσ hgσ hgr hgi hge).mono (fun _ h => h) le_rfl))
        (fun _ h => h) le_rfl)) (fun _ h => h) (by unfold STEPb; omega)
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
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Gibbs (St incS excS Good Adm Ext pot st0 adjZ dstep sval Wt Tm recP)
theorem _root_.solution :
    ∀ {s0 : MState} {n k d m : ℕ} {rA SC SB LCb NLb W STK : ℤ} {β : ℝ} {S : List ℤ}
    (H : DH s0 n k d m rA SC SB LCb NLb W STK β S) (σ : St ℤ) (rest : List (St ℤ)) (a : ℂ) (u : MState)
    (hI : MInv s0 k d m LCb W STK (σ :: rest) a u)
    (hgs : ∀ τ ∈ σ :: rest, Good (adjZ s0.intMem rA) (insert 0 S.toFinset) 0 m τ ∧ PrS τ)
    (hgn : ∀ τ ∈ (LindbladStructLearn.Gibbs.dstep m (nLf s0.intMem rA SC SB) (gF n s0.intMem s0.core.mem k β rA m) (σ :: rest, a)).1,
      Good (adjZ s0.intMem rA) (insert 0 S.toFinset) 0 m τ ∧ PrS τ),
    Runs STEP u (fun u' => MInv s0 k d m LCb W STK
      (LindbladStructLearn.Gibbs.dstep m (nLf s0.intMem rA SC SB) (gF n s0.intMem s0.core.mem k β rA m) (σ :: rest, a)).1
      (LindbladStructLearn.Gibbs.dstep m (nLf s0.intMem rA SC SB) (gF n s0.intMem s0.core.mem k β rA m) (σ :: rest, a)).2 u')
      (STEPb k d m) :=
  @LindbladStructLearn.Mach.B.STEP_run
end LindbladStructLearn.Mach.B
