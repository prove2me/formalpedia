-- Prove2me | solution 1 for GL2QFT.Circuits.branchRootRatio_uniform
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-12-02T14:32:07.820357+00:00
-- url     : https://prove2.me/submissions/6ceaec45-a2f8-4283-9be6-7598a6631d86
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_1a.hex_62.Def_GL2QFT_Circuits_BranchRootRatio
import Theorems.hex_dd.hex_12.Thm_GL2QFT_Circuits_uniformlyImplementsOn_eq
import Theorems.hex_db.hex_0e.Thm_GL2QFT_Circuits_uniformlyImplementsOn_seq
import Theorems.hex_40.hex_42.Thm_GL2QFT_Circuits_uniformlyImplementsOn_restrict
import Theorems.hex_0b.hex_5c.Thm_GL2QFT_Circuits_uniformlyImplementsOn_frame
import Theorems.hex_40.hex_8f.Thm_GL2QFT_Circuits_uniformlyImplementsOn_adjoint
import Theorems.hex_57.hex_f4.Thm_GL2QFT_Circuits_quadraticRoot_uniform
import Theorems.hex_85.hex_0b.Thm_GL2QFT_Circuits_branchRatioSelect_uniform
import Theorems.hex_2a.hex_df.Thm_GL2QFT_Circuits_branchRatioErase_uniform

/-!
# Reduction of the in-place root-ratio map

The map `(c, t) ↦ g(c, t)` is the composition

    selector | t  →  selector | t | root  →  row | t | root  →  row | t  →  row

of a root oracle (`quadraticRoot_uniform`), the replacement of the selector by the branch row
(`branchRatioSelect_uniform`), the inverse of the root oracle, and the erasure of the parameter
(`branchRatioErase_uniform`). The row map is `g(c, t) = branchRatioOf (c, (t, root t))`.

The printer bridge of the first part is adapted from dmitry, Prove2Me submission
b21c5de7-7614-4c40-845e-0dfba8fad98f, and marozols, submission
80849078-bad2-4210-b1f7-6725ef84a215 (`GL2QFT.Circuits.bruhatFieldCoordinates_uniform`),
Apache-2.0. The lemmas on the roots of `X² − X + t` are those of the accepted reductions of
`GL2QFT.Circuits.stage_Bgate_uniform` and `GL2QFT.Circuits.branchTrivialChar_uniform`, and the
injectivity of the extension-field code is from the accepted reduction of the extension
logarithm.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

noncomputable section

open Classical

namespace BTC

open GL2QFT GL2QFT.Circuits GL2QFT.Supplement GL2QFT.Supplement.TotalA
  GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity

lemma circUnitary_nil (n : ℕ) : circUnitary ([] : List (Instr n)) = 1 := by
  simp [circUnitary, Circuit.unitary]

lemma circUnitary_append {n : ℕ} (c₁ c₂ : List (Instr n)) :
    circUnitary (c₁ ++ c₂) = circUnitary c₂ * circUnitary c₁ := by
  simp [circUnitary, Circuit.unitary]

@[simp]
lemma ket_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (ket i : EuclideanSpace ℂ ι) j = if i = j then 1 else 0 := by
  simp [ket, eq_comm]

lemma act_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ)
    (ψ : EuclideanSpace ℂ ι) :
    act (A * B) ψ = act A (act B ψ) := by
  apply WithLp.ofLp_injective; simp [act, Matrix.mulVec_mulVec]

lemma act_add {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (ψ φ : EuclideanSpace ℂ ι) :
    act A (ψ + φ) = act A ψ + act A φ := by
  apply WithLp.ofLp_injective; simp [act, Matrix.mulVec_add]

lemma act_smul {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (c : ℂ) (ψ : EuclideanSpace ℂ ι) :
    act A (c • ψ) = c • act A ψ := by
  apply WithLp.ofLp_injective; simp [act, Matrix.mulVec_smul]

lemma ofLp_sum {ι κ : Type*} (s : Finset κ) (f : κ → EuclideanSpace ℂ ι) :
    WithLp.ofLp (∑ x ∈ s, f x) = ∑ x ∈ s, WithLp.ofLp (f x) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih =>
      simp only [Finset.sum_cons]
      change WithLp.ofLp (f a) + WithLp.ofLp (∑ x ∈ s, f x) = _
      rw [ih]

lemma act_sum {ι κ : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (s : Finset κ)
    (f : κ → EuclideanSpace ℂ ι) :
    act A (∑ x ∈ s, f x) = ∑ x ∈ s, act A (f x) := by
  induction s using Finset.cons_induction with
  | empty => apply WithLp.ofLp_injective; simp [act]
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, act_add, ih]

lemma act_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (i : ι) :
    (act A (ket i) : EuclideanSpace ℂ ι) = WithLp.toLp 2 (fun j => A j i) := by
  apply WithLp.ofLp_injective
  funext j
  simp only [act, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, ket_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro hm; exact absurd (Finset.mem_univ i) hm

lemma wire1_apply {n : ℕ} (i : Fin n) (x : Fin 1) : wire1 i x = i := rfl

lemma embedOp_wire1 {n : ℕ} (M : Matrix Bool Bool ℂ) (i : Fin n) (y z : Qubits n) :
    embedOp (M.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) (wire1 i) y z =
      if ∀ a : Fin n, a ≠ i → y a = z a then M (y i) (z i) else 0 := by
  have hrange : ∀ a : Fin n, a ∉ Set.range (wire1 i) ↔ a ≠ i := by
    intro a
    constructor
    · intro h heq; apply h; exact ⟨0, by rw [wire1_apply, heq]⟩
    · intro h ⟨b, hb⟩; rw [wire1_apply] at hb; exact h hb.symm
  simp only [embedOp, Matrix.of_apply, Matrix.submatrix_apply, Function.comp_apply, wire1_apply]
  change (if ∀ a : Fin n, a ∉ Set.range (wire1 i) → y a = z a then M (y i) (z i) else 0) = _
  by_cases h1 : ∀ a : Fin n, a ≠ i → y a = z a
  · rw [if_pos (fun a ha => h1 a ((hrange a).mp ha)), if_pos h1]
  · rw [if_neg (fun h => h1 fun a ha => h a ((hrange a).mpr ha)), if_neg h1]

lemma act_s_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.s i]) (ket q) = (if q i then Complex.I else 1) • ket q := by
  apply WithLp.ofLp_injective; funext y
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [act_ket]
  simp only [PiLp.smul_apply, smul_eq_mul, ket_apply]
  change embedOp (phaseS.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) (wire1 i) y q = _
  rw [embedOp_wire1]
  by_cases hyq : q = y
  · subst hyq; simp [phaseS]
  · rw [if_neg hyq, mul_zero]
    split_ifs with hother
    · have hne : y i ≠ q i := fun heq => hyq (by funext a; by_cases ha : a = i <;> simp [ha, heq, hother])
      simp [phaseS, Matrix.diagonal, hne]
    · rfl

lemma act_h_ket {n : ℕ} (i : Fin n) (q : Qubits n) :
    act (circUnitary [.h i]) (ket q) =
      ((Real.sqrt 2)⁻¹ : ℂ) •
        (ket (Function.update q i false) +
          (if q i then (-1 : ℂ) else 1) • ket (Function.update q i true)) := by
  apply WithLp.ofLp_injective; funext y
  simp only [circUnitary, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, mul_one, instrApp]
  rw [act_ket]
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ket_apply]
  change embedOp (hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) (wire1 i) y q = _
  rw [embedOp_wire1]
  simp only [hadamard, Matrix.of_apply]
  by_cases hother : ∀ a : Fin n, a ≠ i → y a = q a
  · rw [if_pos hother]
    have hy_f : Function.update q i false = y ↔ y i = false := by
      constructor
      · intro h; simp [← h]
      · intro h; funext a; by_cases ha : a = i <;> simp [ha, h, fun h' => (hother a h').symm]
    have hy_t : Function.update q i true = y ↔ y i = true := by
      constructor
      · intro h; simp [← h]
      · intro h; funext a; by_cases ha : a = i <;> simp [ha, h, fun h' => (hother a h').symm]
    cases hyi : y i
    · have hf : Function.update q i false = y := hy_f.mpr hyi
      have ht : Function.update q i true ≠ y := fun h => by have := hy_t.mp h; simp_all
      rw [if_pos hf, if_neg ht]; cases hqi : q i <;> simp
    · have hf : Function.update q i false ≠ y := fun h => by have := hy_f.mp h; simp_all
      have ht : Function.update q i true = y := hy_t.mpr hyi
      rw [if_neg hf, if_pos ht]; cases hqi : q i <;> simp
  · rw [if_neg hother]
    have hf : Function.update q i false ≠ y := fun h => hother fun a ha => by simp [← h, ha]
    have ht : Function.update q i true ≠ y := fun h => hother fun a ha => by simp [← h, ha]
    rw [if_neg hf, if_neg ht]; simp

lemma implements_of_act_ket_perm {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] {n : ℕ}
    (U : Matrix (Qubits n) (Qubits n) ℂ) (cin : X → Qubits n) (cout : Y → Qubits n)
    (f : X → Y) (ε : ℝ) (hε : 0 ≤ ε) (h : ∀ x, act U (ket (cin x)) = ket (cout (f x))) :
    Implements U cin cout (permMat f) ε := by
  intro ψ
  have hembed_in : embedVec cin ψ = ∑ x : X, ψ x • ket (cin x) := by
    apply WithLp.ofLp_injective; funext q; rw [ofLp_sum, Finset.sum_apply]; simp [embedVec, ket_apply, eq_comm]
  have hembed_out : embedVec cout (WithLp.toLp 2 ((permMat f).mulVec (WithLp.ofLp ψ))) =
      ∑ x : X, ψ x • ket (cout (f x)) := by
    apply WithLp.ofLp_injective; funext q; rw [ofLp_sum, Finset.sum_apply]
    simp only [embedVec, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, ket_apply,
      Matrix.mulVec, dotProduct, permMat, Matrix.of_apply]
    calc (∑ y : Y, if cout y = q then ∑ x : X, (if y = f x then (1 : ℂ) else 0) * ψ x else 0)
        = ∑ y : Y, ∑ x : X, (if cout y = q then if y = f x then ψ x else 0 else 0) := by
            refine Finset.sum_congr rfl fun y _ => ?_; split_ifs
            · refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> simp
            · simp
      _ = ∑ x : X, ∑ y : Y, (if y = f x then if cout y = q then ψ x else 0 else 0) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            by_cases h1 : cout y = q <;> by_cases h2 : y = f x <;> simp [h1, h2]
      _ = ∑ x : X, if cout (f x) = q then ψ x else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.sum_eq_single (f x)]
            · simp
            · intro y _ hy; simp [hy]
            · intro hm; exact absurd (Finset.mem_univ _) hm
      _ = ∑ x : X, ψ x * (if cout (f x) = q then 1 else 0) := by
            refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  have hact : act U (embedVec cin ψ) =
      embedVec cout (WithLp.toLp 2 ((permMat f).mulVec (WithLp.ofLp ψ))) := by
    rw [hembed_in, hembed_out, act_sum]; refine Finset.sum_congr rfl fun x _ => ?_; rw [act_smul, h x]
  rw [hact, sub_self, norm_zero]; exact mul_nonneg hε (norm_nonneg ψ)

lemma natBits_length_le_iff {n k : ℕ} : n.bits.length ≤ k ↔ n < 2 ^ k := by
  constructor
  · intro h
    induction n using Nat.binaryRec generalizing k with
    | zero => exact Nat.two_pow_pos k
    | bit b n ih =>
      by_cases hn0 : Nat.bit b n = 0
      · rw [hn0]; exact Nat.two_pow_pos k
      · have hb_ne : ¬ (n = 0 ∧ b = false) := by rintro ⟨rfl, rfl⟩; simp [Nat.bit] at hn0
        have hbits := Nat.bits_append_bit n b (fun h0 => by subst h0; cases b <;> simp_all [Nat.bit])
        rw [hbits, List.length_cons] at h
        cases k with
        | zero => omega
        | succ k =>
          have hn : n < 2 ^ k := ih (by omega)
          rw [Nat.pow_succ', Nat.bit_val]
          cases b <;> simp <;> omega
  · intro h
    induction n using Nat.binaryRec generalizing k with
    | zero => simp
    | bit b n ih =>
      by_cases hn0 : Nat.bit b n = 0
      · rw [hn0]; simp
      · have hbits := Nat.bits_append_bit n b (fun h0 => by subst h0; cases b <;> simp_all [Nat.bit])
        cases k with
        | zero => rw [Nat.pow_zero] at h; exact absurd (Nat.lt_one_iff.mp h) hn0
        | succ k =>
          rw [hbits, List.length_cons]
          have hn : n < 2 ^ k := by
            rw [Nat.pow_succ', Nat.bit_val] at h
            cases b <;> simp at h <;> omega
          have := ih hn
          omega

lemma filter_range_lt_eq {N n : ℕ} (hn : n ≤ N) :
    (List.range N).filter (fun i => decide (i < n)) = List.range n := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn
  rw [hd, List.range_add, List.filter_append]
  have h1 : (List.range n).filter (fun i => decide (i < n)) = List.range n :=
    List.filter_eq_self.mpr fun a ha => by rw [List.mem_range] at ha; exact decide_eq_true ha
  have h2 : ((List.range d).map (fun j => n + j)).filter (fun i => decide (i < n)) = [] :=
    List.filter_eq_nil_iff.mpr fun a ha => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ha; simp
  rw [h1, h2, List.append_nil]

def decodeBits : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * decodeBits bs

lemma decodeBits_bits (n : ℕ) : decodeBits n.bits = n := by
  induction n using Nat.binaryRec with
  | zero => simp [decodeBits]
  | bit b n ih =>
    by_cases h0 : Nat.bit b n = 0
    · have hb : b = false := by cases b <;> [rfl; exact absurd h0 (by simp [Nat.bit])]
      subst hb; simp at h0; subst h0; simp [decodeBits]
    · rw [Nat.bits_append_bit n b (fun hn => by subst hn; cases b <;> simp_all [Nat.bit])]
      simp only [decodeBits, ih, Nat.bit_val]
      cases b <;> simp <;> ring

lemma digitW_pos (D : FieldData) : 1 ≤ D.digitW :=
  Nat.clog_pos (by decide) D.hp.two_le

lemma digitW_le_labW (D : FieldData) : D.digitW ≤ D.labW := by
  unfold FieldData.digitW FieldData.labW
  have hpq : D.p ≤ D.q ^ 2 := by
    have hq2 : D.q ≤ D.q ^ 2 := Nat.le_self_pow (by decide) D.q
    have hp_q : D.p ≤ D.q := by
      change D.p ≤ D.p ^ D.r
      exact Nat.le_self_pow D.hr.ne' D.p
    exact le_trans hp_q hq2
  exact Nat.clog_mono_right 2 hpq

section PolyTimeBuilders
open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary
open Automatic

lemma polyTime_of_automatic_str {f : Str → Str} (hf : Automatic.Poly f) :
    PolyTimeComputable f := by
  rcases hf with ⟨P⟩
  exact ⟨((BooleanLists.packProgram.comp P).comp BooleanLists.unpackProgram).stock⟩

lemma poly_natAdd_comp {α : Type} [Automatic.Coding α] {a b : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x => a x + b x) :=
  Automatic.Poly.comp Automatic.Poly.nat_add (Automatic.Poly.pair ha hb)

lemma poly_natSub_comp {α : Type} [Automatic.Coding α] {a b : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x => a x - b x) :=
  Automatic.Poly.comp Automatic.Poly.nat_sub (Automatic.Poly.pair ha hb)

lemma poly_natMul_comp {α : Type} [Automatic.Coding α] {a b : α → ℕ}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x => a x * b x) :=
  Automatic.Poly.comp Automatic.Poly.nat_mul (Automatic.Poly.pair ha hb)

lemma poly_boolAnd_comp {α : Type} [Automatic.Coding α] {a b : α → Bool}
    (ha : Automatic.Poly a) (hb : Automatic.Poly b) : Automatic.Poly (fun x => a x && b x) :=
  Automatic.Poly.comp Automatic.Poly.bool_and (Automatic.Poly.pair ha hb)

lemma poly_boolNot_comp {α : Type} [Automatic.Coding α] {a : α → Bool}
    (ha : Automatic.Poly a) : Automatic.Poly (fun x => !a x) :=
  Automatic.Poly.comp Automatic.Poly.bool_not ha

lemma poly_append_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β] [Inhabited β]
    {a b : α → List β} (ha : Automatic.Poly a) (hb : Automatic.Poly b) :
    Automatic.Poly (fun x => a x ++ b x) :=
  Automatic.Poly.comp Automatic.Poly.list_append (Automatic.Poly.pair ha hb)

lemma poly_cons_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β]
    {a : α → β} {b : α → List β} (ha : Automatic.Poly a) (hb : Automatic.Poly b) :
    Automatic.Poly (fun x => a x :: b x) :=
  Automatic.Poly.comp Automatic.Poly.list_cons (Automatic.Poly.pair ha hb)

lemma poly_natBits : Automatic.Poly Nat.bits :=
  ⟨BooleanLists.packProgram.recode Nat.bits (fun _ => rfl) (fun _ => rfl)⟩

lemma poly_natBits_comp {α : Type} [Automatic.Coding α] {f : α → ℕ}
    (hf : Automatic.Poly f) : Automatic.Poly (fun x => (f x).bits) := by
  rcases hf with ⟨Pf⟩; rcases poly_natBits with ⟨Pb⟩
  exact ⟨(Pf.comp Pb).congr _ (fun _ => rfl)⟩

lemma poly_natBodd_comp {α : Type} [Automatic.Coding α] {f : α → ℕ}
    (hf : Automatic.Poly f) : Automatic.Poly (fun x => (f x).bodd) := by
  rcases hf with ⟨Pf⟩; exact ⟨(Pf.comp PolyProgram.natOdd).congr _ (fun _ => rfl)⟩

lemma poly_listReverse {α : Type} [Automatic.Coding α] [Inhabited α] :
    Automatic.Poly (List.reverse : List α → List α) :=
  ⟨PolyProgram.listReverse Automatic.enc default⟩

lemma poly_list_indices_comp {α β : Type} [Automatic.Coding α] [Automatic.Coding β]
    [Inhabited β] {l : α → List β} (hl : Automatic.Poly l) :
    Automatic.Poly (fun x => List.range (l x).length) := by
  rcases hl with ⟨Pl⟩
  rcases (Automatic.Poly.list_indices : Automatic.Poly fun xs : List β => List.range xs.length) with ⟨Pi⟩
  exact ⟨(Pl.comp Pi).congr _ (fun _ => rfl)⟩

lemma poly_comp_fst {α β γ : Type} [Automatic.Coding α] [Automatic.Coding β] [Automatic.Coding γ]
    {f : α → γ} (hf : Automatic.Poly f) : Automatic.Poly (fun x : α × β => f x.1) :=
  Automatic.Poly.comp hf Automatic.Poly.fst

lemma decodeBits_eq_foldl (bs : List Bool) :
    decodeBits bs = bs.reverse.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [decodeBits, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
    cases b <;> simp <;> ring

lemma poly_decodeBits : Automatic.Poly decodeBits := by
  have hstep : Automatic.Poly (fun p : ℕ × Bool => 2 * p.1 + if p.2 then 1 else 0) :=
    poly_natAdd_comp
      (poly_natMul_comp (Automatic.Poly.const 2) Automatic.Poly.fst)
      (Automatic.Poly.ite Automatic.Poly.snd (Automatic.Poly.const 1) (Automatic.Poly.const 0))
  have hfold : Automatic.Poly
      (fun x : List Bool × ℕ => List.foldl (fun acc b => 2 * acc + if b then 1 else 0) x.2 x.1) := by
    rcases hstep with ⟨Ps⟩
    refine ⟨PolyProgram.listFoldLinear Ps false 1 fun b a => ?_⟩
    have hstep_le : (2 * b + if a then 1 else 0).bits.length ≤ b.bits.length + 1 := by
      rw [natBits_length_le_iff, Nat.pow_succ']
      have hb0 := natBits_length_le_iff.mp (le_refl b.bits.length)
      cases a <;> simp <;> omega
    exact hstep_le.trans (by change _ ≤ b.bits.length + 1 * (2 * (encodeBool a).length + 1); omega)
  rcases poly_listReverse (α := Bool) with ⟨Prev⟩
  rcases (Automatic.Poly.const (0 : ℕ) : Automatic.Poly fun _ : List Bool => (0 : ℕ)) with ⟨P0⟩
  rcases hfold with ⟨Pfold⟩
  exact ⟨((Prev.fanout P0).comp Pfold).congr decodeBits (fun bs => (decodeBits_eq_foldl bs).symm)⟩

lemma poly_decodeBits_comp {α : Type} [Automatic.Coding α] {bs : α → List Bool}
    (hbs : Automatic.Poly bs) : Automatic.Poly (fun x => decodeBits (bs x)) := by
  rcases hbs with ⟨Pbs⟩; rcases poly_decodeBits with ⟨Pd⟩
  exact ⟨(Pbs.comp Pd).congr _ (fun _ => rfl)⟩

def prodList (as : List ℕ) : ℕ := as.foldl (· * ·) 1

lemma natBits_mul_length_le (x y : ℕ) :
    (x * y).bits.length ≤ x.bits.length + y.bits.length := by
  rw [natBits_length_le_iff, Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (natBits_length_le_iff.mp le_rfl) (natBits_length_le_iff.mp le_rfl)

lemma poly_prodList : Automatic.Poly prodList := by
  have hfold : Automatic.Poly (fun x : List ℕ × ℕ => List.foldl (· * ·) x.2 x.1) := by
    rcases (Automatic.Poly.nat_mul : Automatic.Poly (fun p : ℕ × ℕ => p.1 * p.2)) with ⟨Pop⟩
    refine ⟨PolyProgram.listFoldLinear Pop 0 1 fun b a => ?_⟩
    exact (natBits_mul_length_le b a).trans (by change _ ≤ b.bits.length + 1 * (2 * a.bits.length + 1); omega)
  rcases (Automatic.Poly.identity : Automatic.Poly (fun as : List ℕ => as)) with ⟨Pid⟩
  rcases (Automatic.Poly.const (1 : ℕ) : Automatic.Poly (fun _ : List ℕ => (1 : ℕ))) with ⟨P1⟩
  rcases hfold with ⟨Pfold⟩
  exact ⟨((Pid.fanout P1).comp Pfold).congr _ (fun _ => rfl)⟩

lemma poly_prodList_comp {α : Type} [Automatic.Coding α] {as : α → List ℕ}
    (has : Automatic.Poly as) : Automatic.Poly (fun x => prodList (as x)) := by
  rcases has with ⟨Pas⟩; rcases poly_prodList with ⟨Pp⟩
  exact ⟨(Pas.comp Pp).congr _ (fun _ => rfl)⟩

lemma prodList_replicate (n p : ℕ) : prodList (List.replicate n p) = p ^ n := by
  unfold prodList
  have h : ∀ acc, (List.replicate n p).foldl (· * ·) acc = acc * p ^ n := fun acc => by
    induction n generalizing acc with
    | zero => simp
    | succ n ih => rw [List.replicate_succ, List.foldl_cons, ih, pow_succ', mul_assoc]
  simpa using h 1

lemma flatMap_pair_length (bs : List Bool) :
    (bs.flatMap (fun β => [true, β])).length = 2 * bs.length := by
  induction bs with | nil => simp | cons _ _ ih => simp; omega

lemma encBin_length (m : ℕ) : (encBin m).length = 2 * m.bits.length + 2 := by
  simp only [encBin, List.length_append, List.length_cons, List.length_nil, flatMap_pair_length]

lemma flatMap_pair_getElem_even (bs : List Bool) (j : ℕ) (hj : j < bs.length) :
    (bs.flatMap (fun β => [true, β]))[2 * j]'(by rw [flatMap_pair_length]; omega) = true := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons _ _ ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.flatMap_cons, List.cons_append]
      simpa [show 2 * (j + 1) = (2 * j + 1) + 1 by omega] using ih j (by simpa using hj)

lemma flatMap_pair_getElem_odd (bs : List Bool) (j : ℕ) (hj : j < bs.length) :
    (bs.flatMap (fun β => [true, β]))[2 * j + 1]'(by rw [flatMap_pair_length]; omega) = bs[j] := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons _ _ ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.flatMap_cons, List.cons_append]
      simpa [show 2 * (j + 1) + 1 = (2 * j + 1 + 1) + 1 by omega] using ih j (by simpa using hj)

lemma encBin_getElem?_even {m j : ℕ} (hj : j < m.bits.length) :
    (encBin m)[2 * j]? = some true := by
  rw [List.getElem?_eq_getElem (by rw [encBin_length]; omega)]
  simp only [encBin]
  rw [List.getElem_append_left (by rw [flatMap_pair_length]; omega)]
  exact congrArg some (flatMap_pair_getElem_even m.bits j hj)

lemma encBin_getElem?_odd {m j : ℕ} (hj : j < m.bits.length) :
    (encBin m)[2 * j + 1]? = some m.bits[j] := by
  rw [List.getElem?_eq_getElem (by rw [encBin_length]; omega)]
  simp only [encBin]
  rw [List.getElem_append_left (by rw [flatMap_pair_length]; omega)]
  exact congrArg some (flatMap_pair_getElem_odd m.bits j hj)

lemma encBin_getElem?_end (m : ℕ) :
    (encBin m)[2 * m.bits.length]? = some false := by
  simp only [encBin]
  rw [List.getElem?_append_right (by rw [flatMap_pair_length]), flatMap_pair_length, Nat.sub_self]
  rfl

def binEndAfter (xs : List Bool) (start : ℕ) : ℕ :=
  ((List.range xs.length).filter (fun i => decide (start ≤ i) && !Nat.bodd i && !xs[i]?.getD false)).head?.getD 0

lemma poly_binEndAfter_pair :
    Automatic.Poly (fun p : List Bool × ℕ => binEndAfter p.1 p.2) := by
  unfold binEndAfter
  have hidx := poly_list_indices_comp (Automatic.Poly.fst : Automatic.Poly fun p : List Bool × ℕ => p.1)
  have hpred : Automatic.Poly (fun x : (List Bool × ℕ) × ℕ =>
      decide (x.1.2 ≤ x.2) && !Nat.bodd x.2 && !x.1.1[x.2]?.getD false) :=
    poly_boolAnd_comp
      (poly_boolAnd_comp
        (Automatic.Poly.nat_le_comp (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst) Automatic.Poly.snd)
        (poly_boolNot_comp (poly_natBodd_comp Automatic.Poly.snd)))
      (poly_boolNot_comp
        (Automatic.Poly.list_getD_comp false
          (Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst) Automatic.Poly.snd))
  exact Automatic.Poly.list_head_comp 0 (Automatic.Poly.list_filter hpred hidx)

lemma poly_binEndAfter_comp {α : Type} [Automatic.Coding α] {xs : α → List Bool} {s : α → ℕ}
    (hxs : Automatic.Poly xs) (hs : Automatic.Poly s) :
    Automatic.Poly (fun x => binEndAfter (xs x) (s x)) := by
  rcases hxs with ⟨Pxs⟩; rcases hs with ⟨Ps⟩; rcases poly_binEndAfter_pair with ⟨Pb⟩
  exact ⟨((Pxs.fanout Ps).comp Pb).congr _ (fun _ => rfl)⟩

def parseBinFrom (xs : List Bool) (start : ℕ) : ℕ :=
  decodeBits
    (((List.range xs.length).filter
      (fun i => decide (start ≤ i) && decide (i < binEndAfter xs start) && Nat.bodd i)).map
      (fun i => xs[i]?.getD false))

lemma poly_parseBinFrom_pair :
    Automatic.Poly (fun p : List Bool × ℕ => parseBinFrom p.1 p.2) := by
  unfold parseBinFrom
  have hidx := poly_list_indices_comp (Automatic.Poly.fst : Automatic.Poly fun p : List Bool × ℕ => p.1)
  have hpred : Automatic.Poly (fun x : (List Bool × ℕ) × ℕ =>
      decide (x.1.2 ≤ x.2) && decide (x.2 < binEndAfter x.1.1 x.1.2) && Nat.bodd x.2) :=
    poly_boolAnd_comp
      (poly_boolAnd_comp
        (Automatic.Poly.nat_le_comp (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst) Automatic.Poly.snd)
        (Automatic.Poly.nat_lt_comp Automatic.Poly.snd
          (poly_binEndAfter_comp
            (Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst)
            (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst))))
      (poly_natBodd_comp Automatic.Poly.snd)
  have hget : Automatic.Poly (fun x : (List Bool × ℕ) × ℕ => x.1.1[x.2]?.getD false) :=
    Automatic.Poly.list_getD_comp false
      (Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst) Automatic.Poly.snd
  exact poly_decodeBits_comp (Automatic.Poly.list_map hget (Automatic.Poly.list_filter hpred hidx))

lemma poly_parseBinFrom_comp {α : Type} [Automatic.Coding α] {xs : α → List Bool} {s : α → ℕ}
    (hxs : Automatic.Poly xs) (hs : Automatic.Poly s) :
    Automatic.Poly (fun x => parseBinFrom (xs x) (s x)) := by
  rcases hxs with ⟨Pxs⟩; rcases hs with ⟨Ps⟩; rcases poly_parseBinFrom_pair with ⟨Pp⟩
  exact ⟨((Pxs.fanout Ps).comp Pp).congr _ (fun _ => rfl)⟩

lemma head?_filter_range {N E : ℕ} (p : ℕ → Bool) (hEN : E < N)
    (hpre : ∀ i < E, p i = false) (hpE : p E = true) :
    ((List.range N).filter p).head?.getD 0 = E := by
  obtain ⟨d, hN⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hEN)
  have hr : List.range N = List.range E ++ E :: (List.range d).map (fun t => E + 1 + t) := by
    rw [hN, List.range_add, List.range_succ]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [hr, List.filter_append]
  have hnil : (List.range E).filter p = [] :=
    List.filter_eq_nil_iff.mpr fun i hi => by rw [List.mem_range] at hi; simp [hpre i hi]
  rw [hnil, List.nil_append, List.filter_cons, hpE]; rfl

lemma binEndAfter_eq (pre : List Bool) (m : ℕ) (suf : List Bool)
    (heven : ∃ s, pre.length = 2 * s) :
    binEndAfter (pre ++ encBin m ++ suf) pre.length = pre.length + 2 * m.bits.length := by
  rcases heven with ⟨s, hs⟩; unfold binEndAfter
  have hlen : pre.length + 2 * m.bits.length < (pre ++ encBin m ++ suf).length := by
    simp only [List.length_append, encBin_length]; omega
  refine head?_filter_range _ hlen ?_ ?_
  · intro i hi
    by_cases hsi : i < pre.length
    · simp [show ¬ (pre.length ≤ i) by omega]
    · have hsub_len : i - pre.length < (encBin m).length := by rw [encBin_length]; omega
      by_cases hb : Nat.bodd i
      · simp [hb]
      · have hbi : Nat.bodd (i - pre.length) = false := by
          have hbe : Nat.bodd (2 * s) = false := by simp [Nat.bodd_mul]
          have hieq : i = 2 * s + (i - 2 * s) := by omega
          rw [hs] at *; have hadd := congrArg Nat.bodd hieq
          rw [Nat.bodd_add, hbe, Bool.false_xor] at hadd; rw [← hadd]; simpa using hb
        have heq_two : i - pre.length = 2 * ((i - pre.length) / 2) := by
          have hmod : (i - pre.length) % 2 = 0 := by rw [Nat.mod_two_of_bodd, hbi]; rfl
          omega
        have hj : (i - pre.length) / 2 < m.bits.length := by omega
        have hget : (pre ++ encBin m ++ suf)[i]? = some true := by
          rw [List.append_assoc, List.getElem?_append_right (by omega),
            List.getElem?_append_left hsub_len, heq_two]
          exact encBin_getElem?_even hj
        rw [hget]; simp
  · have hsub_len : 2 * m.bits.length < (encBin m).length := by rw [encBin_length]; omega
    have hb : Nat.bodd (pre.length + 2 * m.bits.length) = false := by rw [hs, ← Nat.mul_add, Nat.bodd_mul]; simp
    have hget : (pre ++ encBin m ++ suf)[pre.length + 2 * m.bits.length]? = some false := by
      rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left hsub_len]
      exact encBin_getElem?_end m
    rw [hget]; simp [hb]

lemma filter_range_odd_between (N s k : ℕ) (hN : 2 * s + 2 * k ≤ N) :
    (List.range N).filter (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) =
      (List.range k).map (fun j => 2 * s + 2 * j + 1) := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero, List.range_zero, List.map_nil]
    apply List.filter_eq_nil_iff.mpr; intro i _; simp
  | succ k ih =>
    have hk : 2 * s + 2 * k + 1 < N := by omega
    have hr : (List.range N).filter (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) =
        (List.range N).filter (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) ++
          [2 * s + 2 * k + 1] := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hk)
      have hsplit : List.range N = List.range (2 * s + 2 * k) ++
          [2 * s + 2 * k, 2 * s + 2 * k + 1] ++ (List.range d).map (fun t => 2 * s + 2 * k + 2 + t) := by
        rw [hd, List.range_add, List.range_succ, List.range_succ]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [hsplit]
      have hnil_left1 : (List.range (2 * s + 2 * k)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) =
          (List.range (2 * s + 2 * k)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) :=
        List.filter_congr fun i hi => by rw [List.mem_range] at hi; simp [hi, show i < 2 * s + 2 * (k + 1) by omega]
      have hnil_right0 : ((List.range d).map (fun t => 2 * s + 2 * k + 2 + t)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) = [] :=
        List.filter_eq_nil_iff.mpr fun i hi => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hi; simp; omega
      have hnil_right1 : ((List.range d).map (fun t => 2 * s + 2 * k + 2 + t)).filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) = [] :=
        List.filter_eq_nil_iff.mpr fun i hi => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hi; simp; omega
      have hmid0 : [2 * s + 2 * k, 2 * s + 2 * k + 1].filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * k) && Nat.bodd i) = [] := by
        simp [show ¬ (2 * s + 2 * k + 1 < 2 * s + 2 * k) by omega]
      have hb_even : Nat.bodd (2 * s + 2 * k) = false := by rw [← Nat.mul_add, Nat.bodd_mul]; simp
      have hmid1 : [2 * s + 2 * k, 2 * s + 2 * k + 1].filter
          (fun i => decide (2 * s ≤ i) && decide (i < 2 * s + 2 * (k + 1)) && Nat.bodd i) =
          [2 * s + 2 * k + 1] := by
        simp [hb_even, show 2 * s ≤ 2 * s + 2 * k + 1 by omega, show 2 * s + 2 * k + 1 < 2 * s + 2 * (k + 1) by omega]
      simp only [List.filter_append, hnil_left1, hmid0, hmid1, hnil_right0, hnil_right1, List.append_nil]
    rw [hr, ih (by omega), List.range_succ, List.map_append]; rfl

lemma parseBinFrom_eq (pre : List Bool) (m : ℕ) (suf : List Bool)
    (heven : ∃ s, pre.length = 2 * s) :
    parseBinFrom (pre ++ encBin m ++ suf) pre.length = m := by
  rcases heven with ⟨s, hs⟩
  rw [parseBinFrom, binEndAfter_eq pre m suf ⟨s, hs⟩, hs]
  have hN : 2 * s + 2 * m.bits.length ≤ (pre ++ encBin m ++ suf).length := by
    simp only [List.length_append, hs, encBin_length]; omega
  rw [filter_range_odd_between _ s m.bits.length hN]
  have hmap : ((List.range m.bits.length).map (fun j => 2 * s + 2 * j + 1)).map
      (fun i => (pre ++ encBin m ++ suf)[i]?.getD false) = m.bits := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.length_map, List.length_range] at hj1
      simp only [List.getElem_map, List.getElem_range]
      have hget : (pre ++ encBin m ++ suf)[2 * s + 2 * j + 1]? = some m.bits[j] := by
        rw [List.append_assoc, List.getElem?_append_right (by omega),
          show 2 * s + 2 * j + 1 - pre.length = 2 * j + 1 by omega,
          List.getElem?_append_left (by rw [encBin_length]; omega)]
        exact encBin_getElem?_odd hj1
      rw [hget, Option.getD_some]
  rw [hmap, decodeBits_bits]

def pRaw (xs : List Bool) : ℕ := parseBinFrom xs 0

def pEndRaw (xs : List Bool) : ℕ := binEndAfter xs 0

def rRaw (xs : List Bool) : ℕ := parseBinFrom xs (pEndRaw xs + 2)

def qRaw (xs : List Bool) : ℕ :=
  prodList (((List.range xs.length).filter (fun i => decide (i < rRaw xs))).map (fun _ => pRaw xs))

def labWRaw (xs : List Bool) : ℕ := (qRaw xs * qRaw xs - 1).bits.length

lemma poly_pRaw : Automatic.Poly pRaw :=
  poly_parseBinFrom_comp Automatic.Poly.identity (Automatic.Poly.const 0)

lemma poly_pEndRaw : Automatic.Poly pEndRaw :=
  poly_binEndAfter_comp Automatic.Poly.identity (Automatic.Poly.const 0)

lemma poly_rRaw : Automatic.Poly rRaw :=
  poly_parseBinFrom_comp Automatic.Poly.identity
    (poly_natAdd_comp poly_pEndRaw (Automatic.Poly.const 2))

lemma poly_qRaw : Automatic.Poly qRaw := by
  unfold qRaw
  have hfilt : Automatic.Poly (fun xs : List Bool => (List.range xs.length).filter (fun i => decide (i < rRaw xs))) :=
    Automatic.Poly.list_filter (f := fun xs i => decide (i < rRaw xs))
      (Automatic.Poly.nat_lt_comp Automatic.Poly.snd (Automatic.Poly.comp poly_rRaw Automatic.Poly.fst))
      (poly_list_indices_comp Automatic.Poly.identity)
  exact poly_prodList_comp (Automatic.Poly.list_map (Automatic.Poly.comp poly_pRaw Automatic.Poly.fst) hfilt)

lemma poly_labWRaw : Automatic.Poly labWRaw := by
  unfold labWRaw
  exact Automatic.Poly.comp Automatic.Poly.list_length
    (poly_natBits_comp (poly_natSub_comp (poly_natMul_comp poly_qRaw poly_qRaw) (Automatic.Poly.const 1)))

lemma flatMap_encBin_length_ge (l : List ℕ) (f : ℕ → ℕ) :
    2 * l.length ≤ (l.flatMap (fun j => encBin (f j))).length := by
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, encBin_length]; omega

lemma encData_eq_encBin_p_r (D : FieldData) :
    ∃ suf : List Bool, D.encData = encBin D.p ++ encBin D.r ++ suf := by
  unfold FieldData.encData; simp only [List.append_assoc]; exact ⟨_, rfl⟩

lemma encData_length_ge_r (D : FieldData) : D.r ≤ D.encData.length := by
  unfold FieldData.encData
  have h2 := flatMap_encBin_length_ge (List.range (D.r + 1)) (fun j => (D.f.coeff j).val)
  simp only [List.length_append, List.length_range] at *; omega

lemma encData_length_ge_p_bits (D : FieldData) : D.p.bits.length ≤ D.encData.length := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  rw [hsuf, List.length_append, List.length_append, encBin_length]; omega

lemma pRaw_encData (D : FieldData) (k : ℕ) : pRaw (D.encData ++ encNat k) = D.p := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold pRaw
  have h : D.encData ++ encNat k = [] ++ encBin D.p ++ (encBin D.r ++ suf ++ encNat k) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h]; exact parseBinFrom_eq [] D.p (encBin D.r ++ suf ++ encNat k) ⟨0, rfl⟩

lemma pEndRaw_encData (D : FieldData) (k : ℕ) : pEndRaw (D.encData ++ encNat k) = 2 * D.p.bits.length := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold pEndRaw
  have h : D.encData ++ encNat k = [] ++ encBin D.p ++ (encBin D.r ++ suf ++ encNat k) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h]; simpa using binEndAfter_eq [] D.p (encBin D.r ++ suf ++ encNat k) ⟨0, rfl⟩

lemma rRaw_encData (D : FieldData) (k : ℕ) : rRaw (D.encData ++ encNat k) = D.r := by
  obtain ⟨suf, hsuf⟩ := encData_eq_encBin_p_r D
  unfold rRaw; rw [pEndRaw_encData]
  have hpre : (encBin D.p).length = 2 * D.p.bits.length + 2 := encBin_length D.p
  have h : D.encData ++ encNat k = encBin D.p ++ encBin D.r ++ (suf ++ encNat k) := by
    rw [hsuf]; simp [List.append_assoc]
  rw [h, ← hpre]
  exact parseBinFrom_eq (encBin D.p) D.r (suf ++ encNat k) ⟨D.p.bits.length + 1, by rw [hpre]; omega⟩

lemma qRaw_encData (D : FieldData) (k : ℕ) : qRaw (D.encData ++ encNat k) = D.q := by
  unfold qRaw; rw [rRaw_encData, pRaw_encData, filter_range_lt_eq ((encData_length_ge_r D).trans (by simp))]
  have hrep : (List.range D.r).map (fun _ => D.p) = List.replicate D.r D.p := by
    apply List.ext_getElem <;> simp
  rw [hrep, prodList_replicate]; rfl

lemma labWRaw_encData (D : FieldData) (k : ℕ) : labWRaw (D.encData ++ encNat k) = D.labW := by
  unfold labWRaw; rw [qRaw_encData]
  have hq : 2 ≤ D.q := D.one_lt_q
  have h4 : 4 ≤ D.q * D.q := Nat.mul_le_mul hq hq
  have hle : D.labW ≤ (D.q * D.q - 1).bits.length := by
    unfold FieldData.labW
    rw [Nat.clog_le_iff_le_pow (by decide), sq]
    have hlt := natBits_length_le_iff.mp (le_refl (D.q * D.q - 1).bits.length)
    omega
  have hge : (D.q * D.q - 1).bits.length ≤ D.labW := by
    rw [natBits_length_le_iff]
    have hp := Nat.le_pow_clog (by decide : 1 < 2) (D.q ^ 2)
    change D.q ^ 2 ≤ 2 ^ D.labW at hp
    rw [sq] at hp; omega
  omega

def fuelTake (fuel : List ℕ) (n : ℕ) : List ℕ := fuel.filter (fun i => decide (i < n))

def encNatFuel (fuel : List ℕ) (n : ℕ) : List Bool := ((fuelTake fuel n).map (fun _ => true)) ++ [false]

def encRawInstrFuel (fuel : List ℕ) (g : ℕ × ℕ × ℕ) : List Bool :=
  if g.1 = 4 then encNatFuel fuel g.1 ++ encNatFuel fuel g.2.1 ++ encNatFuel fuel g.2.2
  else encNatFuel fuel g.1 ++ encNatFuel fuel g.2.1

def encRawLayerFuel (fuel : List ℕ) (gs : List (ℕ × ℕ × ℕ)) : List Bool :=
  encNatFuel fuel gs.length ++ gs.flatMap (encRawInstrFuel fuel)

lemma flatMap_const_length {α β : Type} (xs : List α) (c : List β) :
    (xs.flatMap (fun _ => c)).length = xs.length * c.length := by
  induction xs with | nil => simp | cons _ _ ih => simp [ih, Nat.succ_mul, Nat.add_comm]

lemma poly_fuelTake : Automatic.Poly (fun p : List ℕ × ℕ => fuelTake p.1 p.2) := by
  unfold fuelTake
  exact Automatic.Poly.list_filter
    (Automatic.Poly.nat_lt_comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.fst))
    Automatic.Poly.fst

lemma poly_encNatFuel : Automatic.Poly (fun p : List ℕ × ℕ => encNatFuel p.1 p.2) := by
  unfold encNatFuel
  exact poly_append_comp (Automatic.Poly.list_map (Automatic.Poly.const true) poly_fuelTake) (Automatic.Poly.const [false])

lemma poly_encNatFuel_comp {α : Type} [Automatic.Coding α] {fuel : α → List ℕ} {n : α → ℕ}
    (hf : Automatic.Poly fuel) (hn : Automatic.Poly n) : Automatic.Poly (fun x => encNatFuel (fuel x) (n x)) := by
  rcases hf with ⟨Pf⟩; rcases hn with ⟨Pn⟩; rcases poly_encNatFuel with ⟨Pe⟩
  exact ⟨((Pf.fanout Pn).comp Pe).congr _ (fun _ => rfl)⟩

lemma poly_encRawInstrFuel : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => encRawInstrFuel p.1 p.2) := by
  unfold encRawInstrFuel
  have hF : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => p.1) := Automatic.Poly.fst
  have hg1 : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => p.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.snd
  have hg21 : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => p.2.2.1) :=
    Automatic.Poly.comp Automatic.Poly.fst (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have hg22 : Automatic.Poly (fun p : List ℕ × (ℕ × ℕ × ℕ) => p.2.2.2) :=
    Automatic.Poly.comp Automatic.Poly.snd (Automatic.Poly.comp Automatic.Poly.snd Automatic.Poly.snd)
  have h12 := poly_append_comp (poly_encNatFuel_comp hF hg1) (poly_encNatFuel_comp hF hg21)
  exact Automatic.Poly.ite_prop (Automatic.Poly.nat_eq_comp hg1 (Automatic.Poly.const 4))
    (poly_append_comp h12 (poly_encNatFuel_comp hF hg22)) h12

lemma poly_encRawLayerFuel : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => encRawLayerFuel p.1 p.2) := by
  unfold encRawLayerFuel
  have hF : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => p.1) := Automatic.Poly.fst
  have hgs : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => p.2) := Automatic.Poly.snd
  have hlen : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => p.2.length) :=
    Automatic.Poly.comp Automatic.Poly.list_length hgs
  have hmap : Automatic.Poly (fun p : List ℕ × List (ℕ × ℕ × ℕ) => p.2.flatMap (encRawInstrFuel p.1)) :=
    Automatic.Poly.list_flatMap
      (Automatic.Poly.comp poly_encRawInstrFuel
        (Automatic.Poly.pair (Automatic.Poly.comp Automatic.Poly.fst Automatic.Poly.fst) Automatic.Poly.snd))
      hgs
  exact poly_append_comp (poly_encNatFuel_comp hF hlen) hmap

lemma poly_encRawLayerFuel_comp {α : Type} [Automatic.Coding α] {fuel : α → List ℕ}
    {gs : α → List (ℕ × ℕ × ℕ)} (hf : Automatic.Poly fuel) (hgs : Automatic.Poly gs) :
    Automatic.Poly (fun x => encRawLayerFuel (fuel x) (gs x)) := by
  rcases hf with ⟨Pf⟩; rcases hgs with ⟨Pgs⟩; rcases poly_encRawLayerFuel with ⟨Pe⟩
  exact ⟨((Pf.fanout Pgs).comp Pe).congr _ (fun _ => rfl)⟩

lemma encNatFuel_eq {F n : ℕ} (hn : n ≤ F) : encNatFuel (List.range F) n = encNat n := by
  unfold encNatFuel fuelTake encNat
  rw [filter_range_lt_eq hn]
  have hrep : (List.range n).map (fun _ => true) = List.replicate n true := by apply List.ext_getElem <;> simp
  rw [hrep]

def toRawInstr {n : ℕ} : Instr n → ℕ × ℕ × ℕ
  | .h i => (0, i.val, 0)
  | .s i => (1, i.val, 0)
  | .t i => (2, i.val, 0)
  | .x i => (3, i.val, 0)
  | .cnot i j _ => (4, i.val, j.val)

lemma encRawInstrFuel_eq {F m : ℕ} (h4 : 4 ≤ F) (hm : m ≤ F) (g : Instr m) :
    encRawInstrFuel (List.range F) (toRawInstr g) = encInstr g := by
  cases g with
  | h i => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 0 ≤ F), encNatFuel_eq (by omega : i.val ≤ F)]
  | s i => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 1 ≤ F), encNatFuel_eq (by omega : i.val ≤ F)]
  | t i => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 2 ≤ F), encNatFuel_eq (by omega : i.val ≤ F)]
  | x i => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq (by omega : 3 ≤ F), encNatFuel_eq (by omega : i.val ≤ F)]
  | cnot i j _ => simp [toRawInstr, encRawInstrFuel, encInstr, encNatFuel_eq h4, encNatFuel_eq (by omega : i.val ≤ F), encNatFuel_eq (by omega : j.val ≤ F)]

lemma encRawLayerFuel_eq {F m : ℕ} (h4 : 4 ≤ F) (hm : m ≤ F) (c : List (Instr m)) (hc : c.length ≤ F) :
    encRawLayerFuel (List.range F) (c.map toRawInstr) = encLayer c := by
  unfold encRawLayerFuel encLayer encStr
  simp only [List.length_map]; rw [encNatFuel_eq hc, List.flatMap_map]; congr 1
  induction c with
  | nil => rfl
  | cons g gs ih => simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, encRawInstrFuel_eq h4 hm g, ih (by simp at hc; omega)]

lemma labW_le_two_encData_sq (D : FieldData) : D.labW ≤ 2 * D.encData.length ^ 2 := by
  have hp : D.p < 2 ^ D.p.bits.length := natBits_length_le_iff.mp le_rfl
  have hq : D.q < 2 ^ (D.p.bits.length * D.r) := by
    change D.p ^ D.r < 2 ^ (D.p.bits.length * D.r)
    rw [Nat.pow_mul]; exact Nat.pow_lt_pow_left hp (by have := D.hr; omega)
  have hq2 : D.q ^ 2 < 2 ^ (2 * D.p.bits.length * D.r) := by
    calc D.q ^ 2 = D.q * D.q := sq D.q
      _ < 2 ^ (D.p.bits.length * D.r) * 2 ^ (D.p.bits.length * D.r) := Nat.mul_lt_mul_of_lt_of_lt hq hq
      _ = 2 ^ (2 * D.p.bits.length * D.r) := by rw [← Nat.pow_add]; ring_nf
  have hclog : D.labW ≤ 2 * D.p.bits.length * D.r := by
    unfold FieldData.labW; rw [Nat.clog_le_iff_le_pow (by decide)]; exact le_of_lt hq2
  have hmul_len := Nat.mul_le_mul (encData_length_ge_p_bits D) (encData_length_ge_r D)
  calc D.labW ≤ 2 * D.p.bits.length * D.r := hclog
    _ = 2 * (D.p.bits.length * D.r) := Nat.mul_assoc 2 _ _
    _ ≤ 2 * (D.encData.length * D.encData.length) := Nat.mul_le_mul_left 2 hmul_len
    _ = 2 * D.encData.length ^ 2 := by rw [sq]

end PolyTimeBuilders

section Top
open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary
open Automatic

def fa (xs : List Bool) : List Bool := true :: true :: xs
def fb (xs : List Bool) : List Bool := (fa xs).flatMap fun _ => fa xs
def fc (xs : List Bool) : List Bool := (fb xs).flatMap fun _ => fb xs
def fd (xs : List Bool) : List Bool := (fc xs).flatMap fun _ => fc xs
def fe (xs : List Bool) : List Bool := (fd xs).flatMap fun _ => fd xs
def cube64 : List ℕ :=
  (List.range 64).flatMap fun _ => (List.range 64).flatMap fun _ => List.range 64
def fuelBig (xs : List Bool) : List ℕ := (fe xs).flatMap fun _ => cube64
def fuelI (xs : List Bool) : List ℕ := List.range (fuelBig xs).length

lemma fuelBig_length (xs : List Bool) : (fuelBig xs).length = 262144 * (xs.length + 2) ^ 16 := by
  unfold fuelBig fe fd fc fb fa cube64
  simp only [flatMap_const_length, List.length_range, List.length_cons]
  ring

lemma poly_fuelI : Automatic.Poly fuelI := by
  have ha : Automatic.Poly fa :=
    poly_cons_comp (Automatic.Poly.const true)
      (poly_cons_comp (Automatic.Poly.const true) Automatic.Poly.identity)
  have hb : Automatic.Poly fb :=
    Automatic.Poly.list_flatMap (f := fun xs (_ : Bool) => fa xs) (poly_comp_fst ha) ha
  have hc : Automatic.Poly fc :=
    Automatic.Poly.list_flatMap (f := fun xs (_ : Bool) => fb xs) (poly_comp_fst hb) hb
  have hd : Automatic.Poly fd :=
    Automatic.Poly.list_flatMap (f := fun xs (_ : Bool) => fc xs) (poly_comp_fst hc) hc
  have he : Automatic.Poly fe :=
    Automatic.Poly.list_flatMap (f := fun xs (_ : Bool) => fd xs) (poly_comp_fst hd) hd
  have hbig : Automatic.Poly fuelBig :=
    Automatic.Poly.list_flatMap (f := fun (_ : List Bool) (_ : Bool) => cube64)
      (Automatic.Poly.const cube64) he
  exact poly_list_indices_comp hbig

lemma labW_pos (D : FieldData) : 0 < D.labW := Nat.lt_of_lt_of_le (digitW_pos D) (digitW_le_labW D)

end Top

end BTC

namespace BTC

open GL2QFT GL2QFT.Circuits GL2QFT.Supplement GL2QFT.Supplement.TotalA
  GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity

section Gates
open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary
open Automatic

/-! ### Exact gate lists as uniform implementations -/

lemma embedVec_eq_sum {X : Type} [Fintype X] {n : ℕ} (c : X → Qubits n)
    (ψ : EuclideanSpace ℂ X) : embedVec c ψ = ∑ x : X, ψ x • ket (c x) := by
  apply WithLp.ofLp_injective; funext q; rw [ofLp_sum, Finset.sum_apply]
  simp [embedVec, ket_apply, eq_comm]

/-- A circuit whose action on every encoded basis state is the corresponding column of `Φ`
implements `Φ` exactly. -/
lemma implements_of_act_ket {X Y : Type} [Fintype X] [Fintype Y] {n : ℕ}
    (U : Matrix (Qubits n) (Qubits n) ℂ) (cin : X → Qubits n) (cout : Y → Qubits n)
    (Φ : Matrix Y X ℂ) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ x, act U (ket (cin x)) = ∑ y : Y, Φ y x • ket (cout y)) :
    Implements U cin cout Φ ε := by
  intro ψ
  have hact : act U (embedVec cin ψ) =
      embedVec cout (WithLp.toLp 2 (Φ.mulVec (WithLp.ofLp ψ))) := by
    rw [embedVec_eq_sum, embedVec_eq_sum, act_sum]
    simp only [act_smul, h, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  rw [hact, sub_self, norm_zero]; exact mul_nonneg hε (norm_nonneg ψ)

lemma fuel_ge (xs : List Bool) : 262144 ≤ (fuelBig xs).length := by
  rw [fuelBig_length]
  have : 1 ≤ (xs.length + 2) ^ 16 := Nat.one_le_pow _ _ (by omega)
  omega

/-- A fixed gate list, printed on a polynomial-time computable number of wires, that implements
`Φ D` exactly is a uniform implementation. -/
theorem gates_uniform {P : FieldData → Prop} {X Y : FieldData → Type} [∀ D, Fintype (X D)]
    [∀ D, Fintype (Y D)] {inW outW : FieldData → ℕ}
    (cin : ∀ D, X D → Qubits (inW D)) (cout : ∀ D, Y D → Qubits (outW D))
    (Φ : ∀ D, Matrix (Y D) (X D) ℂ) (W : FieldData → ℕ) (WRaw : List Bool → ℕ)
    (hWP : Automatic.Poly WRaw) (gs : List (ℕ × ℕ × ℕ)) (hgs : gs.length ≤ 262144)
    (circ : ∀ D, List (Instr (W D)))
    (hWeq : ∀ D, P D → ∀ k, WRaw (D.encData ++ encNat k) = W D)
    (hWle : ∀ D, P D → ∀ k, W D ≤ (fuelBig (D.encData ++ encNat k)).length)
    (hin : ∀ D, P D → inW D ≤ W D) (hout : ∀ D, P D → outW D ≤ W D)
    (hraw : ∀ D, P D → (circ D).map toRawInstr = gs)
    (himp : ∀ D, P D → ∀ k : ℕ, Implements (circUnitary (circ D))
        (fun x => padTo (W D) (cin D x)) (fun y => padTo (W D) (cout D y)) (Φ D)
        ((1 / 2 : ℝ) ^ k)) :
    UniformlyImplementsOn P cin cout Φ := by
  refine ⟨fun D _ => W D, fun D _ => circ D,
    fun xs => encNatFuel (fuelI xs) (WRaw xs) ++ encRawLayerFuel (fuelI xs) gs,
    gs.length, polyTime_of_automatic_str (poly_append_comp (poly_encNatFuel_comp poly_fuelI hWP)
      (poly_encRawLayerFuel_comp poly_fuelI (Automatic.Poly.const gs))),
    fun D hD k => ?_, fun D hD k => ?_, fun D hD k => ⟨hin D hD, hout D hD, himp D hD k⟩⟩
  · have hW := hWle D hD k
    have hF := fuel_ge (D.encData ++ encNat k)
    have hlen : (circ D).length = gs.length := by rw [← hraw D hD, List.length_map]
    dsimp only [fuelI]
    rw [hWeq D hD k, encNatFuel_eq hW, ← hraw D hD,
      encRawLayerFuel_eq (by omega) hW _ (by omega)]
  · have hlen : (circ D).length = gs.length := by rw [← hraw D hD, List.length_map]
    rw [hlen]
    calc gs.length = gs.length * 1 := (Nat.mul_one _).symm
      _ ≤ gs.length * (Nat.log 2 D.q + k + 2) ^ gs.length :=
          Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))

/-- Bits of a padded code with one leading Boolean wire. -/
lemma pad_bool_apply {B : Type} {m n : ℕ} (cb : B → Qubits m) (b : Bool) (v : B) (i : Fin n) :
    padTo n (boolAppCode cb (b, v)) i =
      if i.val = 0 then b else (if h : i.val - 1 < m then cb v ⟨i.val - 1, h⟩ else false) := by
  simp only [padTo, boolAppCode]
  by_cases h0 : i.val = 0
  · have hlt : i.val < 1 + m := by omega
    rw [dif_pos hlt, if_pos h0]
    have he : (⟨i.val, hlt⟩ : Fin (1 + m)) = Fin.castAdd m (⟨0, by omega⟩ : Fin 1) :=
      Fin.ext (by simp [h0])
    rw [he, Fin.append_left]
  · rw [if_neg h0]
    by_cases h1 : i.val < 1 + m
    · have h2 : i.val - 1 < m := by omega
      rw [dif_pos h1, dif_pos h2]
      have he : (⟨i.val, h1⟩ : Fin (1 + m)) = Fin.natAdd 1 ⟨i.val - 1, h2⟩ :=
        Fin.ext (by simp; omega)
      rw [he, Fin.append_right]
    · rw [dif_neg h1, dif_neg (by omega)]

/-- The Hadamard gate on a leading Boolean register, tensored with the identity. -/
def hadB (B : Type) : Matrix (Bool × B) (Bool × B) ℂ :=
  Matrix.of fun y x =>
    if y.2 = x.2 then FieldData.isqrt 2 * (if y.1 && x.1 then -1 else 1) else 0

lemma had_front {B : Type} [Fintype B] {m n : ℕ} (cb : B → Qubits m) (hn : 1 + m ≤ n)
    (ε : ℝ) (hε : 0 ≤ ε) :
    Implements (circUnitary [Instr.h (⟨0, by omega⟩ : Fin n)])
      (fun x : Bool × B => padTo n (boolAppCode cb x))
      (fun y : Bool × B => padTo n (boolAppCode cb y)) (hadB B) ε := by
  refine implements_of_act_ket _ _ _ _ _ hε fun x => ?_
  obtain ⟨b, v⟩ := x
  rw [act_h_ket]
  have hq0 : padTo n (boolAppCode cb (b, v)) ⟨0, by omega⟩ = b := by
    rw [pad_bool_apply]; simp
  have hup : ∀ b' : Bool, Function.update (padTo n (boolAppCode cb (b, v))) ⟨0, by omega⟩ b' =
      padTo n (boolAppCode cb (b', v)) := by
    intro b'; funext i
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi; rw [Function.update_self, pad_bool_apply]; simp
    · have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
      rw [Function.update_of_ne hi, pad_bool_apply, pad_bool_apply, if_neg hne, if_neg hne]
  rw [hq0, hup false, hup true, Fintype.sum_prod_type]
  simp only [hadB, Matrix.of_apply, Fintype.sum_bool, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  simp only [FieldData.isqrt, Complex.ofReal_inv]
  cases b <;> simp [smul_add, add_comm]

/-- The sign gate `Z = S²` on the leading wire of a code whose first bit is `flag`. -/
lemma z_front {X : Type} [Fintype X] [DecidableEq X] {m n : ℕ} (c : X → Qubits m)
    (flag : X → Bool)
    (hm : 0 < m) (hmn : m ≤ n) (hflag : ∀ x, c x ⟨0, hm⟩ = flag x) (ε : ℝ) (hε : 0 ≤ ε) :
    Implements (circUnitary [Instr.s (⟨0, by omega⟩ : Fin n), Instr.s ⟨0, by omega⟩])
      (fun x => padTo n (c x)) (fun y => padTo n (c y))
      (Matrix.diagonal fun x => if flag x then (-1 : ℂ) else 1) ε := by
  refine implements_of_act_ket _ _ _ _ _ hε fun x => ?_
  have h2 : ([Instr.s (⟨0, by omega⟩ : Fin n), Instr.s ⟨0, by omega⟩] : List (Instr n)) =
      [Instr.s ⟨0, by omega⟩] ++ [Instr.s ⟨0, by omega⟩] := rfl
  rw [h2, circUnitary_append, act_mul, act_s_ket, act_smul, act_s_ket, smul_smul]
  have hq0 : padTo n (c x) ⟨0, by omega⟩ = flag x := by
    simp only [padTo, dif_pos hm]; exact hflag x
  rw [hq0, Finset.sum_eq_single x]
  · rw [Matrix.diagonal_apply_eq]; cases flag x <;> simp
  · intro y _ hy; rw [Matrix.diagonal_apply_ne _ hy, zero_smul]
  · intro h; exact absurd (Finset.mem_univ x) h

lemma width_fuel (D : FieldData) (k : ℕ) :
    1 + (D.r + 1) * D.labW ≤ (fuelBig (D.encData ++ encNat k)).length ∧
    1 + 2 * D.r * D.labW ≤ (fuelBig (D.encData ++ encNat k)).length := by
  rw [fuelBig_length]
  obtain ⟨X, hX⟩ : ∃ X, (D.encData ++ encNat k).length + 2 = X := ⟨_, rfl⟩
  rw [hX]
  have hlen : D.encData.length ≤ X := by rw [← hX, List.length_append]; omega
  have hr : D.r ≤ X := le_trans (encData_length_ge_r D) hlen
  have hL : D.labW ≤ 2 * X ^ 2 :=
    le_trans (labW_le_two_encData_sq D) (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hlen 2))
  have hX2 : 2 ≤ X := by omega
  have h3 : X ^ 3 ≤ X ^ 16 := Nat.pow_le_pow_right (by omega) (by omega)
  have hpos : 1 ≤ X ^ 16 := Nat.one_le_pow _ _ (by omega)
  have hA : (D.r + 1) * D.labW ≤ 4 * X ^ 3 := by
    calc (D.r + 1) * D.labW ≤ (2 * X) * (2 * X ^ 2) := Nat.mul_le_mul (by omega) hL
      _ = 4 * X ^ 3 := by ring
  have hB : 2 * D.r * D.labW ≤ 4 * X ^ 3 := by
    calc 2 * D.r * D.labW ≤ (2 * X) * (2 * X ^ 2) := Nat.mul_le_mul (by omega) hL
      _ = 4 * X ^ 3 := by ring
  constructor <;> omega

/-- The Hadamard gate on the selector qubit in front of a tagged field register. -/
theorem had_uniform :
    UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D => boolAppCode (fun t : D.Fq => D.tagCode (.inl t)))
      (fun D => boolAppCode (fun t : D.Fq => D.tagCode (.inl t)))
      (fun D => hadB D.Fq) := by
  refine gates_uniform (P := fun D => 2 < D.q) _ _ _ (fun D => 1 + (D.r + 1) * D.labW)
    (fun xs => 1 + (rRaw xs + 1) * labWRaw xs) ?_ [(0, 0, 0)] (by simp)
    (fun D => [Instr.h ⟨0, by omega⟩]) ?_ ?_ ?_ ?_ ?_ ?_
  · exact poly_natAdd_comp (Automatic.Poly.const 1)
      (poly_natMul_comp (poly_natAdd_comp poly_rRaw (Automatic.Poly.const 1)) poly_labWRaw)
  · intro D _ k; rw [rRaw_encData, labWRaw_encData]
  · intro D _ k; exact (width_fuel D k).1
  · intro D _; exact le_rfl
  · intro D _; exact le_rfl
  · intro D _; simp only [List.map_cons, List.map_nil, toRawInstr]
  · intro D _ k; exact had_front _ le_rfl _ (by positivity)

/-- The sign gate on the split/nonsplit flag of the branch register. -/
theorem z_uniform :
    UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D (b : BranchSrc D) => boolAppCode (fq2Code D) b.val)
      (fun D (b : BranchSrc D) => boolAppCode (fq2Code D) b.val)
      (fun D => Matrix.diagonal fun b : BranchSrc D => if b.val.1 then (-1 : ℂ) else 1) := by
  refine gates_uniform (P := fun D => 2 < D.q) _ _ _ (fun D => 1 + 2 * D.r * D.labW)
    (fun xs => 1 + 2 * rRaw xs * labWRaw xs) ?_ [(1, 0, 0), (1, 0, 0)] (by simp)
    (fun D => [Instr.s ⟨0, by omega⟩, Instr.s ⟨0, by omega⟩]) ?_ ?_ ?_ ?_ ?_ ?_
  · exact poly_natAdd_comp (Automatic.Poly.const 1)
      (poly_natMul_comp (poly_natMul_comp (Automatic.Poly.const 2) poly_rRaw) poly_labWRaw)
  · intro D _ k; rw [rRaw_encData, labWRaw_encData]
  · intro D _ k; exact (width_fuel D k).2
  · intro D _; exact le_rfl
  · intro D _; exact le_rfl
  · intro D _; simp only [List.map_cons, List.map_nil, toRawInstr]
  · intro D _ k
    have hflag : ∀ b : BranchSrc D,
        boolAppCode (fq2Code D) b.val (⟨0, by omega⟩ : Fin (1 + 2 * D.r * D.labW)) = b.val.1 := by
      intro b
      have he : (⟨0, by omega⟩ : Fin (1 + 2 * D.r * D.labW)) =
          Fin.castAdd (2 * D.r * D.labW) (⟨0, by omega⟩ : Fin 1) := Fin.ext rfl
      rw [he]
      exact Fin.append_left _ _ _
    have key := z_front (X := BranchSrc D) (m := 1 + 2 * D.r * D.labW)
      (n := 1 + 2 * D.r * D.labW)
      (fun b : BranchSrc D => boolAppCode (fq2Code D) b.val) (fun b : BranchSrc D => b.val.1)
      (by omega) le_rfl hflag ((1 / 2 : ℝ) ^ k) (by positivity)
    exact key

end Gates

end BTC

namespace BRR

open GL2QFT GL2QFT.Circuits GL2QFT.Supplement GL2QFT.Supplement.TotalA
  GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity

section Math
open Polynomial
set_option backward.isDefEq.respectTransparency false

/-! ### Roots of `X² − X + t` in the quadratic extension -/

lemma field_card (D : FieldData) : Fintype.card D.Fq = D.q := by
  rw [Module.card_eq_pow_finrank (K := ZMod D.p), ZMod.card,
    (AdjoinRoot.powerBasis' D.f_monic).finrank, AdjoinRoot.powerBasis'_dim, D.f_deg]
  rfl

lemma card_extension (D : FieldData) : Fintype.card D.Fq2 = D.q ^ 2 := by
  rw [Module.card_eq_pow_finrank (K := D.Fq), field_card,
    (AdjoinRoot.powerBasis' D.F_monic).finrank, AdjoinRoot.powerBasis'_dim, D.F_deg]

lemma frob_other_root (D : FieldData) (t : D.Fq) (z : D.Fq2)
    (hn : ¬ ∃ x : D.Fq, x ^ 2 - x + t = 0)
    (hz : z ^ 2 - z + algebraMap D.Fq D.Fq2 t = 0) : z ^ D.q ≠ z ∧ z ^ D.q = 1 - z := by
  have : IsDomain D.Fq2 := inferInstance
  have : NoZeroDivisors D.Fq2 := inferInstance
  let A := algebraMap D.Fq D.Fq2
  let F := FiniteField.frobeniusAlgHom D.Fq D.Fq2
  have hF : F z = z ^ D.q := by change z ^ Fintype.card D.Fq = _; rw [field_card]
  have hz' : (z ^ D.q) ^ 2 - z ^ D.q + A t = 0 := by
    have h := congrArg F hz
    simpa only [map_add, map_sub, map_pow, AlgHom.commutes, map_zero, hF, A] using h
  have hne : z ^ D.q ≠ z := by
    intro h
    have hs : (Polynomial.X ^ D.q - Polynomial.X : D.Fq[X]).Splits := by
      rw [← field_card, ← Nat.card_eq_fintype_card]
      exact Polynomial.splits_X_pow_nat_card_sub_X
    have hmem := hs.mem_range_of_isRoot (FiniteField.X_pow_card_sub_X_ne_zero D.Fq D.one_lt_q)
      (i := A) (x := z) (by simp [Polynomial.IsRoot, h])
    obtain ⟨x, hx⟩ := hmem
    apply hn
    refine ⟨x, A.injective ?_⟩
    rw [map_add, map_sub, map_pow, map_zero, hx]
    exact hz
  refine ⟨hne, ?_⟩
  have hp : (z ^ D.q - z) * (z ^ D.q + z - 1) = 0 := by
    linear_combination hz' - hz
  have := (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hne)
  linear_combination this

lemma ratio_inverse {K : Type*} [Field K] (x : K) (hy : 1 - x ≠ 0) :
    (1 + x / (1 - x))⁻¹ = 1 - x ∧ (x / (1 - x)) / (1 + x / (1 - x)) = x := by
  have hs : 1 + x / (1 - x) = (1 - x)⁻¹ := by field_simp; ring
  rw [hs, inv_inv, div_inv_eq_mul, div_mul_cancel₀ _ hy]
  exact ⟨rfl, rfl⟩

lemma other_root {K : Type*} [Field K] {t x : K} (hx : x ^ 2 - x + t = 0) :
    ∀ z : K, z ^ 2 - z + t = 0 ↔ z = x ∨ z = 1 - x := by
  intro z
  constructor
  · intro hz
    have h : (z - x) * (z - (1 - x)) = 0 := by linear_combination hz - hx
    simpa [sub_eq_zero] using mul_eq_zero.mp h
  · rintro (rfl | rfl) <;> linear_combination hx

lemma root_nonzero {K : Type*} [Field K] {t x : K} (ht : t ≠ 0)
    (hx : x ^ 2 - x + t = 0) : x ≠ 0 ∧ 1 - x ≠ 0 := by
  constructor
  · rintro rfl
    simp [ht] at hx
  · intro he
    have := (sub_eq_zero.mp he).symm
    simp [this, ht] at hx

lemma ratio_fingerprint {K : Type*} [Field K] {t x : K} (hy : 1 - x ≠ 0)
    (hx : x ^ 2 - x + t = 0) : t * (1 + x / (1 - x)) ^ 2 = x / (1 - x) := by
  have hs : 1 + x / (1 - x) = (1 - x)⁻¹ := by field_simp; ring
  have ht : t = x * (1 - x) := by linear_combination hx
  rw [hs, ht]
  field_simp

lemma ratio_pow_one {K : Type*} [Field K] {z : K} {q : ℕ}
    (hz : z ≠ 0) (h : (z ^ q) ^ q = z) : (z / z ^ q) ^ (q + 1) = 1 := by
  rw [pow_succ, div_pow, h]
  field_simp

lemma norm_one_ratio (D : FieldData) (z : D.Fq2) (hz : z ≠ 0) :
    (z / z ^ D.q) ^ (D.q + 1) = 1 := by
  have : IsDomain D.Fq2 := inferInstance
  have h := FiniteField.pow_card z
  rw [card_extension, pow_two, pow_mul] at h
  exact ratio_pow_one hz h

/-- For a parameter other than `1/4`, the two roots are different, so the ratio is not one. -/
lemma root_ratio_ne_one (D : FieldData) {t : D.Fq} {x : D.Fq2}
    (hmid : ¬ (ringChar D.Fq ≠ 2 ∧ t = (4 : D.Fq)⁻¹))
    (hx : x ^ 2 - x + algebraMap D.Fq D.Fq2 t = 0) (hy : 1 - x ≠ 0) : x / (1 - x) ≠ 1 := by
  intro he
  have hd : (2 : D.Fq2) * x = 1 := by
    have := (div_eq_iff hy).mp he
    linear_combination this
  have htwo2 : (2 : D.Fq2) ≠ 0 := by intro h; simp [h] at hd
  have htwo : (2 : D.Fq) ≠ 0 := by
    intro h
    apply htwo2
    rw [← map_ofNat (algebraMap D.Fq D.Fq2) 2, h, map_zero]
  have hc : ringChar D.Fq ≠ 2 := by
    intro hc
    have : CharP D.Fq 2 := ringChar.of_eq hc
    exact htwo (by exact_mod_cast CharP.cast_eq_zero D.Fq 2)
  apply hmid
  refine ⟨hc, ?_⟩
  have hx2 : x = (2 : D.Fq2)⁻¹ := by
    exact eq_inv_of_mul_eq_one_left (by rwa [mul_comm x (2 : D.Fq2)])
  apply (algebraMap D.Fq D.Fq2).injective
  rw [map_inv₀, map_ofNat]
  rw [hx2] at hx
  have hfour : (4 : D.Fq2) ≠ 0 := by convert mul_ne_zero htwo2 htwo2 using 1; norm_num
  field_simp [htwo2, hfour] at hx ⊢
  linear_combination hx

/-! ### The branch row of a root -/

lemma bro_zero (D : FieldData) (c : Bool) (z : D.Fq2) :
    branchRatioOf D (c, ((0 : D.Fq), z)) = (c, 1) := by
  simp [branchRatioOf]

lemma bro_snd (D : FieldData) (c : Bool) {t : D.Fq} (z : D.Fq2) (ht : t ≠ 0) :
    (branchRatioOf D (c, (t, z))).2 =
      (if c then 1 - z else z) / (if c then z else 1 - z) := by
  simp [branchRatioOf, ht]

lemma bro_fst (D : FieldData) (c : Bool) {t : D.Fq} (z : D.Fq2) (ht : t ≠ 0) :
    (branchRatioOf D (c, (t, z))).1 = true ↔ ∀ a : D.Fq, algebraMap D.Fq D.Fq2 a ≠ z := by
  simp [branchRatioOf, ht]

/-- The selected root `x`, written so that the ratio is `x / (1 − x)`. -/
lemma sel_ratio {K : Type*} [Field K] (c : Bool) (z : K) :
    (if c then 1 - z else z) / (if c then z else 1 - z) =
      (if c then 1 - z else z) / (1 - (if c then 1 - z else z)) := by
  cases c <;> simp

lemma sel_root {K : Type*} [Field K] (c : Bool) {s z : K} (hz : z ^ 2 - z + s = 0) :
    (if c then 1 - z else z) ^ 2 - (if c then 1 - z else z) + s = 0 := by
  cases c
  · simpa using hz
  · simp only [if_true]
    linear_combination hz

/-- Split case: a root in `F_q` gives a split row. -/
lemma bro_split (D : FieldData) (c : Bool) {t : D.Fq} {z : D.Fq2} (ht : t ≠ 0)
    (hz : z ^ 2 - z + algebraMap D.Fq D.Fq2 t = 0)
    (hin : ¬ ∀ a : D.Fq, algebraMap D.Fq D.Fq2 a ≠ z) :
    ∃ x : D.Fq, x ^ 2 - x + t = 0 ∧
      (branchRatioOf D (c, (t, z))).2 = algebraMap D.Fq D.Fq2 (x / (1 - x)) := by
  obtain ⟨a, hna⟩ := not_forall.mp hin
  have haz : algebraMap D.Fq D.Fq2 a = z := not_not.mp hna
  subst haz
  have ha : a ^ 2 - a + t = 0 := by
    apply (algebraMap D.Fq D.Fq2).injective
    rw [map_add, map_sub, map_pow, map_zero]
    exact hz
  refine ⟨if c then 1 - a else a, sel_root c ha, ?_⟩
  rw [bro_snd D c _ ht, sel_ratio]
  cases c <;> simp

/-- Nonsplit case: a root outside `F_q` gives a nonsplit row. -/
lemma bro_nonsplit (D : FieldData) (c : Bool) {t : D.Fq} {z : D.Fq2}
    (hz : z ^ 2 - z + algebraMap D.Fq D.Fq2 t = 0)
    (hout : ∀ a : D.Fq, algebraMap D.Fq D.Fq2 a ≠ z) (ht : t ≠ 0) :
    (¬ ∃ x : D.Fq, x ^ 2 - x + t = 0) ∧
      ∃ w : D.Fq2, w ^ 2 - w + algebraMap D.Fq D.Fq2 t = 0 ∧
        (branchRatioOf D (c, (t, z))).2 = w / w ^ D.q := by
  have hns : ¬ ∃ x : D.Fq, x ^ 2 - x + t = 0 := by
    rintro ⟨x0, hx0⟩
    have hA : (algebraMap D.Fq D.Fq2 x0) ^ 2 - algebraMap D.Fq D.Fq2 x0 +
        algebraMap D.Fq D.Fq2 t = 0 := by
      rw [← map_pow, ← map_sub, ← map_add, hx0, map_zero]
    rcases (other_root hA z).mp hz with h | h
    · exact hout x0 h.symm
    · exact hout (1 - x0) (by rw [map_sub, map_one]; exact h.symm)
  refine ⟨hns, if c then 1 - z else z, sel_root c hz, ?_⟩
  have hf := frob_other_root D t _ hns (sel_root c hz)
  rw [bro_snd D c _ ht, sel_ratio, hf.2]

/-- The row of a root is a valid branch row. -/
lemma bro_mem (D : FieldData) (c : Bool) (t : D.Fq) {z : D.Fq2}
    (hz : z ^ 2 - z + algebraMap D.Fq D.Fq2 t = 0) :
    ((branchRatioOf D (c, (t, z))).1 = false ∧
        ∃ r : D.Fq, r ≠ 0 ∧ (branchRatioOf D (c, (t, z))).2 = algebraMap D.Fq D.Fq2 r) ∨
      ((branchRatioOf D (c, (t, z))).1 = true ∧ (branchRatioOf D (c, (t, z))).2 ≠ 0 ∧
        (branchRatioOf D (c, (t, z))).2 ^ (D.q + 1) = 1) := by
  have : IsDomain D.Fq2 := inferInstance
  by_cases ht : t = 0
  · subst ht
    rw [bro_zero]
    cases c
    · exact Or.inl ⟨rfl, 1, one_ne_zero, (map_one _).symm⟩
    · exact Or.inr ⟨rfl, one_ne_zero, one_pow _⟩
  · by_cases hout : ∀ a : D.Fq, algebraMap D.Fq D.Fq2 a ≠ z
    · obtain ⟨hns, w, hw, hr⟩ := bro_nonsplit D c hz hout ht
      have hAt : algebraMap D.Fq D.Fq2 t ≠ 0 :=
        (_root_.map_ne_zero (algebraMap D.Fq D.Fq2)).mpr ht
      have hw0 := (root_nonzero hAt hw).1
      refine Or.inr ⟨(bro_fst D c z ht).mpr hout, ?_, ?_⟩
      · rw [hr]; exact div_ne_zero hw0 (pow_ne_zero _ hw0)
      · rw [hr]; exact norm_one_ratio D w hw0
    · obtain ⟨x, hx, hr⟩ := bro_split D c ht hz hout
      have hx0 := root_nonzero ht hx
      refine Or.inl ⟨?_, x / (1 - x), div_ne_zero hx0.1 hx0.2, hr⟩
      cases h : (branchRatioOf D (c, (t, z))).1
      · rfl
      · exact absurd ((bro_fst D c z ht).mp h) hout

/-- The two selector values give different rows. -/
lemma bro_sel_ne (D : FieldData) {t : D.Fq} {z : D.Fq2}
    (hmid : ¬ (ringChar D.Fq ≠ 2 ∧ t = (4 : D.Fq)⁻¹))
    (hz : z ^ 2 - z + algebraMap D.Fq D.Fq2 t = 0) :
    branchRatioOf D (false, (t, z)) ≠ branchRatioOf D (true, (t, z)) := by
  have : IsDomain D.Fq2 := inferInstance
  by_cases ht : t = 0
  · subst ht
    rw [bro_zero, bro_zero]
    intro h
    exact Bool.false_ne_true (congrArg Prod.fst h)
  · intro h
    have hAt : algebraMap D.Fq D.Fq2 t ≠ 0 :=
      (_root_.map_ne_zero (algebraMap D.Fq D.Fq2)).mpr ht
    have hz0 := root_nonzero hAt hz
    have h2 := congrArg Prod.snd h
    rw [bro_snd D false z ht, bro_snd D true z ht, sel_ratio, sel_ratio] at h2
    simp only [Bool.false_eq_true, if_false, if_true] at h2
    have hz1 : (1 - z) ^ 2 - (1 - z) + algebraMap D.Fq D.Fq2 t = 0 := by linear_combination hz
    have hy1 : 1 - (1 - z) ≠ 0 := by rw [sub_sub_cancel]; exact hz0.1
    have e0 := (ratio_inverse z hz0.2).2
    have e1 := (ratio_inverse (1 - z) hy1).2
    have hzz : z = 1 - z :=
      calc z = z / (1 - z) / (1 + z / (1 - z)) := e0.symm
        _ = (1 - z) / (1 - (1 - z)) / (1 + (1 - z) / (1 - (1 - z))) := by rw [h2]
        _ = 1 - z := e1
    apply root_ratio_ne_one D hmid hz hz0.2
    rw [← hzz, div_self hz0.1]

/-- A row and its parameter satisfy the relation `t (1 + ρ)² = ρ`. -/
lemma bro_param (D : FieldData) (c : Bool) {t : D.Fq} {z : D.Fq2}
    (hmid : ¬ (ringChar D.Fq ≠ 2 ∧ t = (4 : D.Fq)⁻¹))
    (hz : z ^ 2 - z + algebraMap D.Fq D.Fq2 t = 0) :
    ((branchRatioOf D (c, (t, z))).2 = 1 ∧ t = 0) ∨
      ((branchRatioOf D (c, (t, z))).2 ≠ 1 ∧
        algebraMap D.Fq D.Fq2 t * (1 + (branchRatioOf D (c, (t, z))).2) ^ 2 =
          (branchRatioOf D (c, (t, z))).2) := by
  have : IsDomain D.Fq2 := inferInstance
  by_cases ht : t = 0
  · subst ht
    rw [bro_zero]
    exact Or.inl ⟨rfl, rfl⟩
  · have hAt : algebraMap D.Fq D.Fq2 t ≠ 0 :=
      (_root_.map_ne_zero (algebraMap D.Fq D.Fq2)).mpr ht
    have hx := sel_root c hz
    have hx0 := root_nonzero hAt hx
    refine Or.inr ?_
    rw [bro_snd D c z ht, sel_ratio]
    exact ⟨root_ratio_ne_one D hmid hx hx0.2, ratio_fingerprint hx0.2 hx⟩

/-! ### Injectivity of the extension-field code -/

lemma digit_bound (D : FieldData) (a : D.Fq) (j : ℕ) : D.digit a j < 2 ^ D.labW := by
  have h := ZMod.val_lt (((AdjoinRoot.modByMonicHom D.f_monic a).coeff j))
  have hq : D.p ≤ D.q := by
    change D.p ≤ D.p ^ D.r
    calc D.p = D.p ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right D.hp.pos D.hr
  have hs : D.q ≤ D.q ^ 2 := by have := D.one_lt_q; nlinarith
  exact h.trans_le (hq.trans (hs.trans (Nat.le_pow_clog (by decide) _)))

lemma pack_inj {m w : ℕ} {v u : Fin m → ℕ} (hv : ∀ i, v i < 2 ^ w) (hu : ∀ i, u i < 2 ^ w)
    (h : packNat m w v = packNat m w u) : v = u := by
  funext i
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < w
  · have hh : i.val * w + j < m * w := calc
        _ < i.val * w + w := by omega
        _ = (i.val + 1) * w := by ring
        _ ≤ _ := Nat.mul_le_mul_right w i.isLt
    have he := congrFun h ⟨_, hh⟩
    have hd : (i.val * w + j) / w = i.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, zero_add]
    have hm : (i.val * w + j) % w = j := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]
    simpa [packNat, hd, hm] using he
  · have hb := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : w ≤ j)
    rw [Nat.testBit_lt_two_pow ((hv i).trans_le hb), Nat.testBit_lt_two_pow ((hu i).trans_le hb)]

lemma base_equal (D : FieldData) {a b : D.Fq} (ha : ∀ j < D.r, D.digit a j = D.digit b j) :
    a = b := by
  apply (AdjoinRoot.powerBasisAux' D.f_monic).repr.injective
  ext i
  rw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun, AdjoinRoot.powerBasisAux'_repr_apply_to_fun]
  apply ZMod.val_injective
  exact ha i.val (D.f_deg ▸ i.isLt)

theorem fq2Code_injective (D : FieldData) : Function.Injective (fq2Code D) := by
  intro z z' hz
  let coeff := fun u : D.Fq2 => (AdjoinRoot.modByMonicHom D.F_monic u).coeff
  let words := fun (u : D.Fq2) (i : Fin (2 * D.r)) =>
    if i.val < D.r then D.digit (coeff u 0) i.val else D.digit (coeff u 1) (i.val - D.r)
  have hword (u : D.Fq2) (i : Fin (2 * D.r)) : words u i < 2 ^ D.labW := by
    unfold words
    split <;> apply digit_bound
  have he := pack_inj (hword z) (hword z') hz
  have h0 : coeff z 0 = coeff z' 0 := by
    apply base_equal D
    intro j hj
    have h := congrFun he ⟨j, by omega⟩
    simpa [words, hj] using h
  have h1 : coeff z 1 = coeff z' 1 := by
    apply base_equal D
    intro j hj
    have h := congrFun he ⟨D.r + j, by omega⟩
    simpa [words] using h
  apply (AdjoinRoot.powerBasisAux' D.F_monic).repr.injective
  ext i
  rw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun, AdjoinRoot.powerBasisAux'_repr_apply_to_fun]
  change coeff z i.val = coeff z' i.val
  have hi : i.val < 2 := D.F_deg ▸ i.isLt
  rcases (show i.val = 0 ∨ i.val = 1 by omega) with h | h
  · rwa [h]
  · rwa [h]

lemma boolApp_injective {X : Type} {m : ℕ} (cx : X → Qubits m) (h : Function.Injective cx) :
    Function.Injective (boolAppCode cx) := by
  rintro ⟨b, x⟩ ⟨b', x'⟩ he
  have hb : b = b' := by
    have := congrFun he (Fin.castAdd m (0 : Fin 1))
    simpa [boolAppCode, Fin.append_left] using this
  have hx : cx x = cx x' := by
    funext i
    have := congrFun he (Fin.natAdd 1 i)
    simpa [boolAppCode, Fin.append_right] using this
  rw [hb, h hx]

end Math

end BRR

namespace BRR

open GL2QFT GL2QFT.Circuits GL2QFT.Supplement GL2QFT.Supplement.TotalA
  GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity

section Glue
open QAlgorithms.LocalHamiltonian OAI.MetricKMedian.Binary
open Automatic
open BTC

/-! ### Re-indexing and restriction of identity implementations -/

lemma one_contr {X : Type} [Fintype X] [DecidableEq X] (ψ : EuclideanSpace ℂ X) :
    ‖WithLp.toLp 2 ((1 : Matrix X X ℂ).mulVec (WithLp.ofLp ψ))‖ ≤ ‖ψ‖ := by
  rw [Matrix.one_mulVec, WithLp.toLp_ofLp]

lemma embedVec_permMat {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] {n : ℕ}
    (c : Y → Qubits n) (f : X → Y) (ψ : EuclideanSpace ℂ X) :
    embedVec c (WithLp.toLp 2 ((permMat f).mulVec (WithLp.ofLp ψ))) =
      embedVec (fun x => c (f x)) ψ := by
  rw [embedVec_eq_sum (fun x => c (f x)) ψ]
  apply WithLp.ofLp_injective; funext q; rw [ofLp_sum, Finset.sum_apply]
  simp only [embedVec, WithLp.ofLp_toLp, PiLp.smul_apply, smul_eq_mul, ket_apply,
    Matrix.mulVec, dotProduct, permMat, Matrix.of_apply]
  calc (∑ y : Y, if c y = q then ∑ x : X, (if y = f x then (1 : ℂ) else 0) * ψ x else 0)
      = ∑ y : Y, ∑ x : X, (if c y = q then if y = f x then ψ x else 0 else 0) := by
          refine Finset.sum_congr rfl fun y _ => ?_; split_ifs
          · refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> simp
          · simp
    _ = ∑ x : X, ∑ y : Y, (if y = f x then if c y = q then ψ x else 0 else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          by_cases h1 : c y = q <;> by_cases h2 : y = f x <;> simp [h1, h2]
    _ = ∑ x : X, if c (f x) = q then ψ x else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.sum_eq_single (f x)]
          · simp
          · intro y _ hy; simp [hy]
          · intro hm; exact absurd (Finset.mem_univ _) hm
    _ = ∑ x : X, ψ x * (if c (f x) = q then 1 else 0) := by
          refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp

/-- An implementation of the identity whose output code is `cout ∘ f` implements the
permutation matrix of `f` with output code `cout`. -/
theorem ui_perm_of_code {P : FieldData → Prop} {X Y : FieldData → Type} [∀ D, Fintype (X D)]
    [∀ D, Fintype (Y D)] [∀ D, DecidableEq (X D)] [∀ D, DecidableEq (Y D)]
    {inW outW : FieldData → ℕ} {cin : ∀ D, X D → Qubits (inW D)}
    (cout : ∀ D, Y D → Qubits (outW D)) (f : ∀ D, X D → Y D)
    (h : UniformlyImplementsOn P cin (fun D x => cout D (f D x))
      (fun D => (1 : Matrix (X D) (X D) ℂ))) :
    UniformlyImplementsOn P cin cout (fun D => permMat (f D)) := by
  obtain ⟨wires, circ, pf, c, hpf, hprint, hlen, himp⟩ := h
  refine ⟨wires, circ, pf, c, hpf, hprint, hlen, fun D hD k => ?_⟩
  obtain ⟨h1, h2, h3⟩ := himp D hD k
  refine ⟨h1, h2, ?_⟩
  intro ψ
  have h4 := h3 ψ
  rw [Matrix.one_mulVec, WithLp.toLp_ofLp] at h4
  rw [embedVec_permMat]
  exact h4

/-- Restriction of an implementation of the identity along an injection of index types. -/
theorem ui_restrict_one {P : FieldData → Prop} {X X' : FieldData → Type} [∀ D, Fintype (X D)]
    [∀ D, Fintype (X' D)] [∀ D, DecidableEq (X' D)] {inW outW : FieldData → ℕ}
    {cin : ∀ D, X D → Qubits (inW D)} {cout : ∀ D, X D → Qubits (outW D)}
    {Φ : ∀ D, Matrix (X D) (X D) ℂ} (ι : ∀ D, X' D → X D)
    (h : UniformlyImplementsOn P cin cout Φ)
    (hι : ∀ D, P D → Function.Injective (ι D))
    (hΦ : ∀ D, P D → ∀ a b, Φ D a b = if a = b then 1 else 0) :
    UniformlyImplementsOn P (fun D x' => cin D (ι D x')) (fun D x' => cout D (ι D x'))
      (fun D => (1 : Matrix (X' D) (X' D) ℂ)) := by
  refine uniformlyImplementsOn_eq
    (uniformlyImplementsOn_restrict ι ι h hι hι (fun D hD x' y hy => ?_)) (fun D hD => ?_)
  · rw [hΦ D hD]
    exact if_neg (fun he => hy x' he.symm)
  · ext a b
    rw [Matrix.submatrix_apply, hΦ D hD, Matrix.one_apply]
    by_cases hab : a = b
    · rw [if_pos hab, if_pos (congrArg (ι D) hab)]
    · rw [if_neg hab, if_neg (fun he => hab (hι D hD he))]

/-! ### Framed permutation matrices -/

lemma frame_perm_zero {A X Z : Type} [DecidableEq A] [DecidableEq Z] (f : X → Z) (a : A) (x : X)
    (y : A × Z) (hy : y ≠ (a, f x)) :
    (frameMat (permMat f) : Matrix (A × Z) (A × X) ℂ) y (a, x) = 0 := by
  simp only [frameMat, Matrix.of_apply, permMat]
  by_cases h1 : y.1 = a
  · rw [if_pos h1]
    exact if_neg (fun h2 => hy (Prod.ext h1 h2))
  · exact if_neg h1

lemma frame_perm_submatrix {A X Z M : Type} [DecidableEq A] [DecidableEq Z] [DecidableEq M]
    (f : X → Z) (hf : Function.Injective f) (a : M → A) (u : M → X)
    (hinj : Function.Injective (fun m => (a m, u m))) :
    (frameMat (permMat f) : Matrix (A × Z) (A × X) ℂ).submatrix
      (fun m => (a m, f (u m))) (fun m => (a m, u m)) = 1 := by
  ext m m'
  rw [Matrix.submatrix_apply, Matrix.one_apply]
  by_cases hmm : m = m'
  · subst hmm
    rw [if_pos rfl]
    simp [frameMat, permMat]
  · rw [if_neg hmm]
    refine frame_perm_zero f _ _ _ (fun h => hmm (hinj ?_))
    have h1 : a m = a m' := congrArg Prod.fst h
    have h2 : u m = u m' := hf (congrArg Prod.snd h)
    change (a m, u m) = (a m', u m')
    rw [h1, h2]

/-! ### Register widths -/

lemma polyTime_width1 : ∃ fw : Str → Str, PolyTimeComputable fw ∧
    ∀ D : FieldData, 2 < D.q → fw D.encData = encNat 1 :=
  ⟨fun _ => encNat 1, polyTime_of_automatic_str (Automatic.Poly.const (encNat 1)),
    fun _ _ => rfl⟩

lemma polyTime_widthG : ∃ fw : Str → Str, PolyTimeComputable fw ∧
    ∀ D : FieldData, 2 < D.q → fw D.encData = encNat (1 + 2 * D.r * D.labW) := by
  have happ : Automatic.Poly (fun xs : List Bool => xs ++ encNat 0) :=
    poly_append_comp Automatic.Poly.identity (Automatic.Poly.const (encNat 0))
  refine ⟨fun xs => encNatFuel (fuelI (xs ++ encNat 0))
      (1 + 2 * rRaw (xs ++ encNat 0) * labWRaw (xs ++ encNat 0)),
    polyTime_of_automatic_str (poly_encNatFuel_comp (Automatic.Poly.comp poly_fuelI happ)
      (poly_natAdd_comp (Automatic.Poly.const 1)
        (poly_natMul_comp (poly_natMul_comp (Automatic.Poly.const 2)
          (Automatic.Poly.comp poly_rRaw happ)) (Automatic.Poly.comp poly_labWRaw happ)))),
    fun D _ => ?_⟩
  dsimp only [fuelI]
  rw [rRaw_encData, labWRaw_encData, encNatFuel_eq (width_fuel D 0).2]

lemma bcode_injective : Function.Injective (fun (c : Bool) (_ : Fin 1) => c) :=
  fun _ _ h => congrFun h 0

/-! ### The row map of a root function -/

/-- A selector together with a parameter other than `1/4`. -/
abbrev Mid (D : FieldData) : Type :=
  {p : Bool × D.Fq // ¬ (ringChar D.Fq ≠ 2 ∧ p.2 = (4 : D.Fq)⁻¹)}

/-- The row obtained from the root chosen by `root`. -/
abbrev graw (root : ∀ D : FieldData, D.Fq → D.Fq2) (D : FieldData) (m : Mid D) : Bool × D.Fq2 :=
  branchRatioOf D (m.val.1, (m.val.2, root D m.val.2))

lemma graw_pair_inj (root : ∀ D : FieldData, D.Fq → D.Fq2)
    (hroot : ∀ (D : FieldData) (t : D.Fq),
      root D t ^ 2 - root D t + algebraMap D.Fq D.Fq2 t = 0) (D : FieldData) :
    Function.Injective (fun m : Mid D => (graw root D m, m.val.2)) := by
  rintro ⟨⟨c, t⟩, hm⟩ ⟨⟨c', t'⟩, hm'⟩ h
  have ht : t = t' := congrArg Prod.snd h
  subst ht
  have hg : branchRatioOf D (c, (t, root D t)) = branchRatioOf D (c', (t, root D t)) :=
    congrArg Prod.fst h
  have hne := bro_sel_ne D hm (hroot D t)
  cases c <;> cases c'
  · rfl
  · exact absurd hg hne
  · exact absurd hg.symm hne
  · rfl

lemma mid_pair_inj (D : FieldData) :
    Function.Injective (fun m : Mid D => (m.val.1, m.val.2)) :=
  fun _ _ h => Subtype.ext h

/-- The rows as elements of the branch register. -/
def gsrc (root : ∀ D : FieldData, D.Fq → D.Fq2)
    (hroot : ∀ (D : FieldData) (t : D.Fq),
      root D t ^ 2 - root D t + algebraMap D.Fq D.Fq2 t = 0) (D : FieldData) (m : Mid D) :
    BranchSrc D :=
  ⟨graw root D m, bro_mem D m.val.1 m.val.2 (hroot D m.val.2)⟩

/-! ### Assembly -/

theorem branchRootRatio_reduction :
    ∃ g : ∀ D : FieldData,
        {p : Bool × D.Fq // ¬ (ringChar D.Fq ≠ 2 ∧ p.2 = (4 : D.Fq)⁻¹)} → BranchSrc D,
      (∀ D : FieldData, 2 < D.q → ∀ m, m.val.2 = 0 → (g D m).val = (m.val.1, 1)) ∧
      (∀ D : FieldData, 2 < D.q → ∀ m, m.val.2 ≠ 0 →
        ((g D m).val.1 = false ∧ ∃ x : D.Fq, x ^ 2 - x + m.val.2 = 0 ∧
            (g D m).val.2 = algebraMap D.Fq D.Fq2 (x / (1 - x))) ∨
        ((g D m).val.1 = true ∧ (¬ ∃ x : D.Fq, x ^ 2 - x + m.val.2 = 0) ∧
            ∃ z : D.Fq2, z ^ 2 - z + algebraMap D.Fq D.Fq2 m.val.2 = 0 ∧
              (g D m).val.2 = z / z ^ D.q)) ∧
      (∀ D : FieldData, 2 < D.q → ∀ m m', m.val.2 = m'.val.2 → m.val.1 ≠ m'.val.1 →
        g D m ≠ g D m') ∧
      UniformlyImplementsOn (fun D => 2 < D.q)
        (fun D (m : {p : Bool × D.Fq // ¬ (ringChar D.Fq ≠ 2 ∧ p.2 = (4 : D.Fq)⁻¹)}) =>
          boolAppCode (fun t : D.Fq => D.tagCode (.inl t)) m.val)
        (fun D (b : BranchSrc D) => boolAppCode (fq2Code D) b.val)
        (fun D => permMat (g D)) := by
  obtain ⟨root, hroot, hR⟩ := quadraticRoot_uniform
  refine ⟨fun D m => gsrc root hroot D m, ?_, ?_, ?_, ?_⟩
  · -- the zero parameter
    rintro D _ ⟨⟨c, t⟩, hm⟩ ht
    change t = 0 at ht
    subst ht
    exact bro_zero D c _
  · -- ordinary parameters
    rintro D _ ⟨⟨c, t⟩, hm⟩ ht
    change t ≠ 0 at ht
    by_cases hout : ∀ a : D.Fq, algebraMap D.Fq D.Fq2 a ≠ root D t
    · exact Or.inr ⟨(bro_fst D c _ ht).mpr hout, bro_nonsplit D c (hroot D t) hout ht⟩
    · refine Or.inl ⟨?_, bro_split D c ht (hroot D t) hout⟩
      cases h : (branchRatioOf D (c, (t, root D t))).1
      · exact h
      · exact absurd ((bro_fst D c _ ht).mp h) hout
  · -- the two selector values
    intro D _ m m' ht hc he
    have hpair : (graw root D m, m.val.2) = (graw root D m', m'.val.2) :=
      Prod.ext (congrArg Subtype.val he) ht
    exact hc (congrArg (fun x : Mid D => x.val.1) (graw_pair_inj root hroot D hpair))
  · -- the circuit
    have hfinj : ∀ D : FieldData, Function.Injective (fun t : D.Fq => (t, root D t)) :=
      fun D _ _ h => congrArg Prod.fst h
    -- selector | t  ↦  selector | t | root
    have f1 := uniformlyImplementsOn_frame (fun (_ : FieldData) (c : Bool) (_ : Fin 1) => c) hR
      (fun _ _ => bcode_injective) polyTime_width1
    have s01 := uniformlyImplementsOn_eq
      (uniformlyImplementsOn_restrict (fun D (m : Mid D) => (m.val.1, m.val.2))
        (fun D (m : Mid D) => (m.val.1, (m.val.2, root D m.val.2))) f1
        (fun D _ => mid_pair_inj D)
        (fun D _ a b h => mid_pair_inj D (by
          have h1 : a.val.1 = b.val.1 :=
            congrArg (fun x : Bool × (D.Fq × D.Fq2) => x.1) h
          have h2 : a.val.2 = b.val.2 :=
            congrArg (fun x : Bool × (D.Fq × D.Fq2) => x.2.1) h
          change (a.val.1, a.val.2) = (b.val.1, b.val.2)
          rw [h1, h2]))
        (fun D _ m y hy => frame_perm_zero _ _ _ y (fun h => hy m h.symm)))
      (fun D _ => frame_perm_submatrix (fun t : D.Fq => (t, root D t)) (hfinj D)
        (fun m : Mid D => m.val.1) (fun m : Mid D => m.val.2) (mid_pair_inj D))
    -- selector | t | root  ↦  row | t | root
    have s12 := ui_restrict_one
      (fun D (m : Mid D) =>
        (⟨(m.val.1, (m.val.2, root D m.val.2)), ⟨hroot D m.val.2, m.property⟩⟩ : RootTriple D))
      branchRatioSelect_uniform
      (fun D _ a b h => mid_pair_inj D (Prod.ext (congrArg (fun x : RootTriple D => x.val.1) h)
        (congrArg (fun x : RootTriple D => x.val.2.1) h)))
      (fun D _ a b => by rw [Matrix.one_apply]; split_ifs <;> rfl)
    -- row | t  ↦  row | t | root, and its inverse
    have f2 := uniformlyImplementsOn_frame (fun D : FieldData => boolAppCode (fq2Code D)) hR
      (fun D _ => boolApp_injective _ (fq2Code_injective D)) polyTime_widthG
    have r2 := uniformlyImplementsOn_eq
      (uniformlyImplementsOn_restrict (fun D (m : Mid D) => (graw root D m, m.val.2))
        (fun D (m : Mid D) => (graw root D m, (m.val.2, root D m.val.2))) f2
        (fun D _ => graw_pair_inj root hroot D)
        (fun D _ a b h => graw_pair_inj root hroot D (by
          have h1 : graw root D a = graw root D b :=
            congrArg (fun x : (Bool × D.Fq2) × (D.Fq × D.Fq2) => x.1) h
          have h2 : a.val.2 = b.val.2 :=
            congrArg (fun x : (Bool × D.Fq2) × (D.Fq × D.Fq2) => x.2.1) h
          change (graw root D a, a.val.2) = (graw root D b, b.val.2)
          rw [h1, h2]))
        (fun D _ m y hy => frame_perm_zero _ _ _ y (fun h => hy m h.symm)))
      (fun D _ => frame_perm_submatrix (fun t : D.Fq => (t, root D t)) (hfinj D)
        (fun m : Mid D => graw root D m) (fun m : Mid D => m.val.2) (graw_pair_inj root hroot D))
    have s34 := uniformlyImplementsOn_eq
      (uniformlyImplementsOn_adjoint r2 (fun D _ => by
        constructor <;>
        · ext a b
          simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.one_apply]
          split_ifs <;> rfl))
      (fun D _ => Matrix.conjTranspose_one)
    -- row | t  ↦  row
    have s45 := ui_restrict_one
      (fun D (m : Mid D) =>
        (⟨(graw root D m, m.val.2), bro_param D m.val.1 m.property (hroot D m.val.2)⟩ :
          RatioParam D))
      branchRatioErase_uniform
      (fun D _ a b h => graw_pair_inj root hroot D (congrArg Subtype.val h))
      (fun D _ a b => by rw [Matrix.one_apply]; split_ifs <;> rfl)
    have c35 := uniformlyImplementsOn_seq s34 s45 (fun D _ ψ => one_contr ψ)
    have c15 := uniformlyImplementsOn_seq s12 c35 (fun D _ ψ => one_contr ψ)
    have c05 := uniformlyImplementsOn_seq s01 c15 (fun D _ ψ => one_contr ψ)
    have c05' := uniformlyImplementsOn_eq c05
      (Φ' := fun D => (1 : Matrix (Mid D) (Mid D) ℂ)) (fun D _ => by simp)
    exact ui_perm_of_code (fun D (b : BranchSrc D) => boolAppCode (fq2Code D) b.val)
      (fun D m => gsrc root hroot D m) c05'

end Glue

end BRR

open GL2QFT GL2QFT.Circuits

theorem solution :
  ∃ g : ∀ D : FieldData,
      {p : Bool × D.Fq // ¬ (ringChar D.Fq ≠ 2 ∧ p.2 = (4 : D.Fq)⁻¹)} → BranchSrc D,
    (∀ D : FieldData, 2 < D.q → ∀ m, m.val.2 = 0 → (g D m).val = (m.val.1, 1)) ∧
    (∀ D : FieldData, 2 < D.q → ∀ m, m.val.2 ≠ 0 →
      ((g D m).val.1 = false ∧ ∃ x : D.Fq, x ^ 2 - x + m.val.2 = 0 ∧
          (g D m).val.2 = algebraMap D.Fq D.Fq2 (x / (1 - x))) ∨
      ((g D m).val.1 = true ∧ (¬ ∃ x : D.Fq, x ^ 2 - x + m.val.2 = 0) ∧
          ∃ z : D.Fq2, z ^ 2 - z + algebraMap D.Fq D.Fq2 m.val.2 = 0 ∧
            (g D m).val.2 = z / z ^ D.q)) ∧
    (∀ D : FieldData, 2 < D.q → ∀ m m', m.val.2 = m'.val.2 → m.val.1 ≠ m'.val.1 →
      g D m ≠ g D m') ∧
    UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D (m : {p : Bool × D.Fq // ¬ (ringChar D.Fq ≠ 2 ∧ p.2 = (4 : D.Fq)⁻¹)}) =>
        boolAppCode (fun t : D.Fq => D.tagCode (.inl t)) m.val)
      (fun D (b : BranchSrc D) => boolAppCode (fq2Code D) b.val)
      (fun D => permMat (g D)) :=
  BRR.branchRootRatio_reduction
