-- Prove2me | solution 1 for ShendeQSD.Synthesis.cnot_count_qsd
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-17T18:25:39.508332+00:00
-- url     : https://prove2.me/submissions/1d2e2dee-1f3c-4a31-b73f-3aec362b5157

import Definitions.hex_09.hex_6c.Def_ShendeQSD_Synthesis_cnotCount
import Definitions.hex_b2.hex_da.Def_ShendeQSD_Synthesis_czLib
import Definitions.hex_50.hex_86.Def_ShendeQSD_Synthesis_mux2
import Definitions.hex_ea.hex_39.Def_ShendeQSD_Synthesis_csMat
import Definitions.hex_a0.hex_3a.Def_ShendeQSD_Synthesis_muxRot
import Definitions.hex_d5.hex_1b.Def_ShendeQSD_Synthesis_rz
import Definitions.hex_cc.hex_c4.Def_ShendeQSD_Synthesis_ry
import Theorems.hex_c1.hex_8d.Thm_ShendeQSD_Synthesis_csd
import Theorems.hex_22.hex_fa.Thm_ShendeQSD_Synthesis_demultiplex
import Theorems.hex_4c.hex_06.Thm_ShendeQSD_Synthesis_muxRot_cnot_count
import Theorems.hex_66.hex_8b.Thm_ShendeQSD_Synthesis_muxRy_cz_count
import Theorems.hex_43.hex_e1.Thm_ShendeQSD_Synthesis_two_qubit_diag_two_cnot
import Theorems.hex_c4.hex_95.Thm_ShendeQSD_Synthesis_two_qubit_three_cnot

open scoped Matrix Kronecker
open QAlgorithms ShendeQSD.Synthesis

namespace SolCnotCountQSD

private lemma circuit_unitary_append {S : Set Gate} {n : ℕ} (c₁ c₂ : Circuit S n) :
    (c₁ ++ c₂).unitary = c₂.unitary * c₁.unitary := by
  simp [Circuit.unitary, List.map_append, List.reverse_append, List.prod_append]

private lemma cnotCount_append {n : ℕ} (c₁ c₂ : Circuit gateLib n) :
    cnotCount (c₁ ++ c₂) = cnotCount c₁ + cnotCount c₂ := by
  simp [cnotCount, List.countP_append]

private noncomputable def patchBits {k n : ℕ} (w : Fin k ↪ Fin n) (y : Qubits n) (u : Qubits k) :
    Qubits n :=
  fun a => if h : a ∈ Set.range w then u (Classical.choose h) else y a

private lemma patchBits_comp {k n : ℕ} (w : Fin k ↪ Fin n) (y : Qubits n) (u : Qubits k) :
    patchBits w y u ∘ w = u := by
  funext b
  simp only [Function.comp_apply, patchBits]
  have hb : w b ∈ Set.range w := ⟨b, rfl⟩
  rw [dif_pos hb]
  congr 1
  exact w.injective (Classical.choose_spec hb)

private lemma patchBits_off {k n : ℕ} (w : Fin k ↪ Fin n) (y : Qubits n) (u : Qubits k)
    {a : Fin n} (ha : a ∉ Set.range w) :
    patchBits w y u a = y a := by
  simp [patchBits, ha]

private lemma patchBits_eq_self {k n : ℕ} (w : Fin k ↪ Fin n) {y x : Qubits n}
    (h : ∀ a : Fin n, a ∉ Set.range w → y a = x a) :
    patchBits w y (x ∘ w) = x := by
  funext a
  by_cases ha : a ∈ Set.range w
  · simp only [patchBits, dif_pos ha, Function.comp_apply]
    rw [Classical.choose_spec ha]
  · simp only [patchBits, dif_neg ha]
    exact h a ha

private lemma embedOp_mul {k n : ℕ} (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  ext y z
  rw [Matrix.mul_apply]
  by_cases hyz : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · simp only [embedOp, Matrix.of_apply, if_pos hyz, Matrix.mul_apply]
    have hfilter :
        ∑ x : Qubits n,
          (if ∀ a, a ∉ Set.range w → y a = x a then A (y ∘ w) (x ∘ w) else 0) *
          (if ∀ a, a ∉ Set.range w → x a = z a then B (x ∘ w) (z ∘ w) else 0) =
        ∑ x ∈ Finset.univ.filter (fun x : Qubits n => ∀ a, a ∉ Set.range w → y a = x a),
          A (y ∘ w) (x ∘ w) * B (x ∘ w) (z ∘ w) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxy : ∀ a, a ∉ Set.range w → y a = x a
      · have hxz : ∀ a, a ∉ Set.range w → x a = z a := fun a ha => (hxy a ha).symm.trans (hyz a ha)
        rw [if_pos hxy, if_pos hxz, if_pos hxy]
      · rw [if_neg hxy, zero_mul, if_neg hxy]
    rw [hfilter]
    symm
    refine Finset.sum_nbij' (fun x => x ∘ w) (fun u => patchBits w y u) ?_ ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro u _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro a ha; exact (patchBits_off w y u ha).symm
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact patchBits_eq_self w hx
    · intro u _; exact patchBits_comp w y u
    · intro x _; rfl
  · simp only [embedOp, Matrix.of_apply, if_neg hyz]
    symm
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases h1 : ∀ a, a ∉ Set.range w → y a = x a
    · have h2 : ¬ (∀ a, a ∉ Set.range w → x a = z a) :=
        fun h => hyz (fun a ha => (h1 a ha).trans (h a ha))
      rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

private lemma embedOp_embedOp {m k n : ℕ} (M : Matrix (Qubits m) (Qubits m) ℂ)
    (w : Fin m ↪ Fin k) (e : Fin k ↪ Fin n) :
    embedOp (embedOp M w) e = embedOp M (w.trans e) := by
  ext y z
  simp only [embedOp, Matrix.of_apply]
  have hiff :
      (∀ a : Fin n, a ∉ Set.range (w.trans e) → y a = z a) ↔
      (∀ a : Fin n, a ∉ Set.range e → y a = z a) ∧
      (∀ b : Fin k, b ∉ Set.range w → (y ∘ e) b = (z ∘ e) b) := by
    constructor
    · intro h
      refine ⟨fun a ha => h a ?_, fun b hb => h (e b) ?_⟩
      · rintro ⟨c, rfl⟩; exact ha ⟨w c, rfl⟩
      · rintro ⟨c, hc⟩; exact hb ⟨c, e.injective hc⟩
    · rintro ⟨h1, h2⟩ a ha
      by_cases hae : a ∈ Set.range e
      · obtain ⟨b, rfl⟩ := hae
        have hb : b ∉ Set.range w := fun ⟨c, hc⟩ => ha ⟨c, by simp [hc]⟩
        exact h2 b hb
      · exact h1 a hae
  by_cases h : ∀ a : Fin n, a ∉ Set.range (w.trans e) → y a = z a
  · rcases hiff.mp h with ⟨h1, h2⟩
    rw [if_pos h1, if_pos h2, if_pos h]
    rfl
  · rw [if_neg h]
    by_cases h1 : ∀ a : Fin n, a ∉ Set.range e → y a = z a
    · have h2 : ¬ (∀ b : Fin k, b ∉ Set.range w → (y ∘ e) b = (z ∘ e) b) :=
        fun h2 => h (hiff.mpr ⟨h1, h2⟩)
      rw [if_pos h1, if_neg h2]
    · rw [if_neg h1]

private def mapCircuit {m n : ℕ} (e : Fin m ↪ Fin n) (c : Circuit gateLib m) :
    Circuit gateLib n :=
  c.map fun g => ⟨g.gate, g.mem, g.wires.trans e⟩

private lemma cnotCount_mapCircuit {m n : ℕ} (e : Fin m ↪ Fin n) (c : Circuit gateLib m) :
    cnotCount (mapCircuit e c) = cnotCount c := by
  simp [cnotCount, mapCircuit, List.countP_map, Function.comp_def]

private lemma mapCircuit_unitary {m n : ℕ} (e : Fin m ↪ Fin n) (c : Circuit gateLib m) :
    (mapCircuit e c).unitary = embedOp c.unitary e := by
  induction c with
  | nil => simp [mapCircuit, Circuit.unitary, embedOp_one]
  | cons g gs ih =>
      have h1 : mapCircuit e (g :: gs) =
          [⟨g.gate, g.mem, g.wires.trans e⟩] ++ mapCircuit e gs := rfl
      have h2 : g :: gs = [g] ++ gs := rfl
      rw [h1, circuit_unitary_append, ih]
      conv_rhs => rw [h2, circuit_unitary_append, embedOp_mul]
      simp [Circuit.unitary, embedOp_embedOp]

private def singleWire {n : ℕ} (w : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => w, fun i j _ => Subsingleton.elim i j⟩

private lemma ofMatrix1_mem_gateLib {M : Matrix Bool Bool ℂ}
    (hM : M ∈ Matrix.unitaryGroup Bool ℂ) :
    Gate.ofMatrix1 M ∈ gateLib := by
  left
  refine ⟨rfl, ?_⟩
  unfold Gate.IsUnitary Gate.ofMatrix1
  dsimp only
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hM' : Mᴴ * M = 1 := Matrix.mem_unitaryGroup_iff'.mp hM
  ext y z
  have h0 := congrFun (congrFun hM' (y 0)) (z 0)
  have heq : (y = z) ↔ (y 0 = z 0) := by
    constructor
    · intro h; rw [h]
    · intro h; funext i; rw [Fin.eq_zero i]; exact h
  rw [Matrix.mul_apply] at h0 ⊢
  have hsum :
      ∑ x : Qubits 1,
        (M.submatrix (fun b : Qubits 1 => b 0) (fun b => b 0))ᴴ y x *
        (M.submatrix (fun b : Qubits 1 => b 0) (fun b => b 0)) x z =
      ∑ b : Bool, Mᴴ (y 0) b * M b (z 0) := by
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ _ fun x => ?_
    simp [Matrix.conjTranspose_apply]
  rw [hsum, h0]
  simp [Matrix.one_apply, heq]

private lemma hadamard_mem_unitaryGroup : hadamard ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hsym : hadamardᴴ = hadamard := by
    ext a b; cases a <;> cases b <;> simp [hadamard, Matrix.conjTranspose_apply]
  rw [hsym, hadamard_mul_self]

private lemma ry_mem_unitaryGroup (α : ℝ) : ry α ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  have hcs : ((Real.cos (α / 2) : ℝ) : ℂ) * ((Real.cos (α / 2) : ℝ) : ℂ) +
      ((Real.sin (α / 2) : ℝ) : ℂ) * ((Real.sin (α / 2) : ℝ) : ℂ) = 1 := by
    exact_mod_cast (by linarith [Real.cos_sq_add_sin_sq (α / 2)] :
      Real.cos (α / 2) * Real.cos (α / 2) + Real.sin (α / 2) * Real.sin (α / 2) = 1)
  ext a b
  cases a <;> cases b <;>
    simp only [ry, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Fintype.sum_bool,
      Matrix.one_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, Complex.star_def,
      Complex.ofReal_neg, map_neg, Complex.conj_ofReal, neg_mul, mul_neg, neg_neg]
  · rw [add_comm]; exact hcs
  · ring
  · ring
  · exact hcs

private noncomputable def oneQApp {n : ℕ} (M : Matrix Bool Bool ℂ)
    (hM : M ∈ Matrix.unitaryGroup Bool ℂ) (w : Fin n) : GateApp gateLib n :=
  ⟨Gate.ofMatrix1 M, ofMatrix1_mem_gateLib hM, singleWire w⟩

private def splitTopEquiv (m : ℕ) : Qubits (m + 1) ≃ Bool × Qubits m where
  toFun := splitTop
  invFun p := Fin.cons p.1 p.2
  left_inv y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv p := by
    rcases p with ⟨b, r⟩
    ext <;> rfl

private def qubits2Equiv : Qubits 2 ≃ Bool × Bool where
  toFun y := (y 0, y 1)
  invFun p := ![p.1, p.2]
  left_inv y := by funext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; rfl

private lemma submatrix_mul_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix β β ℂ) :
    (A * B).submatrix e e = A.submatrix e e * B.submatrix e e := by
  ext y z
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

private lemma submatrix_mem_unitaryGroup {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : β ≃ α)
    {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) :
    U.submatrix e e ∈ Matrix.unitaryGroup β ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hconj : (U.submatrix e e)ᴴ = Uᴴ.submatrix e e := by
    ext i j; simp [Matrix.conjTranspose_apply]
  rw [Matrix.star_eq_conjTranspose, hconj, ← submatrix_mul_equiv, hU']
  ext i j
  simp [Matrix.one_apply, e.injective.eq_iff]

private lemma splitTop_one_kronecker (m : ℕ) (V : Matrix (Qubits m) (Qubits m) ℂ) :
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ V).submatrix (splitTopEquiv m) (splitTopEquiv m) =
      embedOp V (Fin.succEmb m) := by
  ext y z
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap, embedOp, Matrix.of_apply,
    splitTopEquiv, Equiv.coe_fn_mk, splitTop, Matrix.one_apply]
  have hrange : ∀ a : Fin (m + 1), a ∉ Set.range (Fin.succEmb m) ↔ a = 0 := by
    intro a
    refine Fin.cases ?_ (fun j => ?_) a
    · simp [Fin.succEmb]
    · simp only [Fin.succEmb, Fin.succ_ne_zero, iff_false, not_not]
      exact ⟨j, rfl⟩
  have htail : ∀ w : Qubits (m + 1), w ∘ (Fin.succEmb m) = Fin.tail w := fun _ => rfl
  simp only [hrange, forall_eq, htail]
  by_cases h0 : y 0 = z 0 <;> simp [h0]

/-! ### Converting `Circuit czLib n` to `Circuit gateLib n` with `cnotCount = czCount` -/

private lemma czMat_eq_hadamard_cnot :
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ hadamard) * cnot * ((1 : Matrix Bool Bool ℂ) ⊗ₖ hadamard) =
      czMat := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h2i : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, h2]; norm_num
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [hadamard, cnot, czMat, Matrix.mul_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.of_apply, Matrix.diagonal_apply, Fintype.sum_prod_type,
      Fintype.sum_bool, Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, Bool.xor_false,
      Bool.xor_true, Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true,
      and_self, and_false, false_and, true_and, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] <;>
    ring_nf <;> simp only [h2i] <;> ring

private lemma embed_oneQ_2_0 (M : Matrix Bool Bool ℂ) :
    embedOp (Gate.ofMatrix1 M).mat (singleWire (0 : Fin 2)) =
      (M ⊗ₖ (1 : Matrix Bool Bool ℂ)).submatrix qubits2Equiv qubits2Equiv := by
  ext y z
  dsimp only [Gate.ofMatrix1, qubits2Equiv]
  simp only [embedOp, Matrix.submatrix_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Function.comp_apply, Equiv.coe_fn_mk]
  have hrange : ∀ a : Fin 2, a ∉ Set.range (singleWire (0 : Fin 2)) ↔ a = 1 := by
    intro a; fin_cases a
    · simp only [Set.mem_range, singleWire, Function.Embedding.coeFn_mk]
      exact ⟨fun h => absurd ⟨0, rfl⟩ h, fun h => by cases h⟩
    · simp only [Set.mem_range, not_exists, singleWire, Function.Embedding.coeFn_mk]
      exact ⟨fun _ => rfl, fun _ _ h => by cases h⟩
  have hsw : singleWire (0 : Fin 2) 0 = 0 := rfl
  simp only [hrange, forall_eq, hsw]
  by_cases h1 : y 1 = z 1 <;> simp [h1]

private lemma embed_oneQ_2_1 (M : Matrix Bool Bool ℂ) :
    embedOp (Gate.ofMatrix1 M).mat (singleWire (1 : Fin 2)) =
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ M).submatrix qubits2Equiv qubits2Equiv := by
  ext y z
  dsimp only [Gate.ofMatrix1, qubits2Equiv]
  simp only [embedOp, Matrix.submatrix_apply, Matrix.of_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Function.comp_apply, Equiv.coe_fn_mk]
  have hrange : ∀ a : Fin 2, a ∉ Set.range (singleWire (1 : Fin 2)) ↔ a = 0 := by
    intro a; fin_cases a
    · simp only [Set.mem_range, not_exists, singleWire, Function.Embedding.coeFn_mk]
      exact ⟨fun _ => rfl, fun _ _ h => by cases h⟩
    · simp only [Set.mem_range, singleWire, Function.Embedding.coeFn_mk]
      exact ⟨fun h => absurd ⟨0, rfl⟩ h, fun h => by cases h⟩
  have hsw : singleWire (1 : Fin 2) 0 = 1 := rfl
  simp only [hrange, forall_eq, hsw]
  by_cases h0 : y 0 = z 0 <;> simp [h0]

private noncomputable def czGateAsCnot : Circuit gateLib 2 :=
  [oneQApp hadamard hadamard_mem_unitaryGroup 1,
   ⟨cnotGate, Or.inr rfl, Function.Embedding.refl (Fin 2)⟩,
   oneQApp hadamard hadamard_mem_unitaryGroup 1]

private lemma embedOp_refl {n : ℕ} (M : Matrix (Qubits n) (Qubits n) ℂ) :
    embedOp M (Function.Embedding.refl (Fin n)) = M := by
  ext y z
  simp only [embedOp, Matrix.of_apply]
  rw [if_pos (fun a ha => absurd ⟨a, rfl⟩ ha)]
  rfl

private lemma czGateAsCnot_unitary : czGateAsCnot.unitary = czGate.mat := by
  have hcnot : embedOp cnotGate.mat (Function.Embedding.refl (Fin 2)) =
      cnot.submatrix qubits2Equiv qubits2Equiv :=
    embedOp_refl (cnot.submatrix qubits2Equiv qubits2Equiv)
  have hcz : czGate.mat = czMat.submatrix qubits2Equiv qubits2Equiv := by
    ext y z; rfl
  simp only [czGateAsCnot, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.prod_cons, List.prod_nil, mul_one,
    oneQApp]
  rw [embed_oneQ_2_1, hcnot, hcz, ← submatrix_mul_equiv, ← submatrix_mul_equiv,
    ← Matrix.mul_assoc, czMat_eq_hadamard_cnot]

private lemma czGateAsCnot_cnotCount : cnotCount czGateAsCnot = 1 := by
  simp [czGateAsCnot, cnotCount, oneQApp, Gate.ofMatrix1, cnotGate, Gate.ofMatrix2]

private noncomputable def czAppToCnot {n : ℕ} (g : GateApp czLib n) : Circuit gateLib n :=
  if h : g.gate.arity = 1 then
    have hmem : g.gate ∈ oneQubitGates := by
      rcases g.mem with h1 | h2
      · exact h1
      · exfalso; rw [h2] at h; exact absurd h (by decide)
    [⟨g.gate, Or.inl hmem, g.wires⟩]
  else
    have hcz : g.gate = czGate := by
      rcases g.mem with h1 | h2
      · exact absurd h1.1 h
      · exact h2
    have har : g.gate.arity = 2 := by rw [hcz]; rfl
    mapCircuit (har ▸ g.wires) czGateAsCnot

private lemma czAppToCnot_unitary {n : ℕ} (g : GateApp czLib n) :
    (czAppToCnot g).unitary = embedOp g.gate.mat g.wires := by
  unfold czAppToCnot
  split_ifs with h
  · simp [Circuit.unitary]
  · have hcz : g.gate = czGate := by
      rcases g.mem with h1 | h2
      · exact absurd h1.1 h
      · exact h2
    rw [mapCircuit_unitary, czGateAsCnot_unitary]
    rcases g with ⟨gate, mem, wires⟩
    dsimp only at hcz ⊢
    subst hcz
    rfl

private lemma czAppToCnot_cnotCount {n : ℕ} (g : GateApp czLib n) :
    cnotCount (czAppToCnot g) = if g.gate.arity = 2 then 1 else 0 := by
  unfold czAppToCnot
  by_cases h : g.gate.arity = 1
  · rw [dif_pos h]
    have hne : g.gate.arity ≠ 2 := by omega
    rw [if_neg hne]
    simp [cnotCount, h]
  · rw [dif_neg h]
    have hcz : g.gate = czGate := by
      rcases g.mem with h1 | h1
      · exact absurd h1.1 h
      · exact h1
    have h2 : g.gate.arity = 2 := by rw [hcz]; rfl
    rw [if_pos h2, cnotCount_mapCircuit, czGateAsCnot_cnotCount]

private noncomputable def czToCnot {n : ℕ} : Circuit czLib n → Circuit gateLib n
  | [] => []
  | g :: gs => czAppToCnot g ++ czToCnot gs

private lemma czToCnot_unitary {n : ℕ} (c : Circuit czLib n) :
    (czToCnot c).unitary = c.unitary := by
  induction c with
  | nil => simp [czToCnot, Circuit.unitary]
  | cons g gs ih =>
      have hcons : g :: gs = [g] ++ gs := rfl
      rw [czToCnot, circuit_unitary_append, ih, czAppToCnot_unitary]
      conv_rhs => rw [hcons, circuit_unitary_append]
      simp [Circuit.unitary]

private lemma czToCnot_cnotCount {n : ℕ} (c : Circuit czLib n) :
    cnotCount (czToCnot c) = czCount c := by
  induction c with
  | nil => simp [czToCnot, cnotCount, czCount]
  | cons g gs ih =>
      rw [czToCnot, cnotCount_append, czAppToCnot_cnotCount, ih]
      simp [czCount, List.countP_cons]
      split_ifs <;> omega

/-! ### Diagonal absorption and commutation lemmas -/

private lemma embedOp_czGate_eq_diagonal {n : ℕ} (w : Fin 2 ↪ Fin n) :
    embedOp czGate.mat w =
      Matrix.diagonal (fun y : Qubits n => if y (w 0) && y (w 1) then (-1 : ℂ) else 1) := by
  ext y z
  simp only [embedOp, czGate, Gate.ofMatrix2, czMat, Matrix.submatrix_apply, Matrix.of_apply,
    Matrix.diagonal_apply, Function.comp_apply, Prod.mk.injEq]
  have hiff :
      ((∀ a : Fin n, a ∉ Set.range w → y a = z a) ∧ (y (w 0) = z (w 0) ∧ y (w 1) = z (w 1))) ↔
      y = z := by
    constructor
    · rintro ⟨hoff, h0, h1⟩
      funext a
      by_cases ha : a ∈ Set.range w
      · obtain ⟨i, rfl⟩ := ha
        fin_cases i
        · exact h0
        · exact h1
      · exact hoff a ha
    · rintro rfl
      exact ⟨fun _ _ => rfl, rfl, rfl⟩
  by_cases hyz : y = z
  · subst hyz; simp only [↓reduceIte, and_self, implies_true]
    rfl
  · rw [if_neg hyz]
    split_ifs with h1 h2
    · exact absurd (hiff.mp ⟨h1, h2⟩) hyz
    · exact absurd (hiff.mp ⟨h1, h2⟩) hyz
    · rfl
    · rfl

private lemma embedOp_diag_succEmb {m : ℕ} (d : Qubits m → ℂ) :
    embedOp (Matrix.diagonal d) (Fin.succEmb m) = Matrix.diagonal (fun y => d (Fin.tail y)) := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.diagonal_apply]
  have hrange : ∀ a : Fin (m + 1), a ∉ Set.range (Fin.succEmb m) ↔ a = 0 := by
    intro a
    refine Fin.cases ?_ (fun j => ?_) a
    · simp [Fin.succEmb]
    · simp only [Fin.succEmb, Fin.succ_ne_zero, iff_false, not_not]
      exact ⟨j, rfl⟩
  have htail : ∀ w : Qubits (m + 1), w ∘ (Fin.succEmb m) = Fin.tail w := fun _ => rfl
  simp only [hrange, forall_eq, htail]
  have hiff : (y 0 = z 0 ∧ Fin.tail y = Fin.tail z) ↔ y = z := by
    constructor
    · rintro ⟨h0, ht⟩
      funext i
      refine Fin.cases h0 (fun j => congrFun ht j) i
    · rintro rfl; exact ⟨rfl, rfl⟩
  by_cases hyz : y = z
  · subst hyz; simp only [↓reduceIte]
  · rw [if_neg hyz]
    split_ifs with h1 h2
    · exact absurd (hiff.mp ⟨h1, h2⟩) hyz
    · rfl
    · rfl

private lemma embedOp_diag_comm_muxRotQ {m : ℕ} (d : Qubits m → ℂ)
    (R : ℝ → Matrix Bool Bool ℂ) (θ : Qubits m → ℝ) :
    embedOp (Matrix.diagonal d) (Fin.succEmb m) * muxRotQ R θ =
      muxRotQ R θ * embedOp (Matrix.diagonal d) (Fin.succEmb m) := by
  rw [embedOp_diag_succEmb]
  ext y z
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, muxRotQ, muxRot, Matrix.submatrix_apply,
    Matrix.of_apply, splitTop]
  split_ifs with h
  · rw [h, mul_comm]
  · simp

private lemma embedOp_diag_comm_diagonal {n : ℕ} (d₁ d₂ : Qubits n → ℂ) :
    Matrix.diagonal d₁ * Matrix.diagonal d₂ = Matrix.diagonal d₂ * Matrix.diagonal d₁ := by
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext y; exact mul_comm _ _

private lemma diagonal_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ι → ℂ} (hd : ∀ i, ‖d i‖ = 1) :
    Matrix.diagonal d ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq,
      hd i, one_pow, Complex.ofReal_one]
  · simp [hij]

private lemma mux2_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A₁ B₁ A₂ B₂ : Matrix ι ι ℂ) :
    mux2 A₁ B₁ * mux2 A₂ B₂ = mux2 (A₁ * A₂) (B₁ * B₂) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [mux2, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  cases a <;> cases b <;> simp [Matrix.mul_apply]

private lemma diagonal_split_mux2 {m : ℕ} (δ : Qubits (m + 1) → ℂ) :
    (Matrix.diagonal δ).submatrix (splitTopEquiv m).symm (splitTopEquiv m).symm =
      mux2 (Matrix.diagonal fun x => δ (Fin.cons false x))
           (Matrix.diagonal fun x => δ (Fin.cons true x)) := by
  have hcons_iff : ∀ (b : Bool) (x y : Qubits m),
      (Fin.cons b x : Qubits (m + 1)) = Fin.cons b y ↔ x = y := by
    intro b x y
    constructor
    · intro h; funext j; have := congrFun h j.succ; simpa using this
    · rintro rfl; rfl
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [Matrix.submatrix_apply, Matrix.diagonal_apply, mux2, Matrix.of_apply,
    splitTopEquiv, Equiv.coe_fn_symm_mk]
  cases a <;> cases b
  · simp [hcons_iff, Matrix.diagonal_apply]
  · have hne : (Fin.cons false x : Qubits (m + 1)) ≠ Fin.cons true y := by
      intro h; have := congrFun h 0; simp at this
    simp [hne]
  · have hne : (Fin.cons true x : Qubits (m + 1)) ≠ Fin.cons false y := by
      intro h; have := congrFun h 0; simp at this
    simp [hne]
  · simp [hcons_iff, Matrix.diagonal_apply]

/-! ### Base case `n = 2` up to diagonal (2 CNOTs, via Theorem 14) -/

private lemma two_qubit_up_to_diag (U : Matrix (Qubits 2) (Qubits 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Qubits 2) ℂ) :
    ∃ (c : Circuit gateLib 2) (d : Qubits 2 → ℂ),
      (∀ y, ‖d y‖ = 1) ∧ U = c.unitary * Matrix.diagonal d ∧ cnotCount c ≤ 2 := by
  let U' : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
    U.submatrix qubits2Equiv.symm qubits2Equiv.symm
  have hU' : U' ∈ Matrix.unitaryGroup (Bool × Bool) ℂ :=
    submatrix_mem_unitaryGroup qubits2Equiv.symm hU
  obtain ⟨d', hd', a, ha, b, hb, c, hc, e, he, θ₁, θ₂, hdec⟩ :=
    two_qubit_diag_two_cnot.1 U' hU'
  let circ : Circuit gateLib 2 :=
    [oneQApp a ha 0, oneQApp b hb 1,
     ⟨cnotGate, Or.inr rfl, Function.Embedding.refl (Fin 2)⟩,
     oneQApp (ry θ₁) (ry_mem_unitaryGroup θ₁) 0,
     oneQApp (ry θ₂) (ry_mem_unitaryGroup θ₂) 1,
     ⟨cnotGate, Or.inr rfl, Function.Embedding.refl (Fin 2)⟩,
     oneQApp c hc 0, oneQApp e he 1]
  have hcirc_cnt : cnotCount circ = 2 := by
    simp [circ, cnotCount, oneQApp, Gate.ofMatrix1, cnotGate, Gate.ofMatrix2]
  have hcnot_u : embedOp cnotGate.mat (Function.Embedding.refl (Fin 2)) =
      cnot.submatrix qubits2Equiv qubits2Equiv :=
    embedOp_refl (cnot.submatrix qubits2Equiv qubits2Equiv)
  have hpair_u : ∀ (X Y : Matrix Bool Bool ℂ) (hX : X ∈ Matrix.unitaryGroup Bool ℂ)
      (hY : Y ∈ Matrix.unitaryGroup Bool ℂ),
      embedOp (oneQApp Y hY 1).gate.mat (oneQApp Y hY 1).wires *
      embedOp (oneQApp X hX 0).gate.mat (oneQApp X hX 0).wires =
        (X ⊗ₖ Y).submatrix qubits2Equiv qubits2Equiv := by
    intro X Y hX hY
    dsimp only [oneQApp]
    rw [embed_oneQ_2_1, embed_oneQ_2_0, ← submatrix_mul_equiv, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]
  have hcirc_u : circ.unitary =
      ((c ⊗ₖ e) * cnot * (ry θ₁ ⊗ₖ ry θ₂) * cnot * (a ⊗ₖ b)).submatrix
        qubits2Equiv qubits2Equiv := by
    simp only [circ, Circuit.unitary, List.map_cons, List.map_nil, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, List.prod_cons, List.prod_nil, mul_one]
    have h1 := hpair_u c e hc he
    have h2 := hpair_u (ry θ₁) (ry θ₂) (ry_mem_unitaryGroup θ₁) (ry_mem_unitaryGroup θ₂)
    have h3 := hpair_u a b ha hb
    simp only [submatrix_mul_equiv]
    rw [← h1, ← h2, ← h3, ← hcnot_u]
    simp only [Matrix.mul_assoc]
  have hdiag_sub : (Matrix.diagonal d').submatrix qubits2Equiv qubits2Equiv =
      Matrix.diagonal (d' ∘ qubits2Equiv) := by
    ext y z
    simp [Matrix.submatrix_apply, Matrix.diagonal_apply, qubits2Equiv.injective.eq_iff]
  have hU_eq : U = circ.unitary * Matrix.diagonal (d' ∘ qubits2Equiv) := by
    have hsub := congrArg (fun M => M.submatrix qubits2Equiv qubits2Equiv) hdec
    have hUsub : U'.submatrix qubits2Equiv qubits2Equiv = U := by
      ext y z; simp [U']
    rw [hUsub, submatrix_mul_equiv, ← hcirc_u, hdiag_sub] at hsub
    exact hsub
  exact ⟨circ, d' ∘ qubits2Equiv, fun y => hd' (qubits2Equiv y), hU_eq, by omega⟩

/-! ### Mutual induction on `m ≥ 2` for up-to-diagonal bound `d(n)` and exact bound `c(n)` -/

private lemma qsd_opt_bounds :
    ∀ k : ℕ,
      (∀ U ∈ Matrix.unitaryGroup (Qubits (k + 2)) ℂ,
        ∃ (c : Circuit gateLib (k + 2)) (d : Qubits (k + 2) → ℂ),
          (∀ y, ‖d y‖ = 1) ∧ U = c.unitary * Matrix.diagonal d ∧
          (cnotCount c : ℝ) ≤ 23 / 48 * 4 ^ (k + 2) - 3 / 2 * 2 ^ (k + 2) + 1 / 3) ∧
      (∀ U ∈ Matrix.unitaryGroup (Qubits (k + 2)) ℂ,
        ∃ c : Circuit gateLib (k + 2), c.unitary = U ∧
          (cnotCount c : ℝ) ≤ 23 / 48 * 4 ^ (k + 2) - 3 / 2 * 2 ^ (k + 2) + 4 / 3)
  | 0 => by
      constructor
      · intro U hU
        obtain ⟨c, d, hd, hEq, hcnt⟩ := two_qubit_up_to_diag U hU
        refine ⟨c, d, hd, hEq, ?_⟩
        have hcntR : (cnotCount c : ℝ) ≤ 2 := by exact_mod_cast hcnt
        norm_num
        linarith
      · intro U hU
        obtain ⟨c, hu, hcnt⟩ := two_qubit_three_cnot.1 U hU
        refine ⟨c, hu, ?_⟩
        have hcntR : (cnotCount c : ℝ) ≤ 3 := by exact_mod_cast hcnt
        norm_num
        linarith
  | k + 1 => by
      let m : ℕ := k + 2
      have hm1 : 1 ≤ m := by omega
      obtain ⟨ih_diag, ih_exact⟩ := qsd_opt_bounds k
      -- Helper: decompose any `(m+1)`-qubit unitary into 3 `d(m)` circuits + 1 bottom-left `V₁'`
      have hstep : ∀ U ∈ Matrix.unitaryGroup (Qubits (m + 1)) ℂ,
          ∃ (c_pre : Circuit gateLib (m + 1)) (V₁' : Matrix (Qubits m) (Qubits m) ℂ),
            V₁' ∈ Matrix.unitaryGroup (Qubits m) ℂ ∧
            U = c_pre.unitary * embedOp V₁' (Fin.succEmb m) ∧
            (cnotCount c_pre : ℝ) ≤
              3 * (23 / 48 * 4 ^ m - 3 / 2 * 2 ^ m + 1 / 3) + 3 * (2 : ℝ) ^ m - 1 := by
        intro U hU
        let U' : Matrix (Bool × Qubits m) (Bool × Qubits m) ℂ :=
          U.submatrix (splitTopEquiv m).symm (splitTopEquiv m).symm
        have hU' : U' ∈ Matrix.unitaryGroup (Bool × Qubits m) ℂ :=
          submatrix_mem_unitaryGroup (splitTopEquiv m).symm hU
        obtain ⟨A₁, hA₁, B₁, hB₁, A₂, hA₂, B₂, hB₂, C, S, hCS, hcsd⟩ :=
          (csd (ι := Qubits m)).1 U' hU'
        obtain ⟨β, hβ⟩ := (csd (ι := Qubits m)).2.2 C S hCS
        rw [hβ] at hcsd
        -- Implement `muxRotQ ry β` with `2^m` CZ gates, first gate is CZ
        obtain ⟨c_cz, hc_cz_u, hc_cz_cnt, g0, hg0_head, hg0_ar⟩ := (muxRy_cz_count m hm1 β).1
        cases c_cz with
        | nil => simp at hg0_head
        | cons g0 c_rest =>
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hg0_head
            subst hg0_head
            have hg0_cz : g0.gate = czGate := by
              rcases g0.mem with h1 | h2
              · exfalso; have := h1.1; omega
              · exact h2
            have hc_rest_cnt : czCount c_rest = 2 ^ m - 1 := by
              have h1 : czCount (g0 :: c_rest) = czCount c_rest + 1 := by
                simp [czCount, List.countP_cons, hg0_ar]
              omega
            let c_ry : Circuit gateLib (m + 1) := czToCnot c_rest
            have hc_ry_u : c_ry.unitary = Circuit.unitary c_rest := czToCnot_unitary c_rest
            have hc_ry_cnt : cnotCount c_ry = 2 ^ m - 1 := by
              rw [czToCnot_cnotCount, hc_rest_cnt]
            have hmux_ry_eq : muxRotQ ry β = c_ry.unitary * embedOp g0.gate.mat g0.wires := by
              rw [← hc_cz_u, hc_ry_u]
              have hcons : g0 :: c_rest = [g0] ++ c_rest := rfl
              rw [hcons, circuit_unitary_append]
              simp [Circuit.unitary]
            -- Express `embedOp g0.gate.mat g0.wires` as a diagonal `±1` matrix
            have hg0_ar' : g0.gate.arity = 2 := hg0_ar
            let w0 : Fin 2 ↪ Fin (m + 1) := hg0_ar' ▸ g0.wires
            let δ0 : Qubits (m + 1) → ℂ := fun y => if y (w0 0) && y (w0 1) then -1 else 1
            have hg0_diag : embedOp g0.gate.mat g0.wires = Matrix.diagonal δ0 := by
              have heq : embedOp g0.gate.mat g0.wires = embedOp czGate.mat w0 := by
                rcases g0 with ⟨gate, mem, wires⟩
                dsimp only [w0] at hg0_cz hg0_ar' ⊢
                subst hg0_cz; rfl
              rw [heq, embedOp_czGate_eq_diagonal w0]
            have hδ0_sq : ∀ y, δ0 y * δ0 y = 1 := fun y => by
              dsimp only [δ0]; split_ifs <;> norm_num
            have hδ0_norm : ∀ y, ‖δ0 y‖ = 1 := fun y => by
              dsimp only [δ0]; split_ifs <;> simp
            have hg0_sq : embedOp g0.gate.mat g0.wires * embedOp g0.gate.mat g0.wires = 1 := by
              rw [hg0_diag, Matrix.diagonal_mul_diagonal]
              ext y z; simp [Matrix.diagonal_apply, Matrix.one_apply, hδ0_sq]
            -- Absorb `g0` into `mux2 A₂ B₂`
            let D₀ : Matrix (Qubits m) (Qubits m) ℂ :=
              Matrix.diagonal fun x => δ0 (Fin.cons false x)
            let D₁ : Matrix (Qubits m) (Qubits m) ℂ :=
              Matrix.diagonal fun x => δ0 (Fin.cons true x)
            have hD₀_u : D₀ ∈ Matrix.unitaryGroup (Qubits m) ℂ :=
              diagonal_mem_unitaryGroup fun x => hδ0_norm _
            have hD₁_u : D₁ ∈ Matrix.unitaryGroup (Qubits m) ℂ :=
              diagonal_mem_unitaryGroup fun x => hδ0_norm _
            -- Demultiplex `mux2 A₁ B₁` and `mux2 (D₀ * A₂) (D₁ * B₂)`
            obtain ⟨V₄, hV₄, V₃, hV₃, γ, hdemux1⟩ :=
              (demultiplex (ι := Qubits m)).1 A₁ hA₁ B₁ hB₁
            obtain ⟨V₂, hV₂, V₁, hV₁, α, hdemux2⟩ :=
              (demultiplex (ι := Qubits m)).1 (D₀ * A₂) (Submonoid.mul_mem _ hD₀_u hA₂)
                (D₁ * B₂) (Submonoid.mul_mem _ hD₁_u hB₂)
            -- Assemble `U` on `Qubits (m + 1)`
            have hU_fact :
                U = embedOp V₄ (Fin.succEmb m) * muxRotQ rz γ *
                    embedOp V₃ (Fin.succEmb m) * c_ry.unitary *
                    embedOp V₂ (Fin.succEmb m) * muxRotQ rz α *
                    embedOp V₁ (Fin.succEmb m) := by
              have hsub := congrArg (fun M => M.submatrix (splitTopEquiv m) (splitTopEquiv m)) hcsd
              have hUsub : U'.submatrix (splitTopEquiv m) (splitTopEquiv m) = U := by
                ext y z; simp [U']
              rw [hUsub, submatrix_mul_equiv, submatrix_mul_equiv] at hsub
              have hmux1 : (mux2 A₁ B₁).submatrix (splitTopEquiv m) (splitTopEquiv m) =
                  embedOp V₄ (Fin.succEmb m) * muxRotQ rz γ * embedOp V₃ (Fin.succEmb m) := by
                rw [hdemux1, submatrix_mul_equiv, submatrix_mul_equiv,
                  splitTop_one_kronecker, splitTop_one_kronecker]
                rfl
              have hg0_sub : embedOp g0.gate.mat g0.wires *
                  (mux2 A₂ B₂).submatrix (splitTopEquiv m) (splitTopEquiv m) =
                  (mux2 (D₀ * A₂) (D₁ * B₂)).submatrix (splitTopEquiv m) (splitTopEquiv m) := by
                have h1 : embedOp g0.gate.mat g0.wires =
                    (mux2 D₀ D₁).submatrix (splitTopEquiv m) (splitTopEquiv m) := by
                  rw [hg0_diag, ← diagonal_split_mux2 δ0]
                  ext y z
                  simp [Matrix.submatrix_apply, Matrix.diagonal_apply,
                    (splitTopEquiv m).injective.eq_iff]
                rw [h1, ← submatrix_mul_equiv, mux2_mul]
              have hmux2 : (mux2 (D₀ * A₂) (D₁ * B₂)).submatrix (splitTopEquiv m) (splitTopEquiv m) =
                  embedOp V₂ (Fin.succEmb m) * muxRotQ rz α * embedOp V₁ (Fin.succEmb m) := by
                rw [hdemux2, submatrix_mul_equiv, submatrix_mul_equiv,
                  splitTop_one_kronecker, splitTop_one_kronecker]
                rfl
              change U = (mux2 A₁ B₁).submatrix (splitTopEquiv m) (splitTopEquiv m) *
                  muxRotQ ry β * (mux2 A₂ B₂).submatrix (splitTopEquiv m) (splitTopEquiv m) at hsub
              rw [hsub, hmux1, hmux_ry_eq]
              calc embedOp V₄ (Fin.succEmb m) * muxRotQ rz γ * embedOp V₃ (Fin.succEmb m) *
                    (c_ry.unitary * embedOp g0.gate.mat g0.wires) *
                    (mux2 A₂ B₂).submatrix (splitTopEquiv m) (splitTopEquiv m)
                  = embedOp V₄ (Fin.succEmb m) * muxRotQ rz γ * embedOp V₃ (Fin.succEmb m) *
                    c_ry.unitary *
                    (embedOp g0.gate.mat g0.wires *
                      (mux2 A₂ B₂).submatrix (splitTopEquiv m) (splitTopEquiv m)) := by
                      simp only [Matrix.mul_assoc]
                _ = embedOp V₄ (Fin.succEmb m) * muxRotQ rz γ * embedOp V₃ (Fin.succEmb m) *
                    c_ry.unitary *
                    (embedOp V₂ (Fin.succEmb m) * muxRotQ rz α * embedOp V₁ (Fin.succEmb m)) := by
                      rw [hg0_sub, hmux2]
                _ = _ := by simp only [Matrix.mul_assoc]
            -- Commutation of `embedOp (diagonal d)` with `c_ry.unitary`
            have hcomm_cry : ∀ (d : Qubits m → ℂ),
                embedOp (Matrix.diagonal d) (Fin.succEmb m) * c_ry.unitary =
                c_ry.unitary * embedOp (Matrix.diagonal d) (Fin.succEmb m) := by
              intro d
              have hcry_eq : c_ry.unitary = muxRotQ ry β * embedOp g0.gate.mat g0.wires := by
                rw [hmux_ry_eq, Matrix.mul_assoc, hg0_sq, Matrix.mul_one]
              calc embedOp (Matrix.diagonal d) (Fin.succEmb m) * c_ry.unitary
                  = (embedOp (Matrix.diagonal d) (Fin.succEmb m) * muxRotQ ry β) *
                      embedOp g0.gate.mat g0.wires := by
                      rw [hcry_eq, Matrix.mul_assoc]
                _ = muxRotQ ry β * (embedOp (Matrix.diagonal d) (Fin.succEmb m) *
                      embedOp g0.gate.mat g0.wires) := by
                      rw [embedOp_diag_comm_muxRotQ d ry β, Matrix.mul_assoc]
                _ = muxRotQ ry β * (embedOp g0.gate.mat g0.wires *
                      embedOp (Matrix.diagonal d) (Fin.succEmb m)) := by
                      rw [embedOp_diag_succEmb, hg0_diag, embedOp_diag_comm_diagonal]
                _ = c_ry.unitary * embedOp (Matrix.diagonal d) (Fin.succEmb m) := by
                      rw [hcry_eq, Matrix.mul_assoc]
            -- Now apply `ih_diag` to `V₄`, `Δ₄ * V₃`, `Δ₃ * V₂`
            obtain ⟨cv₄, d₄, hd₄, hV₄_eq, hcnt₄⟩ := ih_diag V₄ hV₄
            have hΔ₄_u : Matrix.diagonal d₄ ∈ Matrix.unitaryGroup (Qubits m) ℂ :=
              diagonal_mem_unitaryGroup hd₄
            obtain ⟨cv₃, d₃, hd₃, hV₃_eq, hcnt₃⟩ :=
              ih_diag (Matrix.diagonal d₄ * V₃) (Submonoid.mul_mem _ hΔ₄_u hV₃)
            have hΔ₃_u : Matrix.diagonal d₃ ∈ Matrix.unitaryGroup (Qubits m) ℂ :=
              diagonal_mem_unitaryGroup hd₃
            obtain ⟨cv₂, d₂, hd₂, hV₂_eq, hcnt₂⟩ :=
              ih_diag (Matrix.diagonal d₃ * V₂) (Submonoid.mul_mem _ hΔ₃_u hV₂)
            have hΔ₂_u : Matrix.diagonal d₂ ∈ Matrix.unitaryGroup (Qubits m) ℂ :=
              diagonal_mem_unitaryGroup hd₂
            obtain ⟨cα, huα, hcntα⟩ := muxRot_cnot_count rz (Or.inl rfl) m hm1 α
            obtain ⟨cγ, huγ, hcntγ⟩ := muxRot_cnot_count rz (Or.inl rfl) m hm1 γ
            let c_pre : Circuit gateLib (m + 1) :=
              cα ++ mapCircuit (Fin.succEmb m) cv₂ ++ c_ry ++
              mapCircuit (Fin.succEmb m) cv₃ ++ cγ ++ mapCircuit (Fin.succEmb m) cv₄
            refine ⟨c_pre, Matrix.diagonal d₂ * V₁, Submonoid.mul_mem _ hΔ₂_u hV₁, ?_, ?_⟩
            · have hcu : c_pre.unitary =
                  embedOp cv₄.unitary (Fin.succEmb m) * muxRotQ rz γ *
                  embedOp cv₃.unitary (Fin.succEmb m) * c_ry.unitary *
                  embedOp cv₂.unitary (Fin.succEmb m) * muxRotQ rz α := by
                simp only [c_pre, circuit_unitary_append, mapCircuit_unitary, huα, huγ,
                  Matrix.mul_assoc]
              rw [hU_fact, hcu, hV₄_eq, embedOp_mul]
              calc embedOp cv₄.unitary (Fin.succEmb m) *
                    embedOp (Matrix.diagonal d₄) (Fin.succEmb m) * muxRotQ rz γ *
                    embedOp V₃ (Fin.succEmb m) * c_ry.unitary *
                    embedOp V₂ (Fin.succEmb m) * muxRotQ rz α * embedOp V₁ (Fin.succEmb m)
                  = embedOp cv₄.unitary (Fin.succEmb m) * muxRotQ rz γ *
                    (embedOp (Matrix.diagonal d₄) (Fin.succEmb m) *
                      embedOp V₃ (Fin.succEmb m)) * c_ry.unitary *
                    embedOp V₂ (Fin.succEmb m) * muxRotQ rz α * embedOp V₁ (Fin.succEmb m) := by
                      simp only [Matrix.mul_assoc]
                      rw [← Matrix.mul_assoc (embedOp (Matrix.diagonal d₄) (Fin.succEmb m)),
                        embedOp_diag_comm_muxRotQ (m := m) d₄ rz γ]
                      simp only [Matrix.mul_assoc]
                _ = embedOp cv₄.unitary (Fin.succEmb m) * muxRotQ rz γ *
                    embedOp cv₃.unitary (Fin.succEmb m) *
                    (embedOp (Matrix.diagonal d₃) (Fin.succEmb m) * c_ry.unitary) *
                    embedOp V₂ (Fin.succEmb m) * muxRotQ rz α * embedOp V₁ (Fin.succEmb m) := by
                      rw [← embedOp_mul, hV₃_eq, embedOp_mul]
                      simp only [Matrix.mul_assoc]
                _ = embedOp cv₄.unitary (Fin.succEmb m) * muxRotQ rz γ *
                    embedOp cv₃.unitary (Fin.succEmb m) * c_ry.unitary *
                    (embedOp (Matrix.diagonal d₃) (Fin.succEmb m) *
                      embedOp V₂ (Fin.succEmb m)) * muxRotQ rz α * embedOp V₁ (Fin.succEmb m) := by
                      rw [hcomm_cry d₃]
                      simp only [Matrix.mul_assoc]
                _ = embedOp cv₄.unitary (Fin.succEmb m) * muxRotQ rz γ *
                    embedOp cv₃.unitary (Fin.succEmb m) * c_ry.unitary *
                    embedOp cv₂.unitary (Fin.succEmb m) *
                    (embedOp (Matrix.diagonal d₂) (Fin.succEmb m) * muxRotQ rz α) *
                    embedOp V₁ (Fin.succEmb m) := by
                      rw [← embedOp_mul, hV₂_eq, embedOp_mul]
                      simp only [Matrix.mul_assoc]
                _ = embedOp cv₄.unitary (Fin.succEmb m) * muxRotQ rz γ *
                    embedOp cv₃.unitary (Fin.succEmb m) * c_ry.unitary *
                    embedOp cv₂.unitary (Fin.succEmb m) * muxRotQ rz α *
                    embedOp (Matrix.diagonal d₂ * V₁) (Fin.succEmb m) := by
                      rw [embedOp_diag_comm_muxRotQ (m := m) d₂ rz α, embedOp_mul]
                      simp only [Matrix.mul_assoc]
            · have htot : cnotCount c_pre =
                  cnotCount cα + cnotCount cv₂ + cnotCount c_ry +
                  cnotCount cv₃ + cnotCount cγ + cnotCount cv₄ := by
                simp only [c_pre, cnotCount_append, cnotCount_mapCircuit]
              rw [htot, hcntα, hc_ry_cnt, hcntγ]
              have h1le : 1 ≤ 2 ^ m := Nat.one_le_two_pow
              have hcast : ((2 ^ m - 1 : ℕ) : ℝ) = (2 : ℝ) ^ m - 1 := by
                rw [Nat.cast_sub h1le]; push_cast; rfl
              push_cast
              rw [hcast]
              dsimp only [m] at hcnt₂ hcnt₃ hcnt₄ ⊢
              linarith
      constructor
      · intro U hU
        obtain ⟨c_pre, V₁', hV₁', hU_eq, hpre_cnt⟩ := hstep U hU
        obtain ⟨cv₁, d₁, hd₁, hV₁_eq, hcnt₁⟩ := ih_diag V₁' hV₁'
        let c_tot : Circuit gateLib (m + 1) := mapCircuit (Fin.succEmb m) cv₁ ++ c_pre
        refine ⟨c_tot, fun y => d₁ (Fin.tail y), fun y => hd₁ (Fin.tail y), ?_, ?_⟩
        · rw [hU_eq, hV₁_eq, embedOp_mul, embedOp_diag_succEmb]
          simp only [c_tot, circuit_unitary_append, mapCircuit_unitary, Matrix.mul_assoc]
          rfl
        · have htot : cnotCount c_tot = cnotCount cv₁ + cnotCount c_pre := by
            simp only [c_tot, cnotCount_append, cnotCount_mapCircuit]
          rw [htot]
          push_cast
          have hpow4 : (4 : ℝ) ^ (m + 1) = 4 * (4 : ℝ) ^ m := by rw [pow_succ, mul_comm]
          have hpow2 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ, mul_comm]
          change (cnotCount cv₁ : ℝ) + (cnotCount c_pre : ℝ) ≤
            23 / 48 * (4 : ℝ) ^ (m + 1) - 3 / 2 * (2 : ℝ) ^ (m + 1) + 1 / 3
          rw [hpow4, hpow2]
          dsimp only [m] at hcnt₁ hpre_cnt ⊢
          linarith
      · intro U hU
        obtain ⟨c_pre, V₁', hV₁', hU_eq, hpre_cnt⟩ := hstep U hU
        obtain ⟨cv₁, huv₁, hcnt₁⟩ := ih_exact V₁' hV₁'
        let c_tot : Circuit gateLib (m + 1) := mapCircuit (Fin.succEmb m) cv₁ ++ c_pre
        refine ⟨c_tot, ?_, ?_⟩
        · rw [hU_eq, ← huv₁]
          simp only [c_tot, circuit_unitary_append, mapCircuit_unitary]
        · have htot : cnotCount c_tot = cnotCount cv₁ + cnotCount c_pre := by
            simp only [c_tot, cnotCount_append, cnotCount_mapCircuit]
          rw [htot]
          push_cast
          have hpow4 : (4 : ℝ) ^ (m + 1) = 4 * (4 : ℝ) ^ m := by rw [pow_succ, mul_comm]
          have hpow2 : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by rw [pow_succ, mul_comm]
          change (cnotCount cv₁ : ℝ) + (cnotCount c_pre : ℝ) ≤
            23 / 48 * (4 : ℝ) ^ (m + 1) - 3 / 2 * (2 : ℝ) ^ (m + 1) + 4 / 3
          rw [hpow4, hpow2]
          dsimp only [m] at hcnt₁ hpre_cnt ⊢
          linarith

end SolCnotCountQSD

theorem solution (n : ℕ) (hn : 1 ≤ n) (U : Matrix (Qubits n) (Qubits n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Qubits n) ℂ) :
    ∃ c : Circuit gateLib n, c.unitary = U ∧
      (cnotCount c : ℝ) ≤ 23 / 48 * 4 ^ n - 3 / 2 * 2 ^ n + 4 / 3 := by
  match n with
  | 0 => omega
  | 1 =>
      let g : GateApp gateLib 1 :=
        ⟨⟨1, U⟩, Or.inl ⟨rfl, hU⟩, Function.Embedding.refl (Fin 1)⟩
      refine ⟨[g], ?_, ?_⟩
      · rw [show Circuit.unitary ([g] : Circuit gateLib 1) = embedOp U (Function.Embedding.refl (Fin 1)) by
              simp [Circuit.unitary, g]]
        exact SolCnotCountQSD.embedOp_refl U
      · have h0 : cnotCount ([g] : Circuit gateLib 1) = 0 := by
          simp [cnotCount, g]
        rw [h0]
        norm_num
  | k + 2 =>
      exact (SolCnotCountQSD.qsd_opt_bounds k).2 U hU
