-- Prove2me | solution 1 for GL2QFT.Circuits.cyclicClock_dyadic_fourier_poly
-- status  : ACCEPTED   (prove)
-- author  : @marozols
-- created : 2026-11-30T07:04:21.105106+00:00
-- url     : https://prove2.me/submissions/07953626-b32b-4955-b879-c0f0d49cdb82

import Definitions.hex_db.hex_d5.Def_GL2QFT_Circuits_CyclicDyadic
import Theorems.hex_9d.hex_8b.Thm_ShorAlgorithms_QFT_qft_circuit_eq
import Theorems.hex_7d.hex_b9.Thm_GL2QFT_Circuits_cyclicDyadic_gate_synthesis
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicFrequency GL2QFT.Circuits.CyclicPhase QAlgorithms QAlgorithms.Complexity
namespace FrequencyMath
variable {n : ℕ} [NeZero n]
lemma chi (x y : ZMod n) :
    qftModMat n y x = FieldData.isqrt n * ZMod.stdAddChar (x*y) := by
  have h := ZMod.toCircle_natCast (N := n) (x.val*y.val)
  simp only [Nat.cast_mul, ZMod.natCast_zmod_val] at h
  simpa only [qftModMat, Matrix.of_apply, Nat.cast_mul, ZMod.stdAddChar_apply, h]

lemma chi_star (t : ZMod n) : star (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
  change star ((ZMod.toCircle t : Circle) : ℂ) = ((ZMod.toCircle (-t) : Circle) : ℂ)
  rw [AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj _).symm

lemma scale (n : ℕ) [NeZero n] :
    (FieldData.isqrt n * FieldData.isqrt n) * (n : ℂ) = 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hs := Real.sq_sqrt hn.le
  have hsp := Real.sqrt_pos.2 hn
  simp only [FieldData.isqrt]
  norm_cast
  field_simp
  nlinarith

lemma scale_star (n : ℕ) : star (FieldData.isqrt n) = FieldData.isqrt n := by
  simp [FieldData.isqrt, RCLike.star_def]

lemma orthogonal (a x : ZMod n) :
    ∑ z, star (qftModMat n z a) * qftModMat n z x = if a = x then 1 else 0 := by
  have hs (t : ZMod n) : ∑ z, ZMod.stdAddChar (t*z) = if t=0 then (n:ℂ) else 0 := by
    split_ifs with h
    · simp [h]
    · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n h)
  have term (z : ZMod n) : star (qftModMat n z a) * qftModMat n z x =
      (FieldData.isqrt n * FieldData.isqrt n) * ZMod.stdAddChar ((x-a)*z) := by
    rw [chi, chi, star_mul, chi_star, scale_star, sub_mul, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  simp_rw [term]
  rw [← Finset.mul_sum, hs]
  by_cases h : a=x
  · subst x; simpa using scale n
  · simp [sub_ne_zero.mpr (Ne.symm h), h]


lemma norm_phase (t : ℝ) : ‖phase t‖=1 := by simp [phase,Complex.norm_exp]
lemma phase_add (s t : ℝ) : phase (s+t)=phase s*phase t := by
  unfold phase;rw [←Complex.exp_add];congr 1;push_cast;ring
lemma phase_int (k : ℤ) : phase (k:ℝ)=1 := by
  unfold phase;convert Complex.exp_int_mul_two_pi_mul_I k using 2 <;> push_cast <;> ring
lemma phase_pow (t : ℝ) (k : ℕ) : (phase t)^k=phase ((k:ℝ)*t) := by
  unfold phase;rw [←Complex.exp_nat_mul];congr 1;push_cast;ring
lemma phase_star (t : ℝ) : star (phase t)=phase (-t) := by simp [phase,RCLike.star_def,←Complex.exp_conj,map_ofNat]
lemma fourier_eq (x y : ZMod n) : qftModMat n y x=FieldData.isqrt n*phase ((x.val:ℝ)*y.val/n) := by
  unfold qftModMat phase;simp only [Matrix.of_apply];congr 2;push_cast;ring
lemma symm_fourier (x y : ZMod n) : qftModMat n x y=qftModMat n y x := by simp only [chi,mul_comm x y]
lemma sq_scale (n : ℕ) [NeZero n] : FieldData.isqrt n*FieldData.isqrt n=(n:ℂ)⁻¹ := by
  apply (eq_inv_of_mul_eq_one_left (scale n))
lemma Fourier_le_one (x y : ZMod n) : ‖qftModMat n x y‖≤1 := by
  rw [fourier_eq,norm_mul,norm_phase,mul_one];simp only [FieldData.isqrt,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply inv_le_one_of_one_le₀;apply Real.one_le_sqrt.mpr;exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne n))

lemma zmod_range {M : ℕ} [NeZero M] {α : Type} [AddCommMonoid α] (f : ℕ → α) :
    ∑ j : ZMod M,f j.val=∑ j ∈ Finset.range M,f j := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M);subst M
  exact Fin.sum_univ_eq_sum_range _ _
lemma prob_re (z : ℂ) : (star z*z).re=‖z‖^2 := by
  rw [RCLike.star_def,mul_comm,Complex.mul_conj];exact Complex.normSq_eq_norm_sq z

def seed (M : ℕ) (v : ℝ) (j : ZMod M) := FieldData.isqrt M*phase ((j.val:ℝ)*v)
lemma clock_transform (N M : ℕ) [NeZero M] (x : ZMod N) (y : ZMod M) :
    amplitude N M x y = ∑ j : ZMod M,star (qftModMat M j y)*seed M ((x.val:ℝ)/N) j := by
  unfold amplitude;rw [Finset.mul_sum,←zmod_range (fun j => (M:ℂ)⁻¹ * (phase ((x.val:ℝ)/N-(y.val:ℝ)/M))^j)]
  apply Finset.sum_congr rfl;intro j _
  rw [phase_pow,fourier_eq,star_mul,scale_star,phase_star,seed,←sq_scale]
  rw [show (j.val:ℝ)*((x.val:ℝ)/N-(y.val:ℝ)/M) = -((y.val:ℝ)*j.val/M)+((j.val:ℝ)*((x.val:ℝ)/N)) by ring,phase_add];ring
lemma parseval (M : ℕ) [NeZero M] (v : ZMod M → ℂ) :
    ∑ y : ZMod M,star (∑ j : ZMod M,star (qftModMat M j y)*v j)*(∑ j : ZMod M,star (qftModMat M j y)*v j)=
    ∑ j : ZMod M,star (v j)*v j := by
  simp only [star_sum,star_mul,star_star,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro j _
  rw [Finset.sum_comm]
  calc _ = ∑ k : ZMod M,(star (v k)*v j)*(∑ y : ZMod M,star (qftModMat M y j)*qftModMat M y k) := by
             apply Finset.sum_congr rfl;intro k _;rw [Finset.mul_sum]
             apply Finset.sum_congr rfl;intro y _;rw [symm_fourier j y,symm_fourier k y];ring
       _ = _ := by simp_rw [orthogonal];simp
lemma normalization (N M : ℕ) [NeZero M] (x : ZMod N) : (∑ y : ZMod M,‖amplitude N M x y‖^2)=1 := by
  let v := seed M ((x.val:ℝ)/N)
  have h : (∑ y : ZMod M,star (amplitude N M x y)*amplitude N M x y)=1 := by
    simp_rw [clock_transform];rw [parseval]
    have he (j : ZMod M) : star (v j)*v j=(M:ℂ)⁻¹ := by
      unfold v seed;rw [star_mul,scale_star,phase_star,←sq_scale];let t := (j.val:ℝ)*((x.val:ℝ)/N)
      change (phase (-t)*_)*(_*phase t)=_
      calc _ = (FieldData.isqrt M*FieldData.isqrt M)*(phase (-t)*phase t) := by ring
           _ = _ := by rw [←phase_add,neg_add_cancel];simp [phase]
    change (∑ j : ZMod M,star (v j)*v j)=1
    simp_rw [he];simp [ZMod.card,NeZero.ne M]
  have hh := congrArg Complex.re h
  simpa only [Complex.re_sum,prob_re,Complex.one_re] using hh
end FrequencyMath
end

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open scoped BigOperators
namespace SeedControlledH
lemma embedOp_mul {k n : ℕ} (A B : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.mul_apply]
  by_cases hyz : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos hyz]
    let agree (u : Qubits n) : Prop := ∀ a : Fin n, a ∉ Set.range w → y a = u a
    let mkU (v : Qubits k) : Qubits n := fun a => if h : ∃ i, w i = a then v h.choose else y a
    have hmkU_w : ∀ v i, mkU v (w i) = v i := by
      intro v i
      have hex : ∃ j, w j = w i := ⟨i, rfl⟩
      simp only [mkU, dif_pos hex]
      congr 1
      exact w.injective hex.choose_spec
    have hmkU_off : ∀ v, agree (mkU v) := by
      intro v a ha
      have hneg : ¬ ∃ i, w i = a := by simpa [Set.mem_range] using ha
      simp only [mkU, dif_neg hneg]
    have hmkU_id : ∀ u, agree u → mkU (fun i => u (w i)) = u := by
      intro u hu
      funext a
      by_cases hex : ∃ i, w i = a
      · rcases hex with ⟨i, rfl⟩; exact hmkU_w (fun i => u (w i)) i
      · simp only [mkU, dif_neg hex]; exact hu a (fun ⟨i, hi⟩ => hex ⟨i, hi⟩)
    have hsum1 : (∑ u : Qubits n,
          (if agree u then A (y ∘ w) (u ∘ w) else 0) *
          (if ∀ a, a ∉ Set.range w → u a = z a then B (u ∘ w) (z ∘ w) else 0)) =
        ∑ u ∈ Finset.univ.filter agree, A (y ∘ w) (u ∘ w) * B (u ∘ w) (z ∘ w) := by
      have hrew : (∑ u : Qubits n,
            (if agree u then A (y ∘ w) (u ∘ w) else 0) *
            (if ∀ a, a ∉ Set.range w → u a = z a then B (u ∘ w) (z ∘ w) else 0)) =
          ∑ u : Qubits n, if agree u then A (y ∘ w) (u ∘ w) * B (u ∘ w) (z ∘ w) else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hua : agree u
        · have huz : ∀ a, a ∉ Set.range w → u a = z a := fun a ha => (hua a ha).symm.trans (hyz a ha)
          rw [if_pos hua, if_pos huz, if_pos hua]
        · rw [if_neg hua, zero_mul, if_neg hua]
      rw [hrew, ← Finset.sum_filter]
    rw [hsum1]
    symm
    refine Finset.sum_nbij' (fun (u : Qubits n) (i : Fin k) => u (w i)) mkU ?_ ?_ ?_ ?_ ?_
    · intro u _; exact Finset.mem_univ _
    · intro v _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmkU_off v⟩
    · intro u hu; exact hmkU_id u (Finset.mem_filter.mp hu).2
    · intro v _; funext i; exact hmkU_w v i
    · intro _ _; rfl
  · rw [if_neg hyz]
    symm
    refine Finset.sum_eq_zero fun u _ => ?_
    split_ifs with h1 h2
    · exfalso; exact hyz fun a ha => (h1 a ha).trans (h2 a ha)
    · simp
    · simp
    · simp

lemma embedOp_conjTranspose {k n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp M.conjTranspose w = (embedOp M w).conjTranspose := by
  ext y z
  simp only [embedOp, Matrix.conjTranspose_apply, Matrix.of_apply]
  split_ifs with h1 h2 h3
  · rfl
  · exfalso; exact h2 fun a ha => (h1 a ha).symm
  · exfalso; exact h1 fun a ha => (h3 a ha).symm
  · simp

lemma embedOp_mem_unitaryGroup {k n : ℕ} {M : Matrix (Qubits k) (Qubits k) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Qubits k) ℂ) (w : Fin k ↪ Fin n) :
    embedOp M w ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hM ⊢
  change embedOp M w * (embedOp M w).conjTranspose = 1
  rw [← embedOp_conjTranspose, ← embedOp_mul]
  change M * M.conjTranspose = 1 at hM
  rw [hM, embedOp_one]

def q1Equiv : Qubits 1 ≃ Bool where
  toFun b := b 0
  invFun b _ := b
  left_inv b := by ext i; fin_cases i; rfl
  right_inv _ := rfl

def q2Equiv : Qubits 2 ≃ Bool × Bool where
  toFun b := (b 0, b 1)
  invFun p := ![p.1, p.2]
  left_inv b := by ext i; fin_cases i <;> rfl
  right_inv p := by cases p; rfl

lemma embedOp1_apply {n : ℕ} (M : Matrix Bool Bool ℂ) (i : Fin n) (z y : Qubits n) :
    embedOp (M.submatrix q1Equiv q1Equiv) (wire1 i) z y =
      if ∀ a : Fin n, a ∉ Set.range (wire1 i) → z a = y a then M (z i) (y i) else 0 := rfl

lemma embedOp2_apply {n : ℕ} (M : Matrix (Bool × Bool) (Bool × Bool) ℂ) (i j : Fin n) (hij : i ≠ j)
    (z y : Qubits n) :
    embedOp (M.submatrix q2Equiv q2Equiv) (wire2 i j hij) z y =
      if ∀ a : Fin n, a ∉ Set.range (wire2 i j hij) → z a = y a then
        M (z i, z j) (y i, y j) else 0 := rfl

lemma submatrix_equiv_mul {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β) (A B : Matrix β β ℂ) :
    A.submatrix e e * B.submatrix e e = (A * B).submatrix e e := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

lemma submatrix_equiv_one {α β : Type} [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    (1 : Matrix β β ℂ).submatrix e e = 1 := by
  ext x y
  simp [Matrix.one_apply, e.apply_eq_iff_eq]

lemma submatrix_equiv_conjTranspose {α β : Type} (e : α ≃ β) (A : Matrix β β ℂ) :
    (A.submatrix e e).conjTranspose = A.conjTranspose.submatrix e e := rfl

lemma hadamard_conjTranspose : hadamard.conjTranspose = hadamard := by
  ext a b; cases a <;> cases b <;> simp [hadamard]

lemma pauliX_conjTranspose : pauliX.conjTranspose = pauliX := by
  ext a b; cases a <;> cases b <;> simp [pauliX]

lemma pauliX_mul_self : pauliX * pauliX = 1 := by
  ext a b; cases a <;> cases b <;> simp [pauliX, Matrix.mul_apply]

lemma phaseS_cube : phaseS * phaseS * phaseS = phaseS.conjTranspose := by
  ext a b; cases a <;> cases b <;> simp [phaseS, Matrix.mul_apply]

lemma phaseS_unitary : phaseS * phaseS.conjTranspose = 1 := by
  ext a b; cases a <;> cases b <;> simp [phaseS, Matrix.mul_apply]

lemma gateT_seven :
    gateT * gateT * gateT * gateT * gateT * gateT * gateT = gateT.conjTranspose := by
  ext a b
  cases a <;> cases b <;> simp [gateT, Matrix.mul_apply]
  rw [← Complex.exp_conj]
  simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat, ← Complex.exp_add]
  have h1 : Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 +
      Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 + Complex.I * ↑Real.pi / 4 +
      Complex.I * ↑Real.pi / 4 =
      -(Complex.I * ↑Real.pi / 4) + (1 : ℤ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]
  simp only [mul_one]
  congr 1; ring

lemma gateT_unitary : gateT * gateT.conjTranspose = 1 := by
  ext a b
  cases a <;> cases b <;> simp [gateT, Matrix.mul_apply]
  rw [← Complex.exp_conj, ← Complex.exp_add]
  convert Complex.exp_zero
  simp [map_div₀, map_mul, map_ofNat]; ring

lemma cnot_conjTranspose : cnot.conjTranspose = cnot := by
  ext p q
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> simp [cnot]

lemma cnot_mul_self : cnot * cnot = 1 := by
  ext p q
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;>
    simp [cnot, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]

lemma submatrix1_unitary {M : Matrix Bool Bool ℂ} (hM : M * M.conjTranspose = 1) :
    (Gate.ofMatrix1 M).mat * (Gate.ofMatrix1 M).mat.conjTranspose = 1 := by
  change M.submatrix q1Equiv q1Equiv * (M.submatrix q1Equiv q1Equiv).conjTranspose = 1
  rw [submatrix_equiv_conjTranspose, submatrix_equiv_mul, hM, submatrix_equiv_one]

lemma submatrix2_unitary {M : Matrix (Bool × Bool) (Bool × Bool) ℂ} (hM : M * M.conjTranspose = 1) :
    (Gate.ofMatrix2 M).mat * (Gate.ofMatrix2 M).mat.conjTranspose = 1 := by
  change M.submatrix q2Equiv q2Equiv * (M.submatrix q2Equiv q2Equiv).conjTranspose = 1
  rw [submatrix_equiv_conjTranspose, submatrix_equiv_mul, hM, submatrix_equiv_one]

lemma instr_mem_unitaryGroup {n : ℕ} (g : Instr n) :
    embedOp (instrApp g).gate.mat (instrApp g).wires ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  apply embedOp_mem_unitaryGroup
  rw [Matrix.mem_unitaryGroup_iff]
  change (instrApp g).gate.mat * (instrApp g).gate.mat.conjTranspose = 1
  cases g with
  | h i => exact submatrix1_unitary (by rw [hadamard_conjTranspose, hadamard_mul_self])
  | s i => exact submatrix1_unitary phaseS_unitary
  | t i => exact submatrix1_unitary gateT_unitary
  | x i => exact submatrix1_unitary (by rw [pauliX_conjTranspose, pauliX_mul_self])
  | cnot i j hij => exact submatrix2_unitary (by rw [cnot_conjTranspose, cnot_mul_self])

lemma circUnitary_mem_unitaryGroup {n : ℕ} (c : List (Instr n)) :
    circUnitary c ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  induction c with
  | nil =>
    simp only [circUnitary, Circuit.unitary, List.map_nil, List.reverse_nil, List.prod_nil]
    exact one_mem _
  | cons g c ih =>
    simp only [circUnitary, Circuit.unitary, List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one] at ih ⊢
    exact mul_mem ih (instr_mem_unitaryGroup g)
end SeedControlledH
end
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
namespace SortToolbox.Linear

@[simp]
lemma ket_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (ket i : EuclideanSpace ℂ ι) j = if i = j then 1 else 0 := by
  simp [ket, eq_comm]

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
end SortToolbox.Linear
end
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms QAlgorithms.Complexity
open scoped BigOperators Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace SortToolbox.Engine

lemma act_one {ι : Type*} [Fintype ι] (ψ : EuclideanSpace ℂ ι) :
    act (1 : Matrix ι ι ℂ) ψ = ψ := by
  apply WithLp.ofLp_injective
  funext y
  simp [act]

lemma act_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    act (A * B) ψ = act A (act B ψ) := by
  apply WithLp.ofLp_injective
  funext y
  simp [act, Matrix.mulVec_mulVec]

lemma circUnitary_nil {n : ℕ} : circUnitary ([] : List (Instr n)) = 1 := by
  simp [circUnitary, Circuit.unitary]

lemma circUnitary_cons {n : ℕ} (g : Instr n) (c : List (Instr n)) :
    circUnitary (g :: c) = circUnitary c * embedOp (instrApp g).gate.mat (instrApp g).wires := by
  simp [circUnitary, Circuit.unitary]

lemma circUnitary_append {n : ℕ} (c₁ c₂ : List (Instr n)) :
    circUnitary (c₁ ++ c₂) = circUnitary c₂ * circUnitary c₁ := by
  induction c₁ with
  | nil => simp [circUnitary_nil]
  | cons g gs ih =>
      rw [List.cons_append, circUnitary_cons, ih, circUnitary_cons, mul_assoc]
end SortToolbox.Engine
end
set_option autoImplicit false
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicFrequency GL2QFT.Circuits.CyclicClock QAlgorithms QAlgorithms.Complexity
open FrequencyMath SortToolbox.Linear
open scoped Matrix
namespace ClockGeometry

lemma norm_act {m : ℕ} (c : List (Instr m)) (v : EuclideanSpace ℂ (Qubits m)) : ‖act (circUnitary c) v‖=‖v‖ :=
  act_norm_of_mem_unitaryGroup (SeedControlledH.circUnitary_mem_unitaryGroup c) _

lemma act_diff {m : ℕ} (c : List (Instr m)) (v u : EuclideanSpace ℂ (Qubits m)) :
    ‖act (circUnitary c) v-act (circUnitary c) u‖=‖v-u‖ := by
  have hh : act (circUnitary c) (v-u)=act (circUnitary c) v-act (circUnitary c) u := by
    apply WithLp.ofLp_injective;simp [act,Matrix.mulVec_sub]
  rw [←hh,norm_act]
end ClockGeometry
end
set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicClock GL2QFT.Circuits.CyclicDyadic
open ShorAlgorithms.QFT QAlgorithms QAlgorithms.Complexity
namespace DyadicClock
def bit (n k : ℕ) : Fin 2 := if n.testBit k then 1 else 0
def digits {t : ℕ} (x : ZMod (order t)) : CyclicDyadic.Bits t := fun i => bit x.val i.val
lemma bit_val (n i : ℕ) : (bit n i).val=(if n.testBit i then 1 else 0) := by cases h : n.testBit i <;> simp [bit,h]
lemma sum_bits (n t : ℕ) : ∑ i∈Finset.range t,2^i*(bit n i).val=n%2^t := by
  induction t with
  | zero => simp [Nat.mod_one]
  | succ t ih =>
    rw [Finset.sum_range_succ,ih,pow_succ,Nat.mod_mul,bit_val,Nat.testBit_eq_decide_div_mod_eq]
    simp only [decide_eq_true_eq];split <;> rename_i h
    · rw [h]
    · rw [show n/2^t%2=0 by omega]
lemma bits_digits {t : ℕ} (j : ZMod (order t)) : bitsVal (digits j)=j.val := by
  change (∑ i : Fin t,2^i.val*(bit j.val i.val).val)=_
  rw [Fin.sum_univ_eq_sum_range (fun i => 2^i*(bit j.val i).val) t, sum_bits,Nat.mod_eq_of_lt (show j.val<2^t from ZMod.val_lt j)]
lemma label_digits {t : ℕ} (j : ZMod (order t)) : label (digits j)=j := by simp [label,bits_digits]
lemma bij (t : ℕ) : Function.Bijective (@label t) := by
  apply (Fintype.bijective_iff_surjective_and_card _).2
  refine ⟨fun j => ⟨digits j,label_digits j⟩,?_⟩
  rw [ZMod.card];simp [CyclicDyadic.Bits,order]
lemma digits_label {t : ℕ} (b : CyclicDyadic.Bits t) : digits (label b)=b := (bij t).1 (label_digits _)
lemma label_val {t : ℕ} (b : CyclicDyadic.Bits t) : (label b).val=bitsVal b := by rw [←bits_digits (label b),digits_label]
def equiv (t : ℕ) : CyclicDyadic.Bits t ≃ ZMod (order t) := ⟨label,digits,digits_label,label_digits⟩
def rev (t : ℕ) : CyclicDyadic.Bits t ≃ CyclicDyadic.Bits t := ⟨bitRev,bitRev,fun b => by funext i;simp [bitRev],fun b => by funext i;simp [bitRev]⟩
def revLabel (t : ℕ) := (rev t).trans (equiv t)

end DyadicClock
end
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicClock GL2QFT.Circuits.CyclicDyadic QAlgorithms
open QAlgorithms.Complexity (Instr)
open ShorAlgorithms.QFT SortToolbox.Linear ClockGeometry DyadicClock
namespace DyadicSim
lemma sum_kernel {t : ℕ} {ι : Type} [Fintype ι] (ψ : Bits t → ℂ) (index : ι → Bits t) (m : ι → ℂ) :
    (∑ b : Bits t,ψ b * (∑ i : ι,basisState b (index i)*m i))=∑ i : ι,ψ (index i)*m i := by
  simp only [Finset.mul_sum];rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _
  simp [basisState,ite_mul,mul_ite]
lemma linear_gate {t : ℕ} (g : Gate t) (ψ : Bits t → ℂ) (v : Bits t) :
    (∑ b : Bits t,ψ b*applyGate g (basisState b) v)=applyGate g ψ v := by
  cases g with
  | R j => exact sum_kernel ψ (fun u => Function.update v j u) (fun u => Rmat u (v j))
  | S j k =>
    simp only [applyGate,applyTwoBit,←Fintype.sum_prod_type]
    simpa only [Fintype.sum_prod_type] using sum_kernel ψ (fun p : Fin 2×Fin 2 => Function.update (Function.update v j p.1) k p.2) (fun p => Smat (k.val-j.val) p (v j,v k))
lemma plane_linear {t : ℕ} (w N : ℕ) (a z : ZMod N) (g : Gate t) (ψ : Bits t → ℂ) :
    plane w t N a z (applyGate g ψ)=∑ b : Bits t,star (ψ b) • plane w t N a z (applyGate g (basisState b)) := by
  simp only [plane,Finset.smul_sum,smul_smul];rw [Finset.sum_comm]
  apply Finset.sum_congr rfl;intro y _
  rw [←Finset.sum_smul,←linear_gate g ψ y,star_sum]
  congr 1;apply Finset.sum_congr rfl;intro b _;rw [star_mul,mul_comm]
lemma plane_basis {t : ℕ} (w N : ℕ) (a z : ZMod N) (b : Bits t) : plane w t N a z (basisState b)=ket (frame w t N a z b) := by
  simp [plane,basisState,apply_ite,ite_smul]
lemma R_le (u v : Fin 2) : ‖Rmat u v‖≤1 := by
  have h : (Real.sqrt 2)⁻¹≤1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num))
  fin_cases u <;> fin_cases v <;> simpa [Rmat,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)] using h
lemma S_le (d : ℕ) (u v : Fin 2×Fin 2) : ‖Smat d u v‖≤1 := by
  by_cases h : u=v
  · subst v;rw [Smat,Matrix.diagonal_apply_eq];split_ifs
    · have e (x : ℝ) : ‖Complex.exp ((x:ℂ)*Complex.I)‖=1 := by simp [Complex.norm_exp]
      exact (e _).le
    · simp
  · simp [Smat,Matrix.diagonal_apply,h]
lemma grow {t : ℕ} (g : Gate t) (ψ : Bits t → ℂ) (B : ℝ) (hB : 0≤ B) (h : ∀ b,‖ψ b‖≤ B) (y : Bits t) :
    ‖applyGate g ψ y‖≤4*B := by
  have bound {ι : Type} [Fintype ι] (u : ι → Bits t) (m : ι → ℂ) (hm : ∀ i,‖m i‖≤1) :
      ‖∑ i : ι,ψ (u i)*m i‖≤ Fintype.card ι*B := by
    apply (norm_sum_le _ _).trans
    calc _≤∑ _ : ι,B := by
           apply Finset.sum_le_sum;intro i _;rw [norm_mul];exact (mul_le_mul (h _) (hm _) (norm_nonneg _) hB).trans_eq (mul_one _)
         _=_ := by simp
  cases g with
  | R j =>
    have hh := bound (fun u => Function.update y j u) (fun u => Rmat u (y j)) (fun u => R_le _ _)
    apply hh.trans;simp only [Fintype.card_fin,Nat.cast_ofNat];linarith
  | S j k =>
    simp only [applyGate,applyTwoBit,←Fintype.sum_prod_type]
    have hh := bound (fun p : Fin 2×Fin 2 => Function.update (Function.update y j p.1) k p.2) (fun p => Smat (k.val-j.val) p (y j,y k)) (fun p => S_le _ _ _)
    simpa only [Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_fin,show (2:ℕ)*2=4 by decide,Nat.cast_ofNat] using hh
lemma run_append {t : ℕ} (l : List (Gate t)) (g : Gate t) (ψ : Bits t → ℂ) :
    runCircuit (l++[g]) ψ=applyGate g (runCircuit l ψ) := by simp [runCircuit,List.foldl_append]
lemma height {t : ℕ} (l : List (Gate t)) (b y : Bits t) : ‖runCircuit l (basisState b) y‖≤(4:ℝ)^l.length := by
  induction l using List.reverseRecOn generalizing y with
  | nil => simp [runCircuit,basisState];split_ifs <;> simp
  | append_singleton l g ih =>
    rw [run_append];apply (grow _ _ _ (by positivity) ih _).trans
    simp [pow_succ,mul_comm]
lemma one_step {t : ℕ} (w N : ℕ) (a z : ZMod N) (g : Gate t) (c : List (Instr (host w t))) (ε B : ℝ)
    (hc : ∀ b : Bits t,‖act (circUnitary c) (ket (frame w t N a z b))-plane w t N a z (applyGate g (basisState b))‖≤ε)
    (ψ : Bits t → ℂ) (hB : 0≤ B) (h : ∀ b,‖ψ b‖≤ B) :
    ‖act (circUnitary c) (plane w t N a z ψ)-plane w t N a z (applyGate g ψ)‖≤(2:ℝ)^t*(B*ε) := by
  rw [plane_linear]
  unfold plane;rw [act_sum];simp only [act_smul];rw [←Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc _≤∑ _ : Bits t,B*ε := by
         apply Finset.sum_le_sum;intro b _;rw [←smul_sub,norm_smul,norm_star]
         exact mul_le_mul (h _) (hc b) (norm_nonneg _) hB
       _=_ := by simp [Bits]
lemma empty {m : ℕ} (v : EuclideanSpace ℂ (Qubits m)) : ‖act (circUnitary []) v-v‖=0 := by rw [SortToolbox.Engine.circUnitary_nil];simp [act]
lemma iterate {t : ℕ} (w N : ℕ) (a z : ZMod N) (c : Gate t → List (Instr (host w t)))
    (ε : ℝ) (hε : 0≤ε) (hc : ∀ g,valid g → ∀ b : Bits t,
      ‖act (circUnitary (c g)) (ket (frame w t N a z b))-plane w t N a z (applyGate g (basisState b))‖≤ε)
    (l : List (Gate t)) (hv : ∀ g∈l,valid g) (b : Bits t) :
    ‖act (circUnitary (l.flatMap c)) (ket (frame w t N a z b))-plane w t N a z (runCircuit l (basisState b))‖≤
      l.length*((2:ℝ)^t*((4:ℝ)^l.length*ε)) := by
  induction l using List.reverseRecOn with
  | nil => simp only [List.flatMap_nil,runCircuit,List.foldl_nil,plane_basis,empty,List.length_nil,Nat.cast_zero,zero_mul,le_rfl]
  | append_singleton l g ih =>
    have h := ih (fun g hg => hv g (List.mem_append_left _ hg))
    have h' := one_step w N a z g (c g) ε ((4:ℝ)^l.length)
      (hc g (hv g (by simp))) _ (by positivity) (height l b)
    rw [List.flatMap_append,List.flatMap_singleton,SortToolbox.Engine.circUnitary_append,SortToolbox.Engine.act_mul,run_append]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (act (circUnitary (c g)) (plane w t N a z (runCircuit l (basisState b)))) _).trans
    rw [act_diff];apply (add_le_add h h').trans
    simp only [List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one,pow_succ]
    have hp : 0≤(l.length:ℝ) := by positivity
    have hp' : 0≤(2:ℝ)^t*((4:ℝ)^l.length*ε) := by positivity
    nlinarith [mul_nonneg hp hp']
end DyadicSim
end

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicClock GL2QFT.Circuits.CyclicDyadic QAlgorithms ShorAlgorithms.QFT
open QAlgorithms.Complexity (Instr)
open DyadicClock DyadicSim SortToolbox.Linear ClockGeometry
open scoped Matrix
namespace DyadicResult
lemma legal (t : ℕ) : ∀ g∈qftGates t,valid g := by
  intro g h;obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp h
  rcases List.mem_append.mp hj with h|h
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h;change j<k;exact of_decide_eq_true (List.mem_filter.mp hk).2
  · rw [List.mem_singleton] at h;subst g;trivial
lemma gates_size (t : ℕ) : (qftGates t).length≤(t+1)^2 := by
  let f := fun j : Fin t => (((List.finRange t).reverse.filter (fun k => decide (j< k))).map (fun k => Gate.S j k))++[Gate.R j]
  have hj (j : Fin t) : (f j).length≤ t+1 := by
    have h := List.length_filter_le (p:=fun k : Fin t => decide (j< k)) (l:=(List.finRange t).reverse)
    simpa [f] using Nat.add_le_add_right h 1
  have HH (ls : List (Fin t)) : (ls.flatMap f).length≤ ls.length*(t+1) := by
    induction ls with
    | nil => simp
    | cons x xs ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,one_mul];have := hj x;omega
  have h := HH (List.finRange t).reverse
  change (qftGates t).length≤_ at h
  simp only [List.length_reverse,List.length_finRange] at h
  exact h.trans (by nlinarith)
lemma budget (w t L : ℕ) (hL : L≤(t+1)^2) :
    (L:ℝ)*((2:ℝ)^t*(4^L*((1/2:ℝ)^accuracy w t)))≤1/(16*(2:ℝ)^w*(order t:ℝ)^2) := by
  have h1 : L≤2^L := (Nat.lt_two_pow_self).le
  have hL' : (L:ℝ)≤(2:ℝ)^L := by exact_mod_cast h1
  have he : L+t+2*L+4+w+2*t≤ accuracy w t := by dsimp [accuracy];nlinarith [Nat.zero_le (w*t),Nat.zero_le (w*w),Nat.zero_le w,Nat.zero_le t]
  have hp : (2:ℝ)^(L+t+2*L+4+w+2*t)≤(2:ℝ)^accuracy w t := pow_le_pow_right₀ (by norm_num) he
  apply (mul_le_mul_of_nonneg_right hL' (by positivity)).trans
  rw [one_div_pow];simp only [order,Nat.cast_pow,Nat.cast_ofNat]
  rw [show (4:ℝ)^L=(2:ℝ)^(2*L) by rw [pow_mul];norm_num,show (16:ℝ)=(2:ℝ)^4 by norm_num,
    show ((2:ℝ)^t)^2=(2:ℝ)^(2*t) by rw [Nat.mul_comm,pow_mul]]
  field_simp
  simpa only [pow_add,mul_assoc,mul_left_comm,mul_comm] using hp
lemma swapped_result (w t N : ℕ) [NeZero N] (a z : ZMod N) (j : ZMod (order t)) (r : List (Instr (host w t)))
    (hr : ∀ b : Bits t,act (circUnitary r) (ket (frame w t N a z b))=ket (frame w t N a z (bitRev b))) :
    act (circUnitary r) (plane w t N a z (runCircuit (qftGates t) (basisState (digits j))))=
      ∑ y : ZMod (order t),star (qftModMat (order t) j y) • ket (word w t N a z y) := by
  rw [qft_circuit_eq];simp only [plane,act_sum,act_smul,hr,bits_digits]
  refine Fintype.sum_equiv (revLabel t) _ _ ?_
  intro b;change _=star (qftModMat (order t) j (label (bitRev b))) • ket (frame w t N a z (bitRev b))
  have hf := FrequencyMath.fourier_eq (label (bitRev b)) j
  rw [label_val] at hf
  rw [hf];congr 2
  simp only [FieldData.isqrt,CyclicPhase.phase,order,Nat.cast_pow,Nat.cast_ofNat]
  push_cast;congr 2 <;> ring
theorem result : ∃ d d' : Layers,printed d ∧ printed d' ∧
    ∀ w t N [NeZero N],N≤2^w → circUnitary (d' w t N)=(circUnitary (d w t N))ᴴ ∧
      ∀ a z : ZMod N,∀ j : ZMod (order t),
        ‖act (circUnitary (d w t N)) (ket (word w t N a z j))-
          ∑ y : ZMod (order t),star (qftModMat (order t) j y) • ket (word w t N a z y)‖≤
          1/(16*(2:ℝ)^w*(order t:ℝ)^2) := by
  obtain ⟨c,r,g,pc,pg,h⟩ := cyclicDyadic_gate_synthesis
  refine ⟨layout c r,g,pc,pg,?_⟩
  intro w t N _ hn
  obtain ⟨hG,hR,hC⟩ := h w t N hn
  refine ⟨hG,?_⟩;intro a z j
  have H := iterate w N a z (c w t N) _ (by positivity) (fun g hg => hC g hg a z) (qftGates t) (legal t) (digits j)
  rw [show frame w t N a z (digits j)=word w t N a z j by simp [frame,label_digits]] at H
  rw [←swapped_result w t N a z j (r w t N) (hR a z)]
  simp only [layout,SortToolbox.Engine.circUnitary_append,SortToolbox.Engine.act_mul,act_diff]
  exact H.trans (budget w t _ (gates_size t))
end DyadicResult
end


open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.CyclicClock QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- Inverse Fourier transform confined to the dyadic clock, with explicit clean-input error. -/
theorem solution : ∃ d d' : Layers,printed d ∧ printed d' ∧
    ∀ w t N [NeZero N],N≤2^w → circUnitary (d' w t N)=(circUnitary (d w t N))ᴴ ∧
      ∀ a z : ZMod N,∀ j : ZMod (order t),
        ‖act (circUnitary (d w t N)) (ket (word w t N a z j))-
          ∑ y : ZMod (order t),star (qftModMat (order t) j y) • ket (word w t N a z y)‖≤
          1/(16*(2:ℝ)^w*(order t:ℝ)^2) := DyadicResult.result
