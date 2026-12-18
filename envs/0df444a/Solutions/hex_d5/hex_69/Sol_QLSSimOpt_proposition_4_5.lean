-- Prove2me | solution 1 for QLSSimOpt.proposition_4_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:38:37.822536+00:00
-- url     : https://prove2.me/submissions/6c8d670b-adda-48e2-971d-84e0dac8717d

import Mathlib
import Definitions.hex_d8.hex_c1.Def_QLSSimOpt_QueryModel
import Definitions.hex_b7.hex_6f.Def_QLSSimOpt_Transducer

set_option autoImplicit false

open QAlgorithms Matrix
open scoped ComplexConjugate

open QLSSimOpt

namespace P45

/-! ### Monomial matrices on qubit registers -/

/-- `M x x' = φ x'` if `x = f x'`, else `0`. -/
noncomputable def monoM {N : ℕ} (f : Qubits N → Qubits N) (φ : Qubits N → ℂ) :
    Matrix (Qubits N) (Qubits N) ℂ :=
  Matrix.of fun x x' => if x = f x' then φ x' else 0

theorem monoM_mul {N : ℕ} (f g : Qubits N → Qubits N) (φ ψ : Qubits N → ℂ) :
    monoM f φ * monoM g ψ = monoM (f ∘ g) (fun x' => φ (g x') * ψ x') := by
  ext x x'
  simp only [monoM, Matrix.mul_apply, Matrix.of_apply, Function.comp]
  rw [Finset.sum_eq_single (g x')]
  · by_cases h : x = f (g x') <;> simp [h]
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem monoM_unitary {N : ℕ} (f : Qubits N → Qubits N) (hf : Function.Injective f)
    (φ : Qubits N → ℂ) (hφ : ∀ x, star (φ x) * φ x = 1) :
    monoM f φ ∈ Matrix.unitaryGroup (Qubits N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext x x'
  simp only [Matrix.mul_apply, Matrix.star_apply, monoM, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (f x')]
  · by_cases h : x = x'
    · subst h; simpa using hφ x
    · have : f x' ≠ f x := fun e => h (hf e).symm
      simp [this, h]
  · intro z _ hz; simp [hz]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem sum_qubits1 (F : Qubits 1 → ℂ) :
    ∑ z, F z = F (fun _ => false) + F (fun _ => true) := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp]
  rw [Fintype.sum_bool, add_comm]
  rfl

theorem qubits1_eq (x : Qubits 1) : x = fun _ => x 0 := by
  funext i; rw [Subsingleton.elim i 0]

/-! ### Elementary gate matrices -/

noncomputable def Xm : Matrix (Qubits 1) (Qubits 1) ℂ :=
  monoM (fun z => fun _ => !(z 0)) (fun _ => 1)

noncomputable def Zm : Matrix (Qubits 1) (Qubits 1) ℂ :=
  monoM id (fun z => if z 0 then -1 else 1)

noncomputable def CNOTm : Matrix (Qubits 2) (Qubits 2) ℂ :=
  monoM (fun z => ![z 0, xor (z 1) (z 0)]) (fun _ => 1)

noncomputable def CSm : Matrix (Qubits 2) (Qubits 2) ℂ :=
  monoM id (fun z => if z 0 && z 1 then Complex.I else 1)

noncomputable def CSdm : Matrix (Qubits 2) (Qubits 2) ℂ :=
  monoM id (fun z => if z 0 && z 1 then -Complex.I else 1)

noncomputable def hc : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

theorem hc_mul_hc : hc * hc = 1 / 2 := by
  unfold hc
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast; ring

theorem star_hc : star hc = hc := by
  unfold hc; exact Complex.conj_ofReal _

noncomputable def Hm : Matrix (Qubits 1) (Qubits 1) ℂ :=
  Matrix.of fun z z' => if z 0 && z' 0 then -hc else hc

theorem Xm_unitary : Xm ∈ Matrix.unitaryGroup (Qubits 1) ℂ := by
  apply monoM_unitary
  · intro z w h
    have h0 := congrFun h 0
    simp only [Bool.not_inj_iff] at h0
    rw [qubits1_eq z, qubits1_eq w, h0]
  · intro x; simp

theorem Zm_unitary : Zm ∈ Matrix.unitaryGroup (Qubits 1) ℂ := by
  apply monoM_unitary _ (fun _ _ h => h)
  intro x; by_cases h : x 0 <;> simp [h]

theorem CNOTm_unitary : CNOTm ∈ Matrix.unitaryGroup (Qubits 2) ℂ := by
  apply monoM_unitary
  · intro z w h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    funext i
    fin_cases i
    · exact h0
    · simp only [Fin.mk_one]
      rw [h0] at h1
      cases hz : z 1 <;> cases hw : w 1 <;> cases hz0 : w 0 <;> simp_all
  · intro x; simp

theorem CSm_unitary : CSm ∈ Matrix.unitaryGroup (Qubits 2) ℂ := by
  apply monoM_unitary _ (fun _ _ h => h)
  intro x; by_cases h : (x 0 && x 1) = true <;> simp [h, Complex.conj_I]

theorem CSdm_unitary : CSdm ∈ Matrix.unitaryGroup (Qubits 2) ℂ := by
  apply monoM_unitary _ (fun _ _ h => h)
  intro x; by_cases h : (x 0 && x 1) = true <;> simp [h, Complex.conj_I]

theorem Hm_unitary : Hm ∈ Matrix.unitaryGroup (Qubits 1) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext x x'
  simp only [Matrix.mul_apply, Matrix.star_apply, Hm, Matrix.of_apply, Matrix.one_apply]
  rw [sum_qubits1]
  rw [qubits1_eq x, qubits1_eq x']
  have h2 : hc * hc = 1 / 2 := hc_mul_hc
  cases x 0 <;> cases x' 0 <;>
    simp [star_hc, h2, funext_iff] <;> ring_nf

/-! ### Lifting gates to wires -/

theorem applyOn_monoM {N k : ℕ} (w : Fin k ↪ Fin N) (f : Qubits k → Qubits k)
    (φ : Qubits k → ℂ) :
    applyOn w (monoM f φ) =
      monoM (fun x' => Function.extend w (f (x' ∘ w)) x') (fun x' => φ (x' ∘ w)) := by
  ext x x'
  simp only [applyOn, monoM, Matrix.of_apply]
  have key : ((∀ i, i ∉ Set.range w → x i = x' i) ∧ x ∘ w = f (x' ∘ w)) ↔
      x = Function.extend w (f (x' ∘ w)) x' := by
    constructor
    · rintro ⟨h1, h2⟩
      funext i
      by_cases hi : i ∈ Set.range w
      · obtain ⟨j, rfl⟩ := hi
        rw [w.injective.extend_apply]
        exact congrFun h2 j
      · rw [Function.extend_apply' _ _ _ (by simpa [Set.mem_range] using hi)]
        exact h1 i hi
    · rintro rfl
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [Function.extend_apply' _ _ _ (by simpa [Set.mem_range] using hi)]
      · funext j; simp [Function.comp, w.injective.extend_apply]
  by_cases h1 : ∀ i, i ∉ Set.range w → x i = x' i
  · by_cases h2 : x ∘ w = f (x' ∘ w)
    · rw [if_pos h1, if_pos h2, if_pos (key.mp ⟨h1, h2⟩)]
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (key.mpr h).2)]
  · rw [if_neg h1, if_neg (fun h => h1 (key.mpr h).1)]

def wire1 {N : ℕ} (t : Fin N) : Fin 1 ↪ Fin N := ⟨fun _ => t, fun i j _ => Subsingleton.elim i j⟩

def wire2 {N : ℕ} (a b : Fin N) (h : a ≠ b) : Fin 2 ↪ Fin N :=
  ⟨![a, b], by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (by simpa using hij) h
    · exact absurd (by simpa using hij.symm) h
    · rfl⟩

theorem extend_wire1 {N : ℕ} (t : Fin N) (g : Qubits 1) (x : Qubits N) :
    Function.extend (wire1 t) g x = Function.update x t (g 0) := by
  funext i
  by_cases hi : i = t
  · subst hi
    have := (wire1 i).injective.extend_apply g x 0
    rw [Function.update_self]
    exact this
  · rw [Function.extend_apply', Function.update_of_ne hi]
    rintro ⟨j, hj⟩; exact hi hj.symm

theorem extend_wire2 {N : ℕ} (a b : Fin N) (h : a ≠ b) (g : Qubits 2) (x : Qubits N) :
    Function.extend (wire2 a b h) g x =
      Function.update (Function.update x a (g 0)) b (g 1) := by
  funext i
  by_cases hb : i = b
  · subst hb
    have := (wire2 a i h).injective.extend_apply g x 1
    rw [Function.update_self]
    exact this
  · rw [Function.update_of_ne hb]
    by_cases ha : i = a
    · subst ha
      have := (wire2 i b h).injective.extend_apply g x 0
      rw [Function.update_self]
      exact this
    · rw [Function.update_of_ne ha, Function.extend_apply']
      rintro ⟨j, hj⟩
      fin_cases j
      · exact ha hj.symm
      · exact hb hj.symm

variable {Ω : Type} {arity : Ω → ℕ}

noncomputable def gX {N : ℕ} (t : Fin N) : Instr Ω arity N :=
  .gate 1 (Or.inl rfl) (wire1 t) Xm Xm_unitary

noncomputable def gZ {N : ℕ} (t : Fin N) : Instr Ω arity N :=
  .gate 1 (Or.inl rfl) (wire1 t) Zm Zm_unitary

noncomputable def gH {N : ℕ} (t : Fin N) : Instr Ω arity N :=
  .gate 1 (Or.inl rfl) (wire1 t) Hm Hm_unitary

noncomputable def g2 {N : ℕ} (a b : Fin N) (V : Matrix (Qubits 2) (Qubits 2) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Qubits 2) ℂ) : Instr Ω arity N :=
  if h : a = b then .gate 1 (Or.inl rfl) (wire1 a) 1 (one_mem _)
  else .gate 2 (Or.inr rfl) (wire2 a b h) V hV

def flipF {N : ℕ} (t : Fin N) (x : Qubits N) : Qubits N := Function.update x t (!(x t))

def cnotF {N : ℕ} (a b : Fin N) (x : Qubits N) : Qubits N :=
  Function.update x b (xor (x b) (x a))

section mats
variable {N : ℕ} (orc : (o : Ω) → Matrix (Qubits (arity o)) (Qubits (arity o)) ℂ)

theorem gX_mat (t : Fin N) :
    (gX t : Instr Ω arity N).mat orc = monoM (flipF t) (fun _ => 1) := by
  show applyOn (wire1 t) Xm = _
  rw [Xm, applyOn_monoM]
  congr 1
  funext x'
  rw [extend_wire1]
  rfl

theorem gZ_mat (t : Fin N) :
    (gZ t : Instr Ω arity N).mat orc = monoM id (fun x => if x t then -1 else 1) := by
  show applyOn (wire1 t) Zm = _
  rw [Zm, applyOn_monoM]
  congr 1
  funext x'
  rw [extend_wire1]
  exact Function.update_eq_self t x'

theorem gH_mat (t : Fin N) :
    (gH t : Instr Ω arity N).mat orc =
      Matrix.of fun x z => if (∀ i, i ≠ t → x i = z i) then
        (if x t && z t then -hc else hc) else 0 := by
  show applyOn (wire1 t) Hm = _
  ext x z
  simp only [applyOn, Hm, Matrix.of_apply]
  have hc' : (∀ i, i ∉ Set.range (wire1 t) → x i = z i) ↔ (∀ i, i ≠ t → x i = z i) := by
    constructor
    · intro h i hi; exact h i (by rintro ⟨j, hj⟩; exact hi hj.symm)
    · intro h i hi; exact h i (fun e => hi ⟨0, e.symm⟩)
  by_cases h : ∀ i, i ≠ t → x i = z i
  · rw [if_pos (hc'.mpr h), if_pos h]; rfl
  · rw [if_neg (fun h' => h (hc'.mp h')), if_neg h]

theorem g2_mat (a b : Fin N) (h : a ≠ b) (V : Matrix (Qubits 2) (Qubits 2) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Qubits 2) ℂ) :
    (g2 a b V hV : Instr Ω arity N).mat orc = applyOn (wire2 a b h) V := by
  unfold g2; rw [dif_neg h]; rfl

theorem gCNOT_mat (a b : Fin N) (h : a ≠ b) :
    (g2 a b CNOTm CNOTm_unitary : Instr Ω arity N).mat orc =
      monoM (cnotF a b) (fun _ => 1) := by
  rw [g2_mat orc a b h, CNOTm, applyOn_monoM]
  congr 1
  funext x'
  rw [extend_wire2]
  simp only [Function.comp, cnotF, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (wire2 a b h) 0 = a from rfl, show (wire2 a b h) 1 = b from rfl,
    Function.update_eq_self]

theorem gCS_mat (a b : Fin N) (h : a ≠ b) :
    (g2 a b CSm CSm_unitary : Instr Ω arity N).mat orc =
      monoM id (fun x => if x a && x b then Complex.I else 1) := by
  rw [g2_mat orc a b h, CSm, applyOn_monoM]
  congr 1
  funext x'
  rw [extend_wire2]
  simp only [id, Function.comp]
  rw [show (wire2 a b h) 0 = a from rfl, show (wire2 a b h) 1 = b from rfl,
    Function.update_eq_self, Function.update_eq_self]

theorem gCSd_mat (a b : Fin N) (h : a ≠ b) :
    (g2 a b CSdm CSdm_unitary : Instr Ω arity N).mat orc =
      monoM id (fun x => if x a && x b then -Complex.I else 1) := by
  rw [g2_mat orc a b h, CSdm, applyOn_monoM]
  congr 1
  funext x'
  rw [extend_wire2]
  simp only [id, Function.comp]
  rw [show (wire2 a b h) 0 = a from rfl, show (wire2 a b h) 1 = b from rfl,
    Function.update_eq_self, Function.update_eq_self]

end mats

/-! ### Circuits as lists -/

section lists
variable [DecidableEq Ω] {N : ℕ}
  (orc : (o : Ω) → Matrix (Qubits (arity o)) (Qubits (arity o)) ℂ)

theorem ocmat_append (l1 l2 : OracleCircuit Ω arity N) :
    OracleCircuit.mat (l1 ++ l2) orc = OracleCircuit.mat l2 orc * OracleCircuit.mat l1 orc := by
  simp [OracleCircuit.mat, List.reverse_append, List.prod_append]

theorem ocmat_cons (i : Instr Ω arity N) (l : OracleCircuit Ω arity N) :
    OracleCircuit.mat (i :: l) orc = OracleCircuit.mat l orc * i.mat orc := by
  simp [OracleCircuit.mat, List.reverse_cons, List.prod_append]

theorem ocmat_nil : OracleCircuit.mat ([] : OracleCircuit Ω arity N) orc = 1 := by
  simp [OracleCircuit.mat]

theorem ocgates_append (l1 l2 : OracleCircuit Ω arity N) :
    OracleCircuit.gates (l1 ++ l2) = OracleCircuit.gates l1 + OracleCircuit.gates l2 := by
  simp [OracleCircuit.gates]

theorem ocqueries_append (l1 l2 : OracleCircuit Ω arity N) (o : Ω) :
    OracleCircuit.queries (l1 ++ l2) o =
      OracleCircuit.queries l1 o + OracleCircuit.queries l2 o := by
  simp [OracleCircuit.queries]

end lists

/-! ### The Hadamard sandwich and the Toffoli gate -/

theorem mul_monoM_id {N : ℕ} (M : Matrix (Qubits N) (Qubits N) ℂ) (φ : Qubits N → ℂ) :
    M * monoM id φ = Matrix.of fun x z => M x z * φ z := by
  ext x z
  simp only [Matrix.mul_apply, monoM, Matrix.of_apply, id]
  rw [Finset.sum_eq_single z]
  · simp
  · intro y _ hy; simp [hy]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem hc_sq : hc ^ 2 = 1 / 2 := by rw [sq, hc_mul_hc]

theorem hsand_arith (p q gg : Bool) :
    (if p && false then -hc else hc) * (if gg && false then (-1 : ℂ) else 1) *
        (if false && q then -hc else hc) +
      (if p && true then -hc else hc) * (if gg && true then (-1 : ℂ) else 1) *
        (if true && q then -hc else hc) =
      if p = xor q gg then 1 else 0 := by
  cases p <;> cases q <;> cases gg <;> simp <;> ring_nf <;> simp [hc_sq] <;> norm_num

theorem hsand {N : ℕ} (t : Fin N) (g : Qubits N → Bool)
    (hg : ∀ x v, g (Function.update x t v) = g x) :
    (Matrix.of fun x z => if (∀ i, i ≠ t → x i = z i) then
        (if x t && z t then -hc else hc) else 0 : Matrix (Qubits N) (Qubits N) ℂ) *
      monoM id (fun x => if g x && x t then -1 else 1) *
      (Matrix.of fun x z => if (∀ i, i ≠ t → x i = z i) then
        (if x t && z t then -hc else hc) else 0) =
      monoM (fun x => Function.update x t (xor (x t) (g x))) (fun _ => 1) := by
  rw [mul_monoM_id]
  ext x x'
  simp only [Matrix.mul_apply, Matrix.of_apply, monoM]
  have hne : Function.update x t false ≠ Function.update x t true := by
    intro h; have := congrFun h t; simp at this
  rw [Finset.sum_eq_add (Function.update x t false) (Function.update x t true) hne]
  rotate_left
  · intro c _ hc2
    have : ¬ (∀ i, i ≠ t → x i = c i) := by
      intro h
      cases hct : c t
      · apply hc2.1; funext i; by_cases hi : i = t
        · subst hi; simp [hct]
        · rw [Function.update_of_ne hi]; exact (h i hi).symm
      · apply hc2.2; funext i; by_cases hi : i = t
        · subst hi; simp [hct]
        · rw [Function.update_of_ne hi]; exact (h i hi).symm
    rw [if_neg this]; simp
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h
  have agx : ∀ b, ∀ i, i ≠ t → x i = Function.update x t b i := fun b i hi => by
    rw [Function.update_of_ne hi]
  have hagr : ∀ b, (∀ i, i ≠ t → Function.update x t b i = x' i) ↔
      (∀ i, i ≠ t → x i = x' i) := by
    intro b; constructor
    · intro h i hi; rw [← h i hi, Function.update_of_ne hi]
    · intro h i hi; rw [Function.update_of_ne hi]; exact h i hi
  rw [if_pos (agx false), if_pos (agx true)]
  simp only [Function.update_self, hg]
  by_cases hxx : ∀ i, i ≠ t → x i = x' i
  · rw [if_pos ((hagr false).mpr hxx), if_pos ((hagr true).mpr hxx)]
    have hgx : g x' = g x := by
      have : x = Function.update x' t (x t) := by
        funext i; by_cases hi : i = t
        · subst hi; simp
        · rw [Function.update_of_ne hi]; exact hxx i hi
      rw [this, hg]
    have hxeq : (x = Function.update x' t (xor (x' t) (g x'))) ↔ x t = xor (x' t) (g x') := by
      constructor
      · intro h; rw [h]; simp
      · intro h; funext i; by_cases hi : i = t
        · subst hi; simp [h]
        · rw [Function.update_of_ne hi]; exact hxx i hi
    rw [hgx] at hxeq ⊢
    rw [hsand_arith]
    by_cases hx1 : x t = xor (x' t) (g x)
    · rw [if_pos (hxeq.mpr hx1), if_pos hx1]
    · rw [if_neg (fun h => hx1 (hxeq.mp h)), if_neg hx1]
  · rw [if_neg (fun h => hxx ((hagr false).mp h)), if_neg (fun h => hxx ((hagr true).mp h))]
    have : ¬ x = Function.update x' t (xor (x' t) (g x')) := by
      intro h; apply hxx; intro i hi; rw [h, Function.update_of_ne hi]
    rw [if_neg this]; simp

theorem cnotF_invol {N : ℕ} (a b : Fin N) (hab : a ≠ b) (x : Qubits N) :
    cnotF a b (cnotF a b x) = x := by
  unfold cnotF
  funext i
  by_cases hi : i = b
  · subst hi
    simp only [Function.update_self, Function.update_of_ne hab]
    cases x i <;> cases x a <;> rfl
  · simp only [Function.update_of_ne hi]

theorem ccz_mat {N : ℕ} (a b t : Fin N) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    monoM id (fun x => if x a && x t then Complex.I else 1) *
      (monoM id (fun x => if x b && x t then Complex.I else 1) *
        (monoM (cnotF a b) (fun _ => 1) *
          (monoM id (fun x => if x b && x t then -Complex.I else 1) *
            monoM (cnotF a b) (fun _ => 1)))) =
      monoM id (fun x => if (x a && x b) && x t then -1 else 1) := by
  simp only [monoM_mul]
  congr 1
  · funext x; simp only [Function.comp, id]; exact cnotF_invol a b hab x
  · funext x
    simp only [Function.comp, id, cnotF_invol a b hab]
    simp only [cnotF, Function.update_self, Function.update_of_ne hab,
      Function.update_of_ne hbt.symm]
    cases x a <;> cases x b <;> cases x t <;> simp <;> ring_nf <;> simp [Complex.I_sq]

noncomputable def toffL {N : ℕ} (a b t : Fin N) : OracleCircuit Ω arity N :=
  [gH t, g2 a b CNOTm CNOTm_unitary, g2 b t CSdm CSdm_unitary, g2 a b CNOTm CNOTm_unitary,
    g2 b t CSm CSm_unitary, g2 a t CSm CSm_unitary, gH t]

def togF {N : ℕ} (a b t : Fin N) (x : Qubits N) : Qubits N :=
  Function.update x t (xor (x t) (x a && x b))

theorem toffL_mat [DecidableEq Ω] {N : ℕ}
    (orc : (o : Ω) → Matrix (Qubits (arity o)) (Qubits (arity o)) ℂ)
    (a b t : Fin N) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    OracleCircuit.mat (toffL a b t : OracleCircuit Ω arity N) orc =
      monoM (togF a b t) (fun _ => 1) := by
  have e : OracleCircuit.mat (toffL a b t : OracleCircuit Ω arity N) orc =
      (gH t : Instr Ω arity N).mat orc * ((g2 a t CSm CSm_unitary : Instr Ω arity N).mat orc *
       ((g2 b t CSm CSm_unitary : Instr Ω arity N).mat orc *
        ((g2 a b CNOTm CNOTm_unitary : Instr Ω arity N).mat orc *
         ((g2 b t CSdm CSdm_unitary : Instr Ω arity N).mat orc *
          ((g2 a b CNOTm CNOTm_unitary : Instr Ω arity N).mat orc *
           (gH t : Instr Ω arity N).mat orc))))) := by
    simp [toffL, OracleCircuit.mat]
  rw [e, gH_mat, gCS_mat orc a t hat, gCS_mat orc b t hbt, gCNOT_mat orc a b hab,
    gCSd_mat orc b t hbt]
  rw [show ∀ (H M5 M4 M3 M2 M1 : Matrix (Qubits N) (Qubits N) ℂ),
      H * (M5 * (M4 * (M3 * (M2 * (M1 * H))))) = H * (M5 * (M4 * (M3 * (M2 * M1)))) * H from by
      intros; simp only [Matrix.mul_assoc]]
  rw [ccz_mat a b t hab hat hbt]
  exact hsand t (fun x => x a && x b)
    (by intro x v; simp [Function.update_of_ne hat, Function.update_of_ne hbt])

theorem toffL_gates [DecidableEq Ω] {N : ℕ} (a b t : Fin N) :
    OracleCircuit.gates (toffL a b t : OracleCircuit Ω arity N) = 7 := by
  simp [toffL, OracleCircuit.gates, gH, gX, g2, Instr.gateCount]
  split_ifs <;> rfl

theorem g2_queryCount [DecidableEq Ω] {N : ℕ} (a b : Fin N) (V : Matrix (Qubits 2) (Qubits 2) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Qubits 2) ℂ) (o : Ω) :
    Instr.queryCount o (g2 a b V hV : Instr Ω arity N) = 0 := by
  unfold g2; split_ifs <;> rfl

theorem g2_gateCount {N : ℕ} (a b : Fin N) (V : Matrix (Qubits 2) (Qubits 2) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Qubits 2) ℂ) :
    Instr.gateCount (g2 a b V hV : Instr Ω arity N) = 1 := by
  unfold g2; split_ifs <;> rfl

theorem gH_queryCount [DecidableEq Ω] {N : ℕ} (t : Fin N) (o : Ω) :
    Instr.queryCount o (gH t : Instr Ω arity N) = 0 := rfl

theorem toffL_queries [DecidableEq Ω] {N : ℕ} (a b t : Fin N) (o : Ω) :
    OracleCircuit.queries (toffL a b t : OracleCircuit Ω arity N) o = 0 := by
  simp [toffL, OracleCircuit.queries, g2_queryCount, gH_queryCount]

theorem monoM_id_one {N : ℕ} : monoM (id : Qubits N → Qubits N) (fun _ => 1) = 1 := by
  ext x x'
  simp [monoM, Matrix.one_apply]

/-! ### The V-chain of Toffoli gates with dirty ancillas (Barenco et al., Lemma 7.2) -/

section chain
variable {N : ℕ} (xw ww : ℕ → Fin N)

/-- `τ₁ = T(x₁, x₂; w₁)`, `τ_{j+2} = T(x_{j+3}, w_{j+1}; w_{j+2})`. -/
noncomputable def tauL : ℕ → OracleCircuit Ω arity N
  | 0 => []
  | 1 => toffL (xw 1) (xw 2) (ww 1)
  | j + 2 => toffL (xw (j + 3)) (ww (j + 1)) (ww (j + 2))

noncomputable def vchain : ℕ → OracleCircuit Ω arity N
  | 0 => []
  | 1 => tauL xw ww 1
  | j + 2 => tauL xw ww (j + 2) ++ vchain (j + 1) ++ tauL xw ww (j + 2)

def tauF : ℕ → Qubits N → Qubits N
  | 0 => id
  | 1 => togF (xw 1) (xw 2) (ww 1)
  | j + 2 => togF (xw (j + 3)) (ww (j + 1)) (ww (j + 2))

def vF : ℕ → Qubits N → Qubits N
  | 0 => id
  | 1 => tauF xw ww 1
  | j + 2 => fun x => tauF xw ww (j + 2) (vF (j + 1) (tauF xw ww (j + 2) x))

/-- `x(xw 1) ∧ … ∧ x(xw l)`. -/
def andUpTo (x : Qubits N) : ℕ → Bool
  | 0 => true
  | l + 1 => andUpTo x l && x (xw (l + 1))

def ChainOK (J : ℕ) : Prop :=
  (∀ l l', 1 ≤ l → l ≤ J + 1 → 1 ≤ l' → l' ≤ J + 1 → xw l = xw l' → l = l') ∧
  (∀ i i', 1 ≤ i → i ≤ J → 1 ≤ i' → i' ≤ J → ww i = ww i' → i = i') ∧
  (∀ l i, 1 ≤ l → l ≤ J + 1 → 1 ≤ i → i ≤ J → xw l ≠ ww i)

theorem ChainOK.mono {xw ww : ℕ → Fin N} {J J' : ℕ} (h : ChainOK xw ww J) (hJ : J' ≤ J) :
    ChainOK xw ww J' :=
  ⟨fun l l' h1 h2 h3 h4 => h.1 l l' h1 (by omega) h3 (by omega),
   fun i i' h1 h2 h3 h4 => h.2.1 i i' h1 (by omega) h3 (by omega),
   fun l i h1 h2 h3 h4 => h.2.2 l i h1 (by omega) h3 (by omega)⟩

theorem andUpTo_congr {xw : ℕ → Fin N} (x y : Qubits N) (L : ℕ)
    (h : ∀ l, 1 ≤ l → l ≤ L → y (xw l) = x (xw l)) : andUpTo xw y L = andUpTo xw x L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    simp only [andUpTo]
    rw [ih (fun l h1 h2 => h l h1 (by omega)), h (L + 1) (by omega) le_rfl]

theorem vF_spec : ∀ (J : ℕ), ChainOK xw ww J → ∀ x : Qubits N,
    (∀ w, (∀ i, 1 ≤ i → i ≤ J → w ≠ ww i) → vF xw ww J x w = x w) ∧
    (∀ i, 1 ≤ i → i ≤ J → vF xw ww J x (ww i) = xor (x (ww i)) (andUpTo xw x (i + 1)))
  | 0, _, x => ⟨fun _ _ => rfl, fun i h1 h2 => absurd h2 (by omega)⟩
  | 1, hok, x => by
    refine ⟨fun w hw => ?_, fun i h1 h2 => ?_⟩
    · simp only [vF, tauF, togF]
      rw [Function.update_of_ne (hw 1 le_rfl le_rfl)]
    · obtain rfl : i = 1 := by omega
      simp only [vF, tauF, togF, Function.update_self, andUpTo, Bool.true_and]
  | J + 2, hok, x => by
    have ih := vF_spec (J + 1) (hok.mono (by omega))
    set y := tauF xw ww (J + 2) x with hy
    have hyx : ∀ w, w ≠ ww (J + 2) → y w = x w := by
      intro w hw; simp only [hy, tauF, togF]; rw [Function.update_of_ne hw]
    have hyw : y (ww (J + 2)) = xor (x (ww (J + 2))) (x (xw (J + 3)) && x (ww (J + 1))) := by
      simp only [hy, tauF, togF, Function.update_self]
    have hxne : ∀ l i, 1 ≤ l → l ≤ J + 3 → 1 ≤ i → i ≤ J + 2 → xw l ≠ ww i :=
      fun l i h1 h2 h3 h4 => hok.2.2 l i h1 h2 h3 h4
    have hwne : ∀ i i', 1 ≤ i → i ≤ J + 2 → 1 ≤ i' → i' ≤ J + 2 → i ≠ i' → ww i ≠ ww i' :=
      fun i i' h1 h2 h3 h4 hne e => hne (hok.2.1 i i' h1 h2 h3 h4 e)
    have hand : ∀ L, L ≤ J + 3 → andUpTo xw y L = andUpTo xw x L := by
      intro L hL
      apply andUpTo_congr
      intro l h1 h2
      exact hyx _ (hxne l (J + 2) h1 (by omega) (by omega) le_rfl)
    have hz1 := (ih y).1
    have hz2 := (ih y).2
    set z := vF xw ww (J + 1) y with hz
    have hzw : z (ww (J + 2)) = y (ww (J + 2)) :=
      hz1 _ (fun i h1 h2 => hwne _ _ (by omega) le_rfl h1 (by omega) (by omega))
    have hzx : z (xw (J + 3)) = x (xw (J + 3)) := by
      rw [hz1 _ (fun i h1 h2 => hxne _ _ (by omega) le_rfl h1 (by omega))]
      exact hyx _ (hxne _ _ (by omega) le_rfl (by omega) le_rfl)
    have hzw1 : z (ww (J + 1)) = xor (x (ww (J + 1))) (andUpTo xw x (J + 2)) := by
      rw [hz2 (J + 1) (by omega) le_rfl, hand (J + 2) (by omega)]
      rw [hyx _ (hwne _ _ (by omega) (by omega) (by omega) le_rfl (by omega))]
    have hres : vF xw ww (J + 2) x = Function.update z (ww (J + 2))
        (xor (z (ww (J + 2))) (z (xw (J + 3)) && z (ww (J + 1)))) := rfl
    refine ⟨fun w hw => ?_, fun i h1 h2 => ?_⟩
    · rw [hres, Function.update_of_ne (hw (J + 2) (by omega) le_rfl)]
      rw [hz1 w (fun i h1 h2 => hw i h1 (by omega))]
      exact hyx w (hw (J + 2) (by omega) le_rfl)
    · rcases Nat.lt_or_ge i (J + 2) with hi | hi
      · rw [hres, Function.update_of_ne (hwne _ _ h1 (by omega) (by omega) le_rfl (by omega))]
        rw [hz2 i h1 (by omega), hand (i + 1) (by omega)]
        rw [hyx _ (hwne _ _ h1 (by omega) (by omega) le_rfl (by omega))]
      · obtain rfl : i = J + 2 := by omega
        rw [hres, Function.update_self, hzw, hzx, hzw1, hyw]
        rw [show andUpTo xw x (J + 2 + 1) = (andUpTo xw x (J + 2) && x (xw (J + 3))) from rfl]
        generalize x (ww (J + 2)) = p1
        generalize x (xw (J + 3)) = p2
        generalize x (ww (J + 1)) = p3
        generalize andUpTo xw x (J + 2) = p4
        cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> rfl

end chain

section chain2
variable {N : ℕ} (xw ww : ℕ → Fin N)

theorem tauL_mat [DecidableEq Ω] (orc : (o : Ω) → Matrix (Qubits (arity o)) (Qubits (arity o)) ℂ)
    (j : ℕ) (hj1 : 1 ≤ j) (hok : ChainOK xw ww j) :
    OracleCircuit.mat (tauL xw ww j : OracleCircuit Ω arity N) orc =
      monoM (tauF xw ww j) (fun _ => 1) := by
  match j, hj1 with
  | 0, h => exact absurd h (by omega)
  | 1, _ =>
    simp only [tauL, tauF]
    exact toffL_mat orc _ _ _
      (fun e => absurd (hok.1 1 2 le_rfl (by omega) (by omega) (by omega) e) (by omega))
      (hok.2.2 1 1 le_rfl (by omega) le_rfl le_rfl) (hok.2.2 2 1 (by omega) (by omega) le_rfl le_rfl)
  | j + 2, _ =>
    simp only [tauL, tauF]
    exact toffL_mat orc _ _ _ (hok.2.2 (j + 3) (j + 1) (by omega) (by omega) (by omega) (by omega))
      (hok.2.2 (j + 3) (j + 2) (by omega) (by omega) (by omega) (by omega))
      (fun e => absurd (hok.2.1 (j + 1) (j + 2) (by omega) (by omega) (by omega) (by omega) e)
        (by omega))

theorem vchain_mat [DecidableEq Ω]
    (orc : (o : Ω) → Matrix (Qubits (arity o)) (Qubits (arity o)) ℂ) : ∀ J, ChainOK xw ww J →
    OracleCircuit.mat (vchain xw ww J : OracleCircuit Ω arity N) orc =
      monoM (vF xw ww J) (fun _ => 1)
  | 0, _ => by simp only [vchain, vF]; rw [ocmat_nil, monoM_id_one]
  | 1, hok => by simp only [vchain, vF]; exact tauL_mat xw ww orc 1 le_rfl hok
  | J + 2, hok => by
    simp only [vchain, vF]
    rw [ocmat_append, ocmat_append, tauL_mat xw ww orc (J + 2) (by omega) hok,
      vchain_mat orc (J + 1) (hok.mono (by omega)), monoM_mul, monoM_mul]
    congr 1
    funext x'; simp

theorem tauL_gates [DecidableEq Ω] (j : ℕ) :
    OracleCircuit.gates (tauL xw ww j : OracleCircuit Ω arity N) ≤ 7 := by
  match j with
  | 0 => simp [tauL, OracleCircuit.gates]
  | 1 => simp only [tauL]; rw [toffL_gates]
  | j + 2 => simp only [tauL]; rw [toffL_gates]

theorem vchain_gates [DecidableEq Ω] : ∀ J,
    OracleCircuit.gates (vchain xw ww J : OracleCircuit Ω arity N) ≤ 14 * J
  | 0 => by simp [vchain, OracleCircuit.gates]
  | 1 => by
    simp only [vchain]; have := tauL_gates xw ww (Ω := Ω) (arity := arity) 1; omega
  | J + 2 => by
    simp only [vchain]
    rw [ocgates_append, ocgates_append]
    have h1 := tauL_gates xw ww (Ω := Ω) (arity := arity) (J + 2)
    have h2 := vchain_gates (J + 1)
    omega

theorem tauL_queries [DecidableEq Ω] (j : ℕ) (o : Ω) :
    OracleCircuit.queries (tauL xw ww j : OracleCircuit Ω arity N) o = 0 := by
  match j with
  | 0 => simp [tauL, OracleCircuit.queries]
  | 1 => simp only [tauL]; rw [toffL_queries]
  | j + 2 => simp only [tauL]; rw [toffL_queries]

theorem vchain_queries [DecidableEq Ω] (o : Ω) : ∀ J,
    OracleCircuit.queries (vchain xw ww J : OracleCircuit Ω arity N) o = 0
  | 0 => by simp [vchain, OracleCircuit.queries]
  | 1 => by simp only [vchain]; exact tauL_queries xw ww 1 o
  | J + 2 => by
    simp only [vchain]
    rw [ocqueries_append, ocqueries_append, tauL_queries, vchain_queries o (J + 1)]

/-- Multi-controlled NOT with `m` controls `xw 1, …, xw m`, target `ww (m-1)` and dirty
ancillas `ww 1, …, ww (m-2)`. -/
noncomputable def mcxL (m : ℕ) : OracleCircuit Ω arity N :=
  vchain xw ww (m - 1) ++ vchain xw ww (m - 2)

theorem mcxL_mat [DecidableEq Ω]
    (orc : (o : Ω) → Matrix (Qubits (arity o)) (Qubits (arity o)) ℂ)
    (m : ℕ) (hm : 2 ≤ m) (hok : ChainOK xw ww (m - 1)) :
    OracleCircuit.mat (mcxL xw ww m : OracleCircuit Ω arity N) orc =
      monoM (fun x => Function.update x (ww (m - 1)) (xor (x (ww (m - 1))) (andUpTo xw x m)))
        (fun _ => 1) := by
  unfold mcxL
  rw [ocmat_append, vchain_mat xw ww orc (m - 1) hok,
    vchain_mat xw ww orc (m - 2) (hok.mono (by omega)), monoM_mul]
  congr 1
  · funext x
    have s1 := vF_spec xw ww (m - 1) hok x
    have s2 := vF_spec xw ww (m - 2) (hok.mono (by omega)) (vF xw ww (m - 1) x)
    funext w
    simp only [Function.comp]
    by_cases hw : ∃ i, 1 ≤ i ∧ i ≤ m - 2 ∧ w = ww i
    · obtain ⟨i, hi1, hi2, rfl⟩ := hw
      rw [s2.2 i hi1 hi2, s1.2 i hi1 (by omega)]
      have hne : ww i ≠ ww (m - 1) := fun e =>
        absurd (hok.2.1 i (m - 1) hi1 (by omega) (by omega) le_rfl e) (by omega)
      rw [Function.update_of_ne hne]
      have hand : andUpTo xw (vF xw ww (m - 1) x) (i + 1) = andUpTo xw x (i + 1) := by
        apply andUpTo_congr; intro l h1 h2
        exact s1.1 _ (fun i' h1' h2' => hok.2.2 l i' h1 (by omega) h1' h2')
      rw [hand]
      generalize x (ww i) = p1
      generalize andUpTo xw x (i + 1) = p2
      cases p1 <;> cases p2 <;> rfl
    · simp only [not_exists, not_and] at hw
      rw [s2.1 w (fun i h1 h2 => hw i h1 h2)]
      by_cases hwt : w = ww (m - 1)
      · subst hwt
        rw [s1.2 (m - 1) (by omega) le_rfl, Function.update_self, Nat.sub_add_cancel (by omega)]
      · rw [Function.update_of_ne hwt]
        refine s1.1 w (fun i h1 h2 => ?_)
        rcases Nat.lt_or_ge i (m - 1) with h | h
        · exact hw i h1 (by omega)
        · obtain rfl : i = m - 1 := by omega
          exact hwt
  · funext x; simp

theorem mcxL_gates [DecidableEq Ω] (m : ℕ) :
    OracleCircuit.gates (mcxL xw ww m : OracleCircuit Ω arity N) ≤ 28 * m := by
  unfold mcxL
  rw [ocgates_append]
  have h1 := vchain_gates xw ww (Ω := Ω) (arity := arity) (m - 1)
  have h2 := vchain_gates xw ww (Ω := Ω) (arity := arity) (m - 2)
  omega

theorem mcxL_queries [DecidableEq Ω] (m : ℕ) (o : Ω) :
    OracleCircuit.queries (mcxL xw ww m : OracleCircuit Ω arity N) o = 0 := by
  unfold mcxL
  rw [ocqueries_append, vchain_queries, vchain_queries]

end chain2

theorem andUpTo_iff {N : ℕ} (xw : ℕ → Fin N) (x : Qubits N) (m : ℕ) :
    andUpTo xw x m = true ↔ ∀ l, 1 ≤ l → l ≤ m → x (xw l) = true := by
  induction m with
  | zero => simp only [andUpTo, true_iff]; intro l h1 h2; omega
  | succ m ih =>
    simp only [andUpTo, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h, h'⟩ l h1 h2
      rcases Nat.lt_or_ge l (m + 1) with hl | hl
      · exact h l h1 (by omega)
      · obtain rfl : l = m + 1 := by omega
        exact h'
    · intro h; exact ⟨fun l h1 h2 => h l h1 (by omega), h (m + 1) (by omega) le_rfl⟩

theorem tog_invol {N : ℕ} (w : Fin N) (g : Qubits N → Bool)
    (hg : ∀ x v, g (Function.update x w v) = g x) (x : Qubits N) :
    Function.update (Function.update x w (xor (x w) (g x))) w
      (xor ((Function.update x w (xor (x w) (g x))) w) (g (Function.update x w (xor (x w) (g x)))))
      = x := by
  rw [hg, Function.update_self, Function.update_idem]
  funext i; by_cases hi : i = w
  · subst hi; simp
  · simp [Function.update_of_ne hi]

/-! ### The register layout: `K` main wires, then the ancillas `u = K`, `t = K + 1` -/

section layout
variable (K : ℕ)

def mw (v : ℕ) : Fin (K + 2) := ⟨min v (K + 1), by omega⟩

theorem mw_val {v : ℕ} (hv : v ≤ K + 1) : (mw K v).val = v := Nat.min_eq_left hv

theorem mw_inj {v v' : ℕ} (hv : v ≤ K + 1) (hv' : v' ≤ K + 1) (h : mw K v = mw K v') :
    v = v' := by
  have := congrArg Fin.val h
  rwa [mw_val K hv, mw_val K hv'] at this

def k1 : ℕ := (K + 1) / 2

def xw1 (l : ℕ) : Fin (K + 2) := mw K (l - 1)
def ww1 (i : ℕ) : Fin (K + 2) := mw K (if i = (K + 1) / 2 - 1 then K else (K + 1) / 2 + i - 1)
def xw2 (l : ℕ) : Fin (K + 2) := mw K (if l ≤ K - (K + 1) / 2 then (K + 1) / 2 + l - 1 else K)
def ww2 (i : ℕ) : Fin (K + 2) := mw K (if i = K - (K + 1) / 2 then K + 1 else i - 1)

theorem chain1_ok (hK : 3 ≤ K) : ChainOK (xw1 K) (ww1 K) ((K + 1) / 2 - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro l l' h1 h2 h3 h4 h
    have := mw_inj K (by omega) (by omega) h
    omega
  · intro i i' h1 h2 h3 h4 h
    have := mw_inj K (by split_ifs <;> omega) (by split_ifs <;> omega) h
    split_ifs at this <;> omega
  · intro l i h1 h2 h3 h4 h
    have := mw_inj K (by omega) (by split_ifs <;> omega) h
    split_ifs at this <;> omega

theorem chain2_ok (hK : 3 ≤ K) : ChainOK (xw2 K) (ww2 K) (K - (K + 1) / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro l l' h1 h2 h3 h4 h
    have := mw_inj K (by split_ifs <;> omega) (by split_ifs <;> omega) h
    split_ifs at this <;> omega
  · intro i i' h1 h2 h3 h4 h
    have := mw_inj K (by split_ifs <;> omega) (by split_ifs <;> omega) h
    split_ifs at this <;> omega
  · intro l i h1 h2 h3 h4 h
    have := mw_inj K (by split_ifs <;> omega) (by split_ifs <;> omega) h
    split_ifs at this <;> omega

theorem ww1_last (hK : 3 ≤ K) : ww1 K ((K + 1) / 2 - 1) = mw K K := by
  simp [ww1]

theorem ww2_last (hK : 3 ≤ K) : ww2 K (K - (K + 1) / 2) = mw K (K + 1) := by
  simp [ww2]

theorem xw2_last (hK : 3 ≤ K) : xw2 K (K - (K + 1) / 2 + 1) = mw K K := by
  simp only [xw2]; rw [if_neg (by omega)]

variable {Ω : Type} {arity : Ω → ℕ}

/-- The phase circuit on the main wires: `(-1)^{x_0 ∧ ⋯ ∧ x_{K-1}}` with clean `u`, `t`. -/
noncomputable def coreL : OracleCircuit Ω arity (K + 2) :=
  mcxL (xw1 K) (ww1 K) ((K + 1) / 2) ++ mcxL (xw2 K) (ww2 K) (K - (K + 1) / 2 + 1) ++
    [gZ (mw K (K + 1))] ++ mcxL (xw2 K) (ww2 K) (K - (K + 1) / 2 + 1) ++
    mcxL (xw1 K) (ww1 K) ((K + 1) / 2)

def F1 (x : Qubits (K + 2)) : Qubits (K + 2) :=
  Function.update x (mw K K) (xor (x (mw K K)) (andUpTo (xw1 K) x ((K + 1) / 2)))

def F2 (x : Qubits (K + 2)) : Qubits (K + 2) :=
  Function.update x (mw K (K + 1))
    (xor (x (mw K (K + 1))) (andUpTo (xw2 K) x (K - (K + 1) / 2 + 1)))

theorem F1_invol (hK : 3 ≤ K) (x : Qubits (K + 2)) : F1 K (F1 K x) = x := by
  unfold F1
  apply tog_invol
  intro y v
  apply andUpTo_congr
  intro l h1 h2
  rw [Function.update_of_ne]
  intro h
  have := mw_inj K (by omega) (by omega) h
  omega

theorem F2_invol (hK : 3 ≤ K) (x : Qubits (K + 2)) : F2 K (F2 K x) = x := by
  unfold F2
  apply tog_invol
  intro y v
  apply andUpTo_congr
  intro l h1 h2
  rw [Function.update_of_ne]
  intro h
  simp only [xw2] at h
  have := mw_inj K (by split_ifs <;> omega) (by omega) h
  split_ifs at this <;> omega

theorem coreL_mat [DecidableEq Ω] (hK : 3 ≤ K)
    (orc : (o : Ω) → Matrix (Qubits (arity o)) (Qubits (arity o)) ℂ) :
    OracleCircuit.mat (coreL K : OracleCircuit Ω arity (K + 2)) orc =
      monoM id (fun x => if F2 K (F1 K x) (mw K (K + 1)) then -1 else 1) := by
  have h1 : OracleCircuit.mat (mcxL (xw1 K) (ww1 K) ((K + 1) / 2) : OracleCircuit Ω arity (K + 2))
      orc = monoM (F1 K) (fun _ => 1) := by
    rw [mcxL_mat _ _ orc _ (by omega) (chain1_ok K hK), ww1_last K hK]; rfl
  have h2 : OracleCircuit.mat (mcxL (xw2 K) (ww2 K) (K - (K + 1) / 2 + 1) :
      OracleCircuit Ω arity (K + 2)) orc = monoM (F2 K) (fun _ => 1) := by
    rw [mcxL_mat _ _ orc _ (by omega) (by simpa using chain2_ok K hK)]
    simp only [Nat.add_sub_cancel]
    rw [ww2_last K hK]; rfl
  unfold coreL
  rw [ocmat_append, ocmat_append, ocmat_append, ocmat_append, h1, h2, ocmat_cons, ocmat_nil,
    one_mul, gZ_mat]
  simp only [monoM_mul]
  congr 1
  · funext x; simp only [Function.comp, id]; rw [F2_invol K hK, F1_invol K hK]
  · funext x; simp

/-- With clean ancillas, the phase is `-1` exactly when every main wire is `1`. -/
theorem core_phase (hK : 3 ≤ K) (x : Qubits (K + 2)) (hu : x (mw K K) = false)
    (ht : x (mw K (K + 1)) = false) :
    F2 K (F1 K x) (mw K (K + 1)) = true ↔ ∀ v, v < K → x (mw K v) = true := by
  have hut : mw K (K + 1) ≠ mw K K := fun h => absurd (mw_inj K le_rfl (by omega) h) (by omega)
  simp only [F2, Function.update_self]
  have hF1t : F1 K x (mw K (K + 1)) = false := by
    simp only [F1]; rw [Function.update_of_ne hut, ht]
  rw [hF1t, Bool.false_xor, andUpTo_iff]
  have hmain : ∀ v, v < K → F1 K x (mw K v) = x (mw K v) := by
    intro v hv; simp only [F1]
    rw [Function.update_of_ne]
    intro h; have := mw_inj K (by omega) (by omega) h; omega
  have hF1u : F1 K x (mw K K) = andUpTo (xw1 K) x ((K + 1) / 2) := by
    simp only [F1, Function.update_self, hu, Bool.false_xor]
  constructor
  · intro h v hv
    rcases Nat.lt_or_ge v ((K + 1) / 2) with hv1 | hv1
    · have hu1 := h (K - (K + 1) / 2 + 1) (by omega) le_rfl
      rw [xw2_last K hK, hF1u, andUpTo_iff] at hu1
      have := hu1 (v + 1) (by omega) (by omega)
      simpa [xw1] using this
    · have := h (v + 1 - (K + 1) / 2) (by omega) (by omega)
      simp only [xw2] at this
      rw [if_pos (by omega)] at this
      rw [show (K + 1) / 2 + (v + 1 - (K + 1) / 2) - 1 = v by omega] at this
      rwa [hmain v hv] at this
  · intro h l h1 h2
    rcases Nat.lt_or_ge l (K - (K + 1) / 2 + 1) with hl | hl
    · simp only [xw2]; rw [if_pos (by omega)]
      rw [hmain _ (by omega)]; exact h _ (by omega)
    · obtain rfl : l = K - (K + 1) / 2 + 1 := by omega
      rw [xw2_last K hK, hF1u, andUpTo_iff]
      intro l' h1' h2'
      simp only [xw1]; exact h _ (by omega)

end layout

/-! ### Layers of `X` gates -/

def flipsF {N : ℕ} : List (Fin N) → Qubits N → Qubits N
  | [] => id
  | w :: ws => fun x => flipsF ws (flipF w x)

theorem flipsL_mat [DecidableEq Ω] {N : ℕ}
    (orc : (o : Ω) → Matrix (Qubits (arity o)) (Qubits (arity o)) ℂ) : ∀ ws : List (Fin N),
    OracleCircuit.mat (ws.map gX : OracleCircuit Ω arity N) orc = monoM (flipsF ws) (fun _ => 1)
  | [] => by rw [List.map_nil, ocmat_nil]; exact monoM_id_one.symm
  | w :: ws => by
    rw [List.map_cons, ocmat_cons, flipsL_mat orc ws, gX_mat, monoM_mul]
    congr 1; funext x; simp

theorem flipsF_apply {N : ℕ} : ∀ ws : List (Fin N), ws.Nodup → ∀ (x : Qubits N) (w' : Fin N),
    flipsF ws x w' = xor (x w') (decide (w' ∈ ws))
  | [] => by intro _ x w'; simp [flipsF]
  | w :: ws => by
    intro hnd x w'
    rw [List.nodup_cons] at hnd
    simp only [flipsF]
    rw [flipsF_apply ws hnd.2]
    simp only [flipF, List.mem_cons]
    by_cases h : w' = w
    · subst h; simp [hnd.1]
    · rw [Function.update_of_ne h]; simp [h]

theorem flipsF_invol {N : ℕ} (ws : List (Fin N)) (hws : ws.Nodup) (x : Qubits N) :
    flipsF ws (flipsF ws x) = x := by
  funext w'
  rw [flipsF_apply ws hws, flipsF_apply ws hws]
  simp

theorem flipsL_gates [DecidableEq Ω] {N : ℕ} (ws : List (Fin N)) :
    OracleCircuit.gates (ws.map gX : OracleCircuit Ω arity N) = ws.length := by
  induction ws with
  | nil => simp [OracleCircuit.gates]
  | cons w ws ih =>
    simp only [List.map_cons, OracleCircuit.gates, List.map_cons, List.sum_cons, List.length_cons]
    simp only [OracleCircuit.gates] at ih
    rw [ih]; simp only [gX, Instr.gateCount]; omega

theorem flipsL_queries [DecidableEq Ω] {N : ℕ} (ws : List (Fin N)) (o : Ω) :
    OracleCircuit.queries (ws.map gX : OracleCircuit Ω arity N) o = 0 := by
  induction ws with
  | nil => simp [OracleCircuit.queries]
  | cons w ws ih =>
    simp only [List.map_cons, OracleCircuit.queries, List.sum_cons]
    simp only [OracleCircuit.queries] at ih
    rw [ih]; rfl

/-! ### Implementations with clean ancillas -/

theorem append_eq_append_iff {k r : ℕ} (x x' : Qubits k) (y y' : Qubits r) :
    Fin.append x y = Fin.append x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    have h2 : (x, y) = (x', y') := (Fin.appendEquiv k r).injective (by simpa [Fin.appendEquiv] using h)
    simpa using h2
  · rintro ⟨rfl, rfl⟩; rfl

theorem implClean_diag {k r : ℕ} (Ψ : Qubits (k + r) → ℂ) :
    ImplementsClean (monoM id Ψ) (Matrix.diagonal fun x => Ψ (Fin.append x (zeroBits r))) := by
  intro x x' y
  simp only [monoM, Matrix.of_apply, id, Matrix.diagonal_apply, append_eq_append_iff]
  by_cases hy : y = zeroBits r
  · subst hy; by_cases hx : x = x'
    · subst hx; simp
    · simp [hx]
  · simp [hy]

theorem implClean_mul {k r : ℕ} (W1 W2 : Matrix (Qubits (k + r)) (Qubits (k + r)) ℂ)
    (V1 V2 : Matrix (Qubits k) (Qubits k) ℂ) (h1 : ImplementsClean W1 V1)
    (h2 : ImplementsClean W2 V2) : ImplementsClean (W1 * W2) (V1 * V2) := by
  intro x x' y
  rw [Matrix.mul_apply, ← (Fin.appendEquiv k r).sum_comp, Fintype.sum_prod_type]
  have e : ∀ (z : Qubits k) (w : Qubits r), (Fin.appendEquiv k r) (z, w) = Fin.append z w :=
    fun _ _ => rfl
  have h2' : ∀ (z : Qubits k) (w : Qubits r),
      W2 (Fin.append z w) (Fin.append x' (zeroBits r)) = if w = zeroBits r then V2 z x' else 0 :=
    fun z w => h2 z x' w
  have h1' : ∀ z : Qubits k, W1 (Fin.append x y) (Fin.append z (zeroBits r)) =
      if y = zeroBits r then V1 x z else 0 := fun z => h1 x z y
  simp only [e, h2']
  have inner : ∀ z : Qubits k, ∑ w : Qubits r,
      W1 (Fin.append x y) (Fin.append z w) * (if w = zeroBits r then V2 z x' else 0) =
      W1 (Fin.append x y) (Fin.append z (zeroBits r)) * V2 z x' := by
    intro z
    rw [Finset.sum_eq_single (zeroBits r)]
    · simp
    · intro w _ hw; simp [hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [inner, h1', Matrix.mul_apply]
  by_cases hy : y = zeroBits r
  · simp [hy]
  · simp [hy]

theorem implClean_applyOn {k r m : ℕ} (w : Fin m ↪ Fin k) (V : Matrix (Qubits m) (Qubits m) ℂ) :
    ImplementsClean (applyOn (w.trans (Fin.castAddEmb r)) V) (applyOn w V) := by
  intro x x' y
  simp only [applyOn, Matrix.of_apply]
  have hcomp : ∀ z : Qubits r, ∀ x0 : Qubits k,
      (Fin.append x0 z) ∘ (w.trans (Fin.castAddEmb r)) = x0 ∘ w := by
    intro z x0; funext j; simp [Fin.append_left]
  rw [hcomp y x, hcomp (zeroBits r) x']
  have key : (∀ i, i ∉ Set.range (w.trans (Fin.castAddEmb r)) →
      Fin.append x y i = Fin.append x' (zeroBits r) i) ↔
      (y = zeroBits r ∧ ∀ i, i ∉ Set.range w → x i = x' i) := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · funext j
        have := h (Fin.natAdd k j) (by
          rintro ⟨j', hj'⟩
          simp only [Function.Embedding.trans_apply, Fin.castAddEmb_apply] at hj'
          have := congrArg Fin.val hj'; simp at this; omega)
        simpa [Fin.append_right, zeroBits] using this
      · intro i hi
        have := h (Fin.castAdd r i) (by
          rintro ⟨j', hj'⟩
          simp only [Function.Embedding.trans_apply, Fin.castAddEmb_apply] at hj'
          exact hi ⟨j', Fin.castAdd_injective _ _ hj'⟩)
        simpa [Fin.append_left] using this
    · rintro ⟨rfl, h⟩ i hi
      refine Fin.addCases (fun i hi => ?_) (fun j _ => ?_) i hi
      · rw [Fin.append_left, Fin.append_left]
        exact h i (fun ⟨j', hj'⟩ => hi ⟨j', by simp [hj']⟩)
      · rw [Fin.append_right, Fin.append_right]
  by_cases hy : y = zeroBits r
  · by_cases hx : ∀ i, i ∉ Set.range w → x i = x' i
    · rw [if_pos (key.mpr ⟨hy, hx⟩), if_pos hy, if_pos hx]
    · rw [if_neg (fun h => hx (key.mp h).2), if_pos hy, if_neg hx]
  · rw [if_neg (fun h => hy (key.mp h).1), if_neg hy]

/-! ### The main register `C ⊗ G ⊗ D` -/

section mainreg
variable (n : ℕ)

def wDm : Fin n ↪ Fin (1 + (2 + n)) :=
  ⟨fun j => Fin.natAdd 1 (Fin.natAdd 2 j), fun i j h => by
    have := congrArg Fin.val h; simp at this; exact Fin.ext this⟩

theorem appendEquiv_eq {k m : ℕ} (a : Qubits k) (b : Qubits m) :
    (Fin.appendEquiv k m) (a, b) = Fin.append a b := rfl

theorem sum_main (F : Qubits (1 + (2 + n)) → ℂ) :
    ∑ z, F z = ∑ c : Qubits 1, ∑ g : Qubits 2, ∑ y : Qubits n,
      F (Fin.append c (Fin.append g y)) := by
  rw [← (Fin.appendEquiv 1 (2 + n)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [← (Fin.appendEquiv 2 n).sum_comp, Fintype.sum_prod_type]
  rfl

theorem applyOn_wDm (M : Matrix (Qubits n) (Qubits n) ℂ) (c c' : Qubits 1) (g g' : Qubits 2)
    (y y' : Qubits n) :
    applyOn (wDm n) M (Fin.append c (Fin.append g y)) (Fin.append c' (Fin.append g' y')) =
      if c = c' ∧ g = g' then M y y' else 0 := by
  simp only [applyOn, Matrix.of_apply]
  have hcomp : ∀ (c0 : Qubits 1) (g0 : Qubits 2) (y0 : Qubits n),
      (Fin.append c0 (Fin.append g0 y0)) ∘ (wDm n) = y0 := by
    intro c0 g0 y0; funext j
    show Fin.append c0 (Fin.append g0 y0) (Fin.natAdd 1 (Fin.natAdd 2 j)) = y0 j
    rw [Fin.append_right, Fin.append_right]
  rw [hcomp, hcomp]
  have key : (∀ i, i ∉ Set.range (wDm n) →
      Fin.append c (Fin.append g y) i = Fin.append c' (Fin.append g' y') i) ↔
      (c = c' ∧ g = g') := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · funext i
        have := h (Fin.castAdd (2 + n) i) (by
          rintro ⟨j, hj⟩
          have h1 : (Fin.natAdd 1 (Fin.natAdd 2 j)).val = (Fin.castAdd (2 + n) i).val :=
            congrArg Fin.val hj
          have h2 := i.isLt
          simp only [Fin.val_natAdd, Fin.val_castAdd] at h1; omega)
        simpa [Fin.append_left] using this
      · funext i
        have := h (Fin.natAdd 1 (Fin.castAdd n i)) (by
          rintro ⟨j, hj⟩
          have h1 : (Fin.natAdd 1 (Fin.natAdd 2 j)).val = (Fin.natAdd 1 (Fin.castAdd n i)).val :=
            congrArg Fin.val hj
          have h2 := i.isLt
          simp only [Fin.val_natAdd, Fin.val_castAdd] at h1; omega)
        simpa [Fin.append_left, Fin.append_right] using this
    · rintro ⟨rfl, rfl⟩
      rw [Fin.forall_fin_add]
      refine ⟨fun i0 _ => by simp [Fin.append_left], ?_⟩
      rw [Fin.forall_fin_add]
      exact ⟨fun j _ => by simp [Fin.append_left, Fin.append_right],
        fun j hj => absurd ⟨j, rfl⟩ hj⟩
  by_cases h : c = c' ∧ g = g'
  · rw [if_pos (key.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (key.mp h')), if_neg h]

theorem ctrlMat_apply {k : ℕ} (V : Matrix (Qubits k) (Qubits k) ℂ) (c c' : Qubits 1)
    (z z' : Qubits k) :
    ctrlMat V (Fin.append c z) (Fin.append c' z') =
      if c = c' then (if c 0 then V z z' else (1 : Matrix (Qubits k) (Qubits k) ℂ) z z') else 0 := by
  have h1 : (Fin.appendEquiv 1 k).symm (Fin.append c z) = (c, z) :=
    (Fin.appendEquiv 1 k).symm_apply_apply (c, z)
  have h2 : (Fin.appendEquiv 1 k).symm (Fin.append c' z') = (c', z') :=
    (Fin.appendEquiv 1 k).symm_apply_apply (c', z')
  simp only [ctrlMat, toWires, qsplit, Matrix.reindex_apply, Matrix.submatrix_apply, h1, h2,
    Matrix.of_apply]

theorem one_append {k m : ℕ} (g g' : Qubits k) (y y' : Qubits m) :
    (1 : Matrix (Qubits (k + m)) (Qubits (k + m)) ℂ) (Fin.append g y) (Fin.append g' y') =
      if g = g' ∧ y = y' then 1 else 0 := by
  rw [Matrix.one_apply]
  simp only [append_eq_append_iff]

theorem natToBits_two_one : natToBits 2 1 = ![false, true] := by decide

/-- The input vector `e = |1⟩_G |b⟩_D` on qubits. -/
theorem embed_inputE (d : ℕ) (b : EuclideanSpace ℂ (Fin d)) (g : Qubits 2)
    (y : Qubits (Nat.clog 2 d)) :
    embedVec (gdEmb d) (inputE b) (Fin.append g y) =
      if g = natToBits 2 1 then embedVec (dataEmb d) b y else 0 := by
  have hg : g = natToBits 2 ((bitsEquivFin 2 g : ℕ)) := by
    simp only [natToBits]
    have : (⟨(bitsEquivFin 2 g : ℕ) % 2 ^ 2, Nat.mod_lt _ (Nat.two_pow_pos 2)⟩ : Fin (2 ^ 2)) =
        bitsEquivFin 2 g := by
      ext; simp only; exact Nat.mod_eq_of_lt (bitsEquivFin 2 g).isLt
    rw [this, Equiv.symm_apply_apply]
  set j : ℕ := (bitsEquivFin 2 g : ℕ) with hj
  have hj4 : j < 4 := lt_of_lt_of_eq (bitsEquivFin 2 g).isLt (by norm_num)
  by_cases hy : ∃ i : Fin d, dataEmb d i = y
  · obtain ⟨i, rfl⟩ := hy
    have hpt : Fin.append g (dataEmb d i) = gdEmb d (⟨j, hj4⟩, i) := by
      show Fin.append g (dataEmb d i) = Fin.append (natToBits 2 j) (natToBits (Nat.clog 2 d) i)
      rw [← hg]; rfl
    rw [hpt]
    simp only [embedVec, (gdEmb d).injective.extend_apply, (dataEmb d).injective.extend_apply]
    simp only [inputE, vec4]
    by_cases h1 : g = natToBits 2 1
    · rw [if_pos h1]
      have : j = 1 := by
        have := natToBits_injOn (n := 2) (by omega) (by norm_num) (hg.symm.trans h1)
        exact this
      have hj1 : (⟨j, hj4⟩ : Fin 4) = 1 := Fin.ext this
      rw [hj1]; rfl
    · rw [if_neg h1]
      have : j ≠ 1 := by
        intro e; apply h1; rw [hg, e]
      have hj0 : (⟨j, hj4⟩ : Fin 4) = 0 ∨ (⟨j, hj4⟩ : Fin 4) = 2 ∨ (⟨j, hj4⟩ : Fin 4) = 3 := by
        rcases (by omega : j = 0 ∨ j = 2 ∨ j = 3) with h | h | h
        · left; exact Fin.ext h
        · right; left; exact Fin.ext h
        · right; right; exact Fin.ext h
      rcases hj0 with h | h | h <;> rw [h] <;> rfl
  · have h0 : embedVec (dataEmb d) b y = 0 := by
      simp only [embedVec]
      rw [Function.extend_apply' _ _ _ hy]; rfl
    rw [h0, ite_self]
    simp only [embedVec]
    rw [Function.extend_apply']
    · rfl
    · rintro ⟨⟨g0, i⟩, hgi⟩
      apply hy
      refine ⟨i, ?_⟩
      have := (append_eq_append_iff _ _ _ _).mp (show Fin.append (natToBits 2 g0) (natToBits (Nat.clog 2 d) i) = Fin.append g y from hgi)
      exact this.2

end mainreg

theorem statePrep_col (d : ℕ) (b : EuclideanSpace ℂ (Fin d))
    (Ub : Matrix (Qubits (Nat.clog 2 d)) (Qubits (Nat.clog 2 d)) ℂ)
    (hU : IsStatePrepOn (dataEmb d) Ub b) (y : Qubits (Nat.clog 2 d)) :
    embedVec (dataEmb d) b y = Ub y (zeroBits (Nat.clog 2 d)) := by
  have := congrArg (fun v : EuclideanSpace ℂ (Qubits (Nat.clog 2 d)) => v y) hU.2
  simp only at this
  rw [← this]
  simp [act, zeroKet, ket, Matrix.mulVec, dotProduct]
  rfl

theorem main_identity (d : ℕ) (b : EuclideanSpace ℂ (Fin d))
    (Ub : Matrix (Qubits (Nat.clog 2 d)) (Qubits (Nat.clog 2 d)) ℂ)
    (hU : IsStatePrepOn (dataEmb d) Ub b) (Φ : Qubits (1 + (2 + Nat.clog 2 d)) → ℂ)
    (hΦ : ∀ c g y, Φ (Fin.append c (Fin.append g y)) =
        if c 0 = true ∧ ¬ (g = natToBits 2 1 ∧ y = zeroBits (Nat.clog 2 d)) then -1 else 1) :
    applyOn (wDm (Nat.clog 2 d)) Ub * Matrix.diagonal Φ * applyOn (wDm (Nat.clog 2 d)) Ubᴴ =
      ctrlMat (reflAbout (embedVec (gdEmb d) (inputE b))) := by
  have hUU : Ub * Ubᴴ = 1 := by
    have := Matrix.mem_unitaryGroup_iff.mp hU.1
    rwa [Matrix.star_eq_conjTranspose] at this
  have hsumU : ∀ y y' : Qubits (Nat.clog 2 d), ∑ y'', Ub y y'' * Ubᴴ y'' y' =
      (1 : Matrix (Qubits (Nat.clog 2 d)) (Qubits (Nat.clog 2 d)) ℂ) y y' := by
    intro y y'; rw [← Matrix.mul_apply, hUU]
  have hv : ∀ (g : Qubits 2) (y : Qubits (Nat.clog 2 d)), embedVec (gdEmb d) (inputE b) (Fin.append g y) =
      if g = natToBits 2 1 then Ub y (zeroBits (Nat.clog 2 d)) else 0 := by
    intro g y; rw [embed_inputE, statePrep_col d b Ub hU]
  ext X X'
  obtain ⟨⟨c, z⟩, rfl⟩ := (Fin.appendEquiv 1 (2 + Nat.clog 2 d)).surjective X
  obtain ⟨⟨g, y⟩, rfl⟩ := (Fin.appendEquiv 2 (Nat.clog 2 d)).surjective z
  obtain ⟨⟨c', z'⟩, rfl⟩ := (Fin.appendEquiv 1 (2 + Nat.clog 2 d)).surjective X'
  obtain ⟨⟨g', y'⟩, rfl⟩ := (Fin.appendEquiv 2 (Nat.clog 2 d)).surjective z'
  simp only [appendEquiv_eq]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  rw [sum_main]
  simp only [applyOn_wDm, hΦ]
  rw [Finset.sum_eq_single c (fun c'' _ hc'' => by
      apply Finset.sum_eq_zero; intro g'' _; apply Finset.sum_eq_zero; intro y'' _
      simp [Ne.symm hc'']) (fun h => absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single g (fun g'' _ hg'' => by
      apply Finset.sum_eq_zero; intro y'' _
      simp [Ne.symm hg'']) (fun h => absurd (Finset.mem_univ _) h)]
  simp only [eq_self_iff_true, and_self, ite_true]
  rw [ctrlMat_apply]
  by_cases hcc : c = c'
  · subst hcc
    rw [if_pos rfl]
    by_cases hgg : g = g'
    · subst hgg
      simp only [eq_self_iff_true, and_self, ite_true]
      simp only [reflAbout, Matrix.sub_apply, Matrix.of_apply, one_append, hv]
      by_cases hc0 : c 0 = true
      · rw [if_pos hc0]
        by_cases hg1 : g = natToBits 2 1
        · have e3 : ∀ y'' : Qubits (Nat.clog 2 d),
              Ub y y'' * (if c 0 = true ∧ ¬(g = natToBits 2 1 ∧ y'' = zeroBits (Nat.clog 2 d)) then -1 else 1) *
                Ubᴴ y'' y' =
              2 * (if y'' = zeroBits (Nat.clog 2 d) then Ub y y'' * Ubᴴ y'' y' else 0) - Ub y y'' * Ubᴴ y'' y' := by
            intro y''
            by_cases hy'' : y'' = zeroBits (Nat.clog 2 d)
            · rw [if_neg (by simp [hy'', hg1]), if_pos hy'']; ring
            · rw [if_pos ⟨hc0, by simp [hy'']⟩, if_neg hy'']; ring
          simp only [e3]
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq' Finset.univ, hsumU]
          simp only [Finset.mem_univ, if_true, if_pos hg1, Matrix.one_apply, true_and]
          rw [Matrix.conjTranspose_apply]
          simp only [RCLike.star_def]
          ring
        · have e3 : ∀ y'' : Qubits (Nat.clog 2 d),
              Ub y y'' * (if c 0 = true ∧ ¬(g = natToBits 2 1 ∧ y'' = zeroBits (Nat.clog 2 d)) then -1 else 1) *
                Ubᴴ y'' y' = -(Ub y y'' * Ubᴴ y'' y') := by
            intro y''
            rw [if_pos ⟨hc0, fun h => hg1 h.1⟩]; ring
          simp only [e3]
          rw [Finset.sum_neg_distrib, hsumU]
          simp only [if_neg hg1, zero_mul, mul_zero, zero_sub, Matrix.one_apply, true_and]
      · rw [if_neg hc0]
        have e3 : ∀ y'' : Qubits (Nat.clog 2 d),
            Ub y y'' * (if c 0 = true ∧ ¬(g = natToBits 2 1 ∧ y'' = zeroBits (Nat.clog 2 d)) then -1 else 1) *
              Ubᴴ y'' y' = Ub y y'' * Ubᴴ y'' y' := by
          intro y''
          rw [if_neg (fun h => hc0 h.1)]; ring
        simp only [e3]
        rw [hsumU]
        simp only [Matrix.one_apply, true_and]
    · simp only [eq_self_iff_true, true_and, hgg, ite_false, mul_zero, Finset.sum_const_zero]
      simp only [reflAbout, Matrix.sub_apply, Matrix.of_apply, one_append, hv]
      split_ifs with h1 h2 h3 <;> simp_all
  · simp only [hcc, false_and, ite_false, mul_zero, Finset.sum_const_zero]

/-! ### Assembly of the controlled reflection circuit -/

section final
variable (a n : ℕ)

def flipS : List (Fin (1 + (2 + n) + 2)) :=
  (List.finRange (1 + (2 + n) + 2)).filter
    (fun w => decide (w.val = 1 ∨ (3 ≤ w.val ∧ w.val < 1 + (2 + n))))

theorem flipS_nodup : (flipS n).Nodup := (List.nodup_finRange _).filter _

theorem mem_flipS (w : Fin (1 + (2 + n) + 2)) :
    w ∈ flipS n ↔ (w.val = 1 ∨ (3 ≤ w.val ∧ w.val < 1 + (2 + n))) := by
  simp [flipS]

noncomputable def phL : QLSCircuit a n (1 + (2 + n) + 2) :=
  (flipS n).map gX ++ coreL (1 + (2 + n)) ++ (flipS n).map gX ++ [gZ (mw (1 + (2 + n)) 0)]

def wD : Fin n ↪ Fin (1 + (2 + n) + 2) := (wDm n).trans (Fin.castAddEmb 2)

noncomputable def qInstr (adj : Bool) : Instr QLSOracle (qlsArity a n) (1 + (2 + n) + 2) :=
  Instr.query QLSOracle.vec adj none (wD n) (fun c hc => absurd hc (by simp))

noncomputable def circ : QLSCircuit a n (1 + (2 + n) + 2) :=
  qInstr a n true :: (phL a n ++ [qInstr a n false])

/-- The phase of `phL` on the whole register. -/
noncomputable def PsiF (X : Qubits (1 + (2 + n) + 2)) : ℂ :=
  (if X (mw (1 + (2 + n)) 0) then -1 else 1) *
    (if F2 (1 + (2 + n)) (F1 (1 + (2 + n)) (flipsF (flipS n) X)) (mw (1 + (2 + n)) (1 + (2 + n) + 1))
      then -1 else 1)

theorem phL_mat (orc : (o : QLSOracle) → Matrix (Qubits (qlsArity a n o)) (Qubits (qlsArity a n o)) ℂ) :
    OracleCircuit.mat (phL a n) orc = monoM id (PsiF n) := by
  unfold phL
  rw [ocmat_append, ocmat_append, ocmat_append, ocmat_cons, ocmat_nil, one_mul, gZ_mat,
    flipsL_mat, coreL_mat _ (by omega)]
  simp only [monoM_mul]
  congr 1
  · funext x; simp only [Function.comp, id]; rw [flipsF_invol _ (flipS_nodup n)]
  · funext x; simp only [Function.comp, id, PsiF, flipsF_invol _ (flipS_nodup n), mul_one, one_mul]

theorem PsiF_clean (c : Qubits 1) (g : Qubits 2) (y : Qubits n) :
    PsiF n (Fin.append (Fin.append c (Fin.append g y)) (zeroBits 2)) =
      if c 0 = true ∧ ¬ (g = natToBits 2 1 ∧ y = zeroBits n) then -1 else 1 := by
  set X := Fin.append (Fin.append c (Fin.append g y)) (zeroBits 2) with hX
  have hmw : ∀ v (hv : v < 1 + (2 + n)), mw (1 + (2 + n)) v = Fin.castAdd 2 ⟨v, hv⟩ := by
    intro v hv; ext; simp only [Fin.val_castAdd]; exact mw_val (1 + (2 + n)) (by omega)
  have hXv : ∀ v (hv : v < 1 + (2 + n)), X (mw (1 + (2 + n)) v) =
      Fin.append c (Fin.append g y) ⟨v, hv⟩ := by
    intro v hv; rw [hmw v hv, hX, Fin.append_left]
  have hflip : ∀ w, flipsF (flipS n) X w = xor (X w) (decide (w ∈ flipS n)) :=
    flipsF_apply _ (flipS_nodup n) X
  have hu : flipsF (flipS n) X (mw (1 + (2 + n)) (1 + (2 + n))) = false := by
    have hnm : mw (1 + (2 + n)) (1 + (2 + n)) ∉ flipS n := by
      rw [mem_flipS, mw_val (1 + (2 + n)) (by omega)]; omega
    rw [hflip, decide_eq_false hnm, Bool.xor_false]
    have : mw (1 + (2 + n)) (1 + (2 + n)) = Fin.natAdd (1 + (2 + n)) (0 : Fin 2) := by
      ext; simp [mw_val (1 + (2 + n)) (by omega : 1 + (2 + n) ≤ 1 + (2 + n) + 1)]
    rw [this, hX, Fin.append_right]; rfl
  have ht : flipsF (flipS n) X (mw (1 + (2 + n)) (1 + (2 + n) + 1)) = false := by
    have hnm : mw (1 + (2 + n)) (1 + (2 + n) + 1) ∉ flipS n := by
      rw [mem_flipS, mw_val (1 + (2 + n)) le_rfl]; omega
    rw [hflip, decide_eq_false hnm, Bool.xor_false]
    have : mw (1 + (2 + n)) (1 + (2 + n) + 1) = Fin.natAdd (1 + (2 + n)) (1 : Fin 2) := by
      ext; simp [mw_val (1 + (2 + n)) (le_refl (1 + (2 + n) + 1))]
    rw [this, hX, Fin.append_right]; rfl
  have hcore := core_phase (1 + (2 + n)) (by omega) (flipsF (flipS n) X) hu ht
  have hall : (∀ v, v < 1 + (2 + n) → flipsF (flipS n) X (mw (1 + (2 + n)) v) = true) ↔
      (c 0 = true ∧ g = natToBits 2 1 ∧ y = zeroBits n) := by
    have hconv : (∀ v, v < 1 + (2 + n) → flipsF (flipS n) X (mw (1 + (2 + n)) v) = true) ↔
        ∀ i : Fin (1 + (2 + n)), flipsF (flipS n) X (Fin.castAdd 2 i) = true := by
      constructor
      · intro h i; have := h i.val i.isLt; rwa [hmw i.val i.isLt] at this
      · intro h v hv; rw [hmw v hv]; exact h _
    rw [hconv, Fin.forall_fin_add, Fin.forall_fin_add]
    simp only [hflip]
    have m0 : ∀ i : Fin 1, decide (Fin.castAdd 2 (Fin.castAdd (2 + n) i) ∈ flipS n) = false := by
      intro i; apply decide_eq_false; rw [mem_flipS]; simp only [Fin.val_castAdd]
      have := i.isLt; omega
    have mg : ∀ j : Fin 2, decide (Fin.castAdd 2 (Fin.natAdd 1 (Fin.castAdd n j)) ∈ flipS n) =
        decide (j.val = 0) := by
      intro j; rw [decide_eq_decide, mem_flipS]; simp only [Fin.val_castAdd, Fin.val_natAdd]
      have := j.isLt; omega
    have my : ∀ j : Fin n, decide (Fin.castAdd 2 (Fin.natAdd 1 (Fin.natAdd 2 j)) ∈ flipS n) =
        true := by
      intro j; apply decide_eq_true; rw [mem_flipS]; simp only [Fin.val_castAdd, Fin.val_natAdd]
      have := j.isLt; omega
    simp only [m0, mg, my, hX, Fin.append_left, Fin.append_right, Bool.xor_false, Bool.xor_true]
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨h0 0, ?_, ?_⟩
      · rw [natToBits_two_one]; funext j; fin_cases j
        · have := h1 0; simpa using this
        · have := h1 1; simpa using this
      · funext j; have := h2 j; simpa [zeroBits] using this
    · rintro ⟨h0, hg, hy⟩
      rw [natToBits_two_one] at hg
      subst hg hy
      refine ⟨fun i => by rw [Subsingleton.elim i 0]; exact h0, fun j => by fin_cases j <;> simp,
        fun j => rfl⟩
  unfold PsiF
  have hc0 : X (mw (1 + (2 + n)) 0) = c 0 := by
    rw [hXv 0 (by omega)]
    have : (⟨0, by omega⟩ : Fin (1 + (2 + n))) = Fin.castAdd (2 + n) (0 : Fin 1) := by ext; simp
    rw [this, Fin.append_left]
  rw [hc0]
  by_cases h0 : c 0 = true
  · by_cases hP : g = natToBits 2 1 ∧ y = zeroBits n
    · rw [if_pos (hcore.mpr (hall.mpr ⟨h0, hP⟩)), if_pos h0, if_neg (fun h => h.2 hP)]; norm_num
    · rw [if_neg (fun h => hP ((hall.mp (hcore.mp h)).2)), if_pos h0, if_pos ⟨h0, hP⟩]; norm_num
  · rw [if_neg (fun h => h0 ((hall.mp (hcore.mp h)).1)), if_neg h0, if_neg (fun h => h0 h.1)]
    norm_num

end final

section final2
variable (a n : ℕ)

theorem qInstr_mat_true (UA : Matrix (Qubits a × Qubits n) (Qubits a × Qubits n) ℂ)
    (Ub : Matrix (Qubits n) (Qubits n) ℂ) :
    (qInstr a n true).mat (qlsOrc UA Ub) = applyOn ((wDm n).trans (Fin.castAddEmb 2)) Ubᴴ := rfl

theorem qInstr_mat_false (UA : Matrix (Qubits a × Qubits n) (Qubits a × Qubits n) ℂ)
    (Ub : Matrix (Qubits n) (Qubits n) ℂ) :
    (qInstr a n false).mat (qlsOrc UA Ub) = applyOn ((wDm n).trans (Fin.castAddEmb 2)) Ub := rfl

theorem circ_implClean (d : ℕ) (b : EuclideanSpace ℂ (Fin d))
    (UA : Matrix (Qubits a × Qubits (Nat.clog 2 d)) (Qubits a × Qubits (Nat.clog 2 d)) ℂ)
    (Ub : Matrix (Qubits (Nat.clog 2 d)) (Qubits (Nat.clog 2 d)) ℂ)
    (hU : IsStatePrepOn (dataEmb d) Ub b) :
    ImplementsClean (OracleCircuit.mat (circ a (Nat.clog 2 d)) (qlsOrc UA Ub))
      (ctrlMat (reflAbout (embedVec (gdEmb d) (inputE b)))) := by
  unfold circ
  rw [ocmat_cons, ocmat_append, ocmat_cons, ocmat_nil, one_mul, qInstr_mat_true,
    qInstr_mat_false, phL_mat]
  rw [← main_identity d b Ub hU (fun x => PsiF (Nat.clog 2 d) (Fin.append x (zeroBits 2)))
    (fun c g y => PsiF_clean _ c g y)]
  apply implClean_mul
  · apply implClean_mul
    · exact implClean_applyOn (wDm _) Ub
    · exact implClean_diag _
  · exact implClean_applyOn (wDm _) Ubᴴ

theorem ocqueries_cons {Ω : Type} [DecidableEq Ω] {arity : Ω → ℕ} {N : ℕ} (i : Instr Ω arity N)
    (l : OracleCircuit Ω arity N) (o : Ω) :
    OracleCircuit.queries (i :: l) o = i.queryCount o + OracleCircuit.queries l o := by
  simp [OracleCircuit.queries]

theorem ocgates_cons {Ω : Type} [DecidableEq Ω] {arity : Ω → ℕ} {N : ℕ} (i : Instr Ω arity N)
    (l : OracleCircuit Ω arity N) :
    OracleCircuit.gates (i :: l) = i.gateCount + OracleCircuit.gates l := by
  simp [OracleCircuit.gates]

theorem coreL_queries {Ω : Type} [DecidableEq Ω] {arity : Ω → ℕ} (K : ℕ) (o : Ω) :
    OracleCircuit.queries (coreL K : OracleCircuit Ω arity (K + 2)) o = 0 := by
  unfold coreL
  simp only [ocqueries_append, mcxL_queries, ocqueries_cons]
  simp [OracleCircuit.queries, gZ, Instr.queryCount]

theorem coreL_gates {Ω : Type} [DecidableEq Ω] {arity : Ω → ℕ} (K : ℕ) :
    OracleCircuit.gates (coreL K : OracleCircuit Ω arity (K + 2)) ≤ 56 * (K + 1) + 1 := by
  unfold coreL
  simp only [ocgates_append, ocgates_cons]
  have h1 := mcxL_gates (xw1 K) (ww1 K) (Ω := Ω) (arity := arity) ((K + 1) / 2)
  have h2 := mcxL_gates (xw2 K) (ww2 K) (Ω := Ω) (arity := arity) (K - (K + 1) / 2 + 1)
  have h3 : OracleCircuit.gates ([] : OracleCircuit Ω arity (K + 2)) = 0 := rfl
  have h4 : (gZ (mw K (K + 1)) : Instr Ω arity (K + 2)).gateCount = 1 := rfl
  rw [h3, h4]
  omega

theorem phL_queries (o : QLSOracle) : OracleCircuit.queries (phL a n) o = 0 := by
  unfold phL
  simp only [ocqueries_append, flipsL_queries, coreL_queries, ocqueries_cons]
  simp [OracleCircuit.queries, gZ, Instr.queryCount]

theorem phL_gates : OracleCircuit.gates (phL a n) ≤ 58 * n + 236 := by
  unfold phL
  simp only [ocgates_append, flipsL_gates, ocgates_cons]
  have h1 := coreL_gates (Ω := QLSOracle) (arity := qlsArity a n) (1 + (2 + n))
  have h2 : (flipS n).length ≤ 1 + (2 + n) + 2 := by
    unfold flipS
    exact (List.length_filter_le _ _).trans (by simp)
  have h3 : OracleCircuit.gates ([] : QLSCircuit a n (1 + (2 + n) + 2)) = 0 := rfl
  have h4 : (gZ (mw (1 + (2 + n)) 0) : Instr QLSOracle (qlsArity a n) (1 + (2 + n) + 2)).gateCount = 1 := rfl
  rw [h3, h4]
  omega

theorem circ_queries_vec : OracleCircuit.queries (circ a n) .vec = 2 := by
  unfold circ
  rw [ocqueries_cons, ocqueries_append, ocqueries_cons, phL_queries]
  simp [OracleCircuit.queries, qInstr, Instr.queryCount]

theorem circ_queries_mat : OracleCircuit.queries (circ a n) .mat = 0 := by
  unfold circ
  rw [ocqueries_cons, ocqueries_append, ocqueries_cons, phL_queries]
  simp [OracleCircuit.queries, qInstr, Instr.queryCount]

theorem circ_gates : OracleCircuit.gates (circ a n) ≤ 300 * (n + 1) := by
  unfold circ
  rw [ocgates_cons, ocgates_append, ocgates_cons]
  have h1 := phL_gates a n
  have h2 : (qInstr a n true).gateCount = 0 := rfl
  have h3 : (qInstr a n false).gateCount = 0 := rfl
  have h4 : OracleCircuit.gates ([] : QLSCircuit a n (1 + (2 + n) + 2)) = 0 := rfl
  rw [h2, h3, h4]
  omega

end final2

/-! ### The controlled label flip `S°_e` -/

def a0 : Fin ((1 + 1) + 2) := ⟨0, by norm_num⟩
def b0 : Fin ((1 + 1) + 2) := ⟨1, by norm_num⟩

noncomputable def cSc : OracleCircuit Empty Empty.elim ((1 + 1) + 2) :=
  [g2 a0 b0 CNOTm CNOTm_unitary]

theorem cSc_gates : OracleCircuit.gates cSc = 1 := by
  simp [cSc, OracleCircuit.gates, g2_gateCount]

theorem q1_eq_iff (u v : Qubits 1) : u = v ↔ u 0 = v 0 :=
  ⟨fun h => h ▸ rfl, fun h => by rw [qubits1_eq u, qubits1_eq v, h]⟩

theorem cSc_impl : ImplementsClean (OracleCircuit.mat cSc fun o => o.elim)
    (ctrlMat (Matrix.of fun x y : Qubits 1 => if x = y then (0 : ℂ) else 1)) := by
  have hab : a0 ≠ b0 := by decide
  unfold cSc
  rw [ocmat_cons, ocmat_nil, one_mul, gCNOT_mat _ a0 b0 hab]
  intro x x' y
  obtain ⟨⟨c, z⟩, rfl⟩ := (Fin.appendEquiv 1 1).surjective x
  obtain ⟨⟨c', z'⟩, rfl⟩ := (Fin.appendEquiv 1 1).surjective x'
  simp only [appendEquiv_eq]
  rw [ctrlMat_apply]
  have key : cnotF a0 b0 (Fin.append (Fin.append c' z') (zeroBits 2)) =
      Fin.append (Fin.append c' (fun _ => xor (z' 0) (c' 0))) (zeroBits 2) := by
    unfold cnotF
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · rw [Subsingleton.elim k 0, Function.update_of_ne (by decide)]
        simp only [Fin.append_left]
      · rw [Subsingleton.elim k 0]
        rw [show Fin.castAdd 2 (Fin.natAdd 1 (0 : Fin 1)) = b0 from rfl, Function.update_self]
        rw [show b0 = Fin.castAdd 2 (Fin.natAdd 1 (0 : Fin 1)) from rfl,
          show a0 = Fin.castAdd 2 (Fin.castAdd 1 (0 : Fin 1)) from rfl]
        simp only [Fin.append_left, Fin.append_right]
    · rw [Function.update_of_ne (fun h => by
        have := congrArg Fin.val h; simp [b0] at this)]
      simp only [Fin.append_right]
  simp only [monoM, Matrix.of_apply, key, append_eq_append_iff, q1_eq_iff, Matrix.one_apply]
  by_cases hy : y = zeroBits 2
  · simp only [hy, and_true, if_true]
    generalize c 0 = p1
    generalize c' 0 = p2
    generalize z 0 = p3
    generalize z' 0 = p4
    cases p1 <;> cases p2 <;> cases p3 <;> cases p4 <;> simp
  · simp [hy]

/-! ### The catalyst identity `S_e(ξ ⊕ ξ) = R_e ξ ⊕ ξ` -/

theorem part1 {γ : Type} [Fintype γ] [DecidableEq γ] (e ξ : EuclideanSpace ℂ γ) :
    act (swapWork * privOracle (reflAbout e)) (embed2 ξ ξ) = embed2 (act (reflAbout e) ξ) ξ := by
  have hv : WithLp.ofLp (embed2 ξ ξ) = fun p => ξ p.2 := by
    funext p; simp [embed2]
  have h1 : privOracle (reflAbout e) *ᵥ (fun p : Fin 2 × γ => ξ p.2) =
      fun p => if p.1 = 0 then ξ p.2 else (reflAbout e *ᵥ WithLp.ofLp ξ) p.2 := by
    funext ⟨j, h⟩
    simp only [Matrix.mulVec, dotProduct, privOracle, Matrix.of_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]
    fin_cases j <;> simp [Matrix.one_apply]
  have h2 : ∀ w : Fin 2 × γ → ℂ, swapWork *ᵥ w = fun p => w (if p.1 = 0 then 1 else 0, p.2) := by
    intro w; funext ⟨j, h⟩
    simp only [Matrix.mulVec, dotProduct, swapWork, Matrix.of_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two]
    fin_cases j <;> simp
  ext ⟨i, g⟩
  simp only [act, hv]
  rw [← Matrix.mulVec_mulVec, h1, h2]
  fin_cases i <;> simp [embed2]

end P45

/-- Proposition 4.5 (input-reflection transducer), arXiv:2609.33686v1, pp. 15–16. -/
theorem solution :
    (∀ {γ : Type} [Fintype γ] [DecidableEq γ] (e ξ : EuclideanSpace ℂ γ),
        act (swapWork * privOracle (reflAbout e)) (embed2 ξ ξ) = embed2 (act (reflAbout e) ξ) ξ) ∧
    (∃ C : ℕ, ∀ d a : ℕ, 1 ≤ d →
      ∃ (r : ℕ) (c : QLSCircuit a (Nat.clog 2 d) ((1 + (2 + Nat.clog 2 d)) + r))
        (cS : OracleCircuit Empty Empty.elim ((1 + 1) + r)),
        r ≤ C ∧ c.queries .vec = 2 ∧ c.queries .mat = 0 ∧ c.gates ≤ C * (Nat.clog 2 d + 1) ∧
        cS.gates ≤ C ∧
        ImplementsClean (cS.mat fun o => o.elim)
          (ctrlMat (Matrix.of fun x y : Qubits 1 => if x = y then (0 : ℂ) else 1)) ∧
        ∀ (b : EuclideanSpace ℂ (Fin d))
          (UA : Matrix (Qubits a × Qubits (Nat.clog 2 d)) (Qubits a × Qubits (Nat.clog 2 d)) ℂ)
          (Ub : Matrix (Qubits (Nat.clog 2 d)) (Qubits (Nat.clog 2 d)) ℂ),
          ‖b‖ = 1 → IsStatePrepOn (dataEmb d) Ub b →
            ImplementsClean (c.mat (qlsOrc UA Ub))
              (ctrlMat (reflAbout (embedVec (gdEmb d) (inputE b))))) := by
  refine ⟨fun e ξ => P45.part1 e ξ, 300, fun d a _ => ?_⟩
  refine ⟨2, P45.circ a (Nat.clog 2 d), P45.cSc, by norm_num, P45.circ_queries_vec a _,
    P45.circ_queries_mat a _, P45.circ_gates a _, by rw [P45.cSc_gates]; norm_num, P45.cSc_impl, ?_⟩
  intro b UA Ub _ hU
  exact P45.circ_implClean a d b UA Ub hU
