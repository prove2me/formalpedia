-- Prove2me | solution 1 for ConstOverheadCompile.Main.Supplement.phase_halving_four_T
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-07T08:24:13.694165+00:00
-- url     : https://prove2.me/submissions/09c66642-4e80-46cf-98e3-1bdc2bde67ad

import Mathlib
import Definitions.hex_40.hex_e3.Def_ConstOverheadCompile_Main_Supplement_HalvingQuery

open scoped Kronecker Matrix MatrixOrder ComplexOrder

section PHShared
def t9_ket0Anc (a : ℕ) : QAlgorithms.Qubits a → ℂ :=
  fun z => if z = (fun _ => false) then 1 else 0

def t9_tensorAncVec {n a m_ref : ℕ} (χ : QAlgorithms.Qubits a → ℂ)
    (ρ : Matrix (Fin m_ref × QAlgorithms.Qubits n) (Fin m_ref × QAlgorithms.Qubits n) ℂ) :
    Matrix (Fin m_ref × QAlgorithms.Qubits (n + a)) (Fin m_ref × QAlgorithms.Qubits (n + a)) ℂ :=
  Matrix.of fun p₁ p₂ =>
    ρ (p₁.1, fun i => p₁.2 (Fin.castAdd a i)) (p₂.1, fun i => p₂.2 (Fin.castAdd a i)) *
      χ (fun j => p₁.2 (Fin.natAdd n j)) * star (χ (fun j => p₂.2 (Fin.natAdd n j)))

def t9_partialTraceAnc {n a m_ref : ℕ}
    (σ : Matrix (Fin m_ref × QAlgorithms.Qubits (n + a))
      (Fin m_ref × QAlgorithms.Qubits (n + a)) ℂ) :
    Matrix (Fin m_ref × QAlgorithms.Qubits n) (Fin m_ref × QAlgorithms.Qubits n) ℂ :=
  Matrix.of fun p₁ p₂ =>
    ∑ j : QAlgorithms.Qubits a, σ (p₁.1, Fin.append p₁.2 j) (p₂.1, Fin.append p₂.2 j)

noncomputable def t9_productAncVec {L M : ℕ} (α : Fin L → ℝ)
    (z : QAlgorithms.Qubits (L + M)) : ℂ :=
  (∏ i : Fin L, ConstOverheadCompile.Main.resourceVec (α i) (z (Fin.castAdd M i))) *
    (∏ j : Fin M, ConstOverheadCompile.Main.basisVec false (z (Fin.natAdd L j)))

def t9_liftAncCircuit {S : Set QAlgorithms.Gate} (n : ℕ) {a : ℕ}
    (c : QAlgorithms.Circuit S a) : QAlgorithms.Circuit S (n + a) :=
  c.map fun g => ⟨g.gate, g.mem, g.wires.trans ⟨Fin.natAdd n, Fin.natAdd_injective a n⟩⟩

def t9_prependCircuit {S : Set QAlgorithms.Gate} {N : ℕ}
    (c : QAlgorithms.Circuit S N)
    (B : ConstOverheadCompile.Main.AdaptiveCircuit S N) :
    ConstOverheadCompile.Main.AdaptiveCircuit S N :=
  c.foldr ConstOverheadCompile.Main.AdaptiveCircuit.gate B

def t9_setWire {N : ℕ} (q : Fin N) (b : Bool) (x : QAlgorithms.Qubits N) :
    QAlgorithms.Qubits N :=
  Function.update x q b

def t9_traceAndSetWire {N m_ref : ℕ} (q : Fin N) (v : Bool → ℂ)
    (σ : Matrix (Fin m_ref × QAlgorithms.Qubits N) (Fin m_ref × QAlgorithms.Qubits N) ℂ) :
    Matrix (Fin m_ref × QAlgorithms.Qubits N) (Fin m_ref × QAlgorithms.Qubits N) ℂ :=
  Matrix.of fun p₁ p₂ =>
    (∑ b : Bool, σ (p₁.1, t9_setWire q b p₁.2) (p₂.1, t9_setWire q b p₂.2)) *
      v (p₁.2 q) * star (v (p₂.2 q))

def t9_HasPureWire {N m_ref : ℕ} (q : Fin N) (v : Bool → ℂ)
    (σ : Matrix (Fin m_ref × QAlgorithms.Qubits N) (Fin m_ref × QAlgorithms.Qubits N) ℂ) : Prop :=
  t9_traceAndSetWire q v σ = σ

def t9_unitConj {N m_ref : ℕ} (U : Matrix (QAlgorithms.Qubits N) (QAlgorithms.Qubits N) ℂ)
    (σ : Matrix (Fin m_ref × QAlgorithms.Qubits N) (Fin m_ref × QAlgorithms.Qubits N) ℂ) :
    Matrix (Fin m_ref × QAlgorithms.Qubits N) (Fin m_ref × QAlgorithms.Qubits N) ℂ :=
  ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ U) * σ *
    ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ U)ᴴ

noncomputable def t9_rotOnWire {N : ℕ} (θ : ℝ) (q : Fin N) :
    Matrix (QAlgorithms.Qubits N) (QAlgorithms.Qubits N) ℂ :=
  QAlgorithms.embedOp (QAlgorithms.Gate.ofMatrix1 (ConstOverheadCompile.Main.rot θ)).mat
    (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N)

theorem t9_cnot_mem_cliffordT :
    QAlgorithms.Gate.ofMatrix2 QAlgorithms.cnot ∈ ConstOverheadCompile.Main.CliffordT := by
  simp [ConstOverheadCompile.Main.CliffordT]

theorem t9_prependCircuit_maxGates {S : Set QAlgorithms.Gate} {N : ℕ}
    (c : QAlgorithms.Circuit S N)
    (B : ConstOverheadCompile.Main.AdaptiveCircuit S N) :
    (t9_prependCircuit c B).maxGates = c.size + B.maxGates := by
  induction c with
  | nil => simp [t9_prependCircuit, QAlgorithms.Circuit.size]
  | cons g cs ih =>
      simp only [t9_prependCircuit, List.foldr_cons,
        ConstOverheadCompile.Main.AdaptiveCircuit.maxGates]
      rw [← t9_prependCircuit, ih]
      simp only [QAlgorithms.Circuit.size, List.length_cons]
      omega

theorem t9_liftAncCircuit_size {S : Set QAlgorithms.Gate} (n : ℕ) {a : ℕ}
    (c : QAlgorithms.Circuit S a) :
    (t9_liftAncCircuit n c).size = c.size := by
  simp [t9_liftAncCircuit, QAlgorithms.Circuit.size]

end PHShared

section PHHelpers
open QAlgorithms ConstOverheadCompile.Main

/-! ### Norm-square identities -/

private theorem norm_sq_basisVec_aux (b : Bool) :
    ‖basisVec b false‖ ^ 2 + ‖basisVec b true‖ ^ 2 = 1 := by
  cases b <;> simp [basisVec]

private theorem norm_sq_plusVec_aux :
    ‖plusVec false‖ ^ 2 + ‖plusVec true‖ ^ 2 = 1 := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  simp only [plusVec, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  rw [inv_pow, Real.sq_sqrt h2]
  norm_num

private theorem resourceVec_false (θ : ℝ) :
    resourceVec θ false = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  simp [resourceVec, rot, plusVec, Matrix.mulVec, dotProduct]

private theorem resourceVec_true (θ : ℝ) :
    resourceVec θ true = Complex.exp ((θ : ℂ) * Complex.I) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  simp [resourceVec, rot, plusVec, Matrix.mulVec, dotProduct]

private theorem norm_sq_resourceVec_aux (θ : ℝ) :
    ‖resourceVec θ false‖ ^ 2 + ‖resourceVec θ true‖ ^ 2 = 1 := by
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  rw [resourceVec_false, resourceVec_true]
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
  rw [inv_pow, Real.sq_sqrt h2]
  norm_num

private theorem sum_bool_mul_star {v : Bool → ℂ} (hv : ‖v false‖ ^ 2 + ‖v true‖ ^ 2 = 1) :
    (∑ b : Bool, v b * star (v b)) = 1 := by
  rw [Fintype.sum_bool]
  have hmul : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    change z * starRingEnd ℂ z = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hmul (v false), hmul (v true), ← Complex.ofReal_add, add_comm, hv, Complex.ofReal_one]

/-! ### Wire manipulation and pure-wire lemmas -/

private theorem setWire_self {N : ℕ} (q : Fin N) (b : Bool) (x : Qubits N) :
    t9_setWire q b x q = b := by
  dsimp only [t9_setWire]
  exact Function.update_self q b x

private theorem setWire_of_ne {N : ℕ} {q a : Fin N} (h : a ≠ q) (b : Bool) (x : Qubits N) :
    t9_setWire q b x a = x a := by
  dsimp only [t9_setWire]
  exact Function.update_of_ne h b x

private theorem setWire_idem {N : ℕ} (q : Fin N) (b b' : Bool) (x : Qubits N) :
    t9_setWire q b (t9_setWire q b' x) = t9_setWire q b x := by
  funext a
  by_cases ha : a = q <;> simp [t9_setWire, ha]

private theorem setWire_comm {N : ℕ} {q q' : Fin N} (h : q ≠ q') (b b' : Bool) (x : Qubits N) :
    t9_setWire q b (t9_setWire q' b' x) = t9_setWire q' b' (t9_setWire q b x) := by
  funext a
  by_cases haq : a = q
  · subst haq; simp [t9_setWire, h]
  · by_cases haq' : a = q'
    · subst haq'; simp [t9_setWire, h.symm]
    · simp [t9_setWire, haq, haq']

private theorem setWire_eq_self {N : ℕ} (q : Fin N) (x : Qubits N) :
    t9_setWire q (x q) x = x := by
  dsimp only [t9_setWire]
  exact Function.update_eq_self q x

private def swapBit {N : ℕ} (q : Fin N) (c d : Bool) (x : Qubits N) : Qubits N :=
  t9_setWire q (if x q = c then d else if x q = d then c else x q) x

private theorem swapBit_invol {N : ℕ} (q : Fin N) (c d : Bool) (x : Qubits N) :
    swapBit q c d (swapBit q c d x) = x := by
  funext a
  by_cases ha : a = q
  · subst ha
    cases hx : x a <;> cases c <;> cases d <;> simp [swapBit, setWire_self, hx]
  · simp [swapBit, setWire_of_ne ha]

private theorem swapBit_apply_of_ne {N : ℕ} {q a : Fin N} (h : a ≠ q) (c d : Bool) (x : Qubits N) :
    swapBit q c d x a = x a :=
  setWire_of_ne h _ x

private theorem swapBit_apply_eq_iff {N : ℕ} (q : Fin N) (c d : Bool) (x : Qubits N) :
    swapBit q c d x q = d ↔ x q = c := by
  simp only [swapBit, setWire_self]
  cases hxc : x q <;> cases hc : c <;> cases hd : d <;> simp

private theorem setWire_swapBit_of_eq {N : ℕ} (q : Fin N) (c d : Bool) {x : Qubits N}
    (hx : x q = c) :
    t9_setWire q c (swapBit q c d x) = x := by
  funext a
  by_cases ha : a = q
  · subst ha; simp [setWire_self, hx]
  · simp [setWire_of_ne ha, swapBit_apply_of_ne ha]

private theorem hasPureWire_traceAndSet_self_aux {N m_ref : ℕ} (q : Fin N) (v : Bool → ℂ)
    (hv : ‖v false‖ ^ 2 + ‖v true‖ ^ 2 = 1)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    t9_HasPureWire q v (t9_traceAndSetWire q v σ) := by
  ext p₁ p₂
  simp only [t9_traceAndSetWire, Matrix.of_apply, setWire_self, setWire_idem]
  have hsum : (∑ b : Bool, (∑ b' : Bool, σ (p₁.1, t9_setWire q b' p₁.2) (p₂.1, t9_setWire q b' p₂.2)) *
      v b * star (v b)) =
      (∑ b' : Bool, σ (p₁.1, t9_setWire q b' p₁.2) (p₂.1, t9_setWire q b' p₂.2)) *
        (∑ b : Bool, v b * star (v b)) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [hsum, sum_bool_mul_star hv, mul_one]

private theorem hasPureWire_traceAndSet_other_aux {N m_ref : ℕ} {q q' : Fin N} (hq : q ≠ q')
    (v u : Bool → ℂ)
    {σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ}
    (hσ : t9_HasPureWire q' u σ) :
    t9_HasPureWire q' u (t9_traceAndSetWire q v σ) := by
  ext p₁ p₂
  simp only [t9_traceAndSetWire, Matrix.of_apply, setWire_of_ne hq]
  have h1 : ∀ b b' : Bool,
      σ (p₁.1, t9_setWire q b (t9_setWire q' b' p₁.2))
        (p₂.1, t9_setWire q b (t9_setWire q' b' p₂.2)) =
      σ (p₁.1, t9_setWire q' b' (t9_setWire q b p₁.2))
        (p₂.1, t9_setWire q' b' (t9_setWire q b p₂.2)) := by
    intro b b'
    rw [setWire_comm hq, setWire_comm hq]
  simp_rw [h1, ← Finset.sum_mul]
  have h2 : ∀ b : Bool,
      (∑ b' : Bool, σ (p₁.1, t9_setWire q' b' (t9_setWire q b p₁.2))
        (p₂.1, t9_setWire q' b' (t9_setWire q b p₂.2))) *
          u (p₁.2 q') * star (u (p₂.2 q')) =
      σ (p₁.1, t9_setWire q b p₁.2) (p₂.1, t9_setWire q b p₂.2) := by
    intro b
    have := congrFun (congrFun hσ (p₁.1, t9_setWire q b p₁.2)) (p₂.1, t9_setWire q b p₂.2)
    simpa [t9_traceAndSetWire, setWire_of_ne hq.symm] using this
  have hsum : (∑ x : Bool, (∑ y : Bool, σ (p₁.1, t9_setWire q' x (t9_setWire q y p₁.2))
        (p₂.1, t9_setWire q' x (t9_setWire q y p₂.2)))) *
      v (p₁.2 q) * star (v (p₂.2 q)) * u (p₁.2 q') * star (u (p₂.2 q')) =
      (∑ y : Bool, (∑ x : Bool, σ (p₁.1, t9_setWire q' x (t9_setWire q y p₁.2))
        (p₂.1, t9_setWire q' x (t9_setWire q y p₂.2))) * u (p₁.2 q') * star (u (p₂.2 q'))) *
      v (p₁.2 q) * star (v (p₂.2 q)) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun b' _ => by ring))
  rw [hsum]
  simp_rw [h2]

private theorem hasPureWire_tensorAncVec_of_factor {n a m_ref : ℕ}
    (k : Fin a) (v : Bool → ℂ) (hv : ‖v false‖ ^ 2 + ‖v true‖ ^ 2 = 1)
    (χ : Qubits a → ℂ) (rest : Qubits a → ℂ)
    (hχ : ∀ z, χ z = v (z k) * rest z)
    (hrest : ∀ b z, rest (t9_setWire k b z) = rest z)
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) :
    t9_HasPureWire (Fin.natAdd n k) v (t9_tensorAncVec χ ρ) := by
  ext p₁ p₂
  simp only [t9_traceAndSetWire, t9_tensorAncVec, Matrix.of_apply]
  have hcast : ∀ b (x : Qubits (n + a)) (i : Fin n),
      t9_setWire (Fin.natAdd n k) b x (Fin.castAdd a i) = x (Fin.castAdd a i) := by
    intro b x i
    apply setWire_of_ne
    intro heq
    have := congrArg Fin.val heq
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  have hnat : ∀ b (x : Qubits (n + a)),
      (fun j : Fin a => t9_setWire (Fin.natAdd n k) b x (Fin.natAdd n j)) =
        t9_setWire k b (fun j : Fin a => x (Fin.natAdd n j)) := by
    intro b x
    funext j
    by_cases hjk : j = k
    · subst hjk; simp [setWire_self]
    · have hne : Fin.natAdd n j ≠ Fin.natAdd n k := fun h => hjk (Fin.natAdd_injective a n h)
      simp [setWire_of_ne hne, setWire_of_ne hjk]
  have hterm : ∀ b : Bool,
      ρ (p₁.1, fun i => t9_setWire (Fin.natAdd n k) b p₁.2 (Fin.castAdd a i))
          (p₂.1, fun i => t9_setWire (Fin.natAdd n k) b p₂.2 (Fin.castAdd a i)) *
        χ (fun j => t9_setWire (Fin.natAdd n k) b p₁.2 (Fin.natAdd n j)) *
        star (χ (fun j => t9_setWire (Fin.natAdd n k) b p₂.2 (Fin.natAdd n j))) =
      (ρ (p₁.1, fun i => p₁.2 (Fin.castAdd a i)) (p₂.1, fun i => p₂.2 (Fin.castAdd a i)) *
        rest (fun j => p₁.2 (Fin.natAdd n j)) *
        star (rest (fun j => p₂.2 (Fin.natAdd n j)))) *
        (v b * star (v b)) := by
    intro b
    simp_rw [hcast, hnat, hχ, setWire_self, hrest, star_mul']
    ring
  simp_rw [hterm, ← Finset.mul_sum, sum_bool_mul_star hv, mul_one]
  rw [hχ (fun j => p₁.2 (Fin.natAdd n j)), hχ (fun j => p₂.2 (Fin.natAdd n j))]
  simp only [star_mul']
  ring

private theorem hasPureWire_productAncVec_left_aux {n L M m_ref : ℕ} (α : Fin L → ℝ)
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) (i : Fin L) :
    t9_HasPureWire (Fin.natAdd n (Fin.castAdd M i)) (resourceVec (α i))
      (t9_tensorAncVec (t9_productAncVec α) ρ) := by
  let rest : Qubits (L + M) → ℂ := fun z =>
    (∏ i' ∈ Finset.univ.erase i, resourceVec (α i') (z (Fin.castAdd M i'))) *
      (∏ j : Fin M, basisVec false (z (Fin.natAdd L j)))
  refine hasPureWire_tensorAncVec_of_factor (Fin.castAdd M i) (resourceVec (α i))
    (norm_sq_resourceVec_aux (α i)) (t9_productAncVec α) rest ?_ ?_ ρ
  · intro z
    dsimp only [t9_productAncVec, rest]
    rw [← Finset.mul_prod_erase Finset.univ (fun i' => resourceVec (α i') (z (Fin.castAdd M i')))
      (Finset.mem_univ i)]
    ring
  · intro b z
    dsimp only [rest]
    congr 1
    · refine Finset.prod_congr rfl (fun i' hi' => ?_)
      have hne : Fin.castAdd M i' ≠ Fin.castAdd M i := by
        intro h
        apply (Finset.mem_erase.1 hi').1
        exact Fin.ext (by simpa using congrArg Fin.val h)
      rw [setWire_of_ne hne]
    · refine Finset.prod_congr rfl (fun j _ => ?_)
      have hne : Fin.natAdd L j ≠ Fin.castAdd M i := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
      rw [setWire_of_ne hne]

private theorem hasPureWire_productAncVec_right_aux {n L M m_ref : ℕ} (α : Fin L → ℝ)
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) (j : Fin M) :
    t9_HasPureWire (Fin.natAdd n (Fin.natAdd L j)) (basisVec false)
      (t9_tensorAncVec (t9_productAncVec α) ρ) := by
  let rest : Qubits (L + M) → ℂ := fun z =>
    (∏ i : Fin L, resourceVec (α i) (z (Fin.castAdd M i))) *
      (∏ j' ∈ Finset.univ.erase j, basisVec false (z (Fin.natAdd L j')))
  refine hasPureWire_tensorAncVec_of_factor (Fin.natAdd L j) (basisVec false)
    (norm_sq_basisVec_aux false) (t9_productAncVec α) rest ?_ ?_ ρ
  · intro z
    dsimp only [t9_productAncVec, rest]
    rw [← Finset.mul_prod_erase Finset.univ (fun j' => basisVec false (z (Fin.natAdd L j')))
      (Finset.mem_univ j)]
    ring
  · intro b z
    dsimp only [rest]
    congr 1
    · refine Finset.prod_congr rfl (fun i _ => ?_)
      have hne : Fin.castAdd M i ≠ Fin.natAdd L j := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        omega
      rw [setWire_of_ne hne]
    · refine Finset.prod_congr rfl (fun j' hj' => ?_)
      have hne : Fin.natAdd L j' ≠ Fin.natAdd L j := by
        intro h
        apply (Finset.mem_erase.1 hj').1
        exact Fin.natAdd_injective M L h
      rw [setWire_of_ne hne]

/-! ### Unitary conjugation and traceAndSetWire commutation -/

private theorem t9_unitConj_apply {N m_ref : ℕ}
    (U : Matrix (Qubits N) (Qubits N) ℂ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ)
    (r₁ r₂ : Fin m_ref) (y₁ y₂ : Qubits N) :
    t9_unitConj U σ (r₁, y₁) (r₂, y₂) =
      ∑ x₁ : Qubits N, ∑ x₂ : Qubits N,
        U y₁ x₁ * σ (r₁, x₁) (r₂, x₂) * star (U y₂ x₂) := by
  simp only [t9_unitConj, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, star_mul']
  rw [Finset.sum_comm]
  have h1 : (∑ x₂ : Qubits N, ∑ r'' : Fin m_ref,
      (∑ r' : Fin m_ref, ∑ x₁ : Qubits N,
        (if r₁ = r' then 1 else 0) * U y₁ x₁ * σ (r', x₁) (r'', x₂)) *
        (star (if r₂ = r'' then (1 : ℂ) else 0) * star (U y₂ x₂))) =
      ∑ x₂ : Qubits N,
        (∑ x₁ : Qubits N, U y₁ x₁ * σ (r₁, x₁) (r₂, x₂)) * star (U y₂ x₂) := by
    refine Finset.sum_congr rfl (fun x₂ _ => ?_)
    rw [Fintype.sum_eq_single r₂ (fun r'' hr'' => by simp [hr''.symm])]
    simp only [↓reduceIte, star_one, one_mul]
    congr 1
    rw [Fintype.sum_eq_single r₁ (fun r' hr' => by simp [hr'.symm])]
    simp
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x₁ _ => ?_)
  rw [Finset.sum_mul]

private theorem t9_unitConj_mul {N m_ref : ℕ}
    (A B : Matrix (Qubits N) (Qubits N) ℂ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    t9_unitConj A (t9_unitConj B σ) = t9_unitConj (A * B) σ := by
  simp only [t9_unitConj]
  have hk : ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ (A * B)) =
      ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ A) *
      ((1 : Matrix (Fin m_ref) (Fin m_ref) ℂ) ⊗ₖ B) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rw [hk, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private theorem embedOp_swapBit_eq {k N : ℕ}
    (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin N) {q : Fin N}
    (hq : q ∉ Set.range w) (b : Bool) (y x : Qubits N) :
    embedOp M w y x = embedOp M w (t9_setWire q b y) (swapBit q (y q) b x) := by
  have hcomp_y : (t9_setWire q b y) ∘ w = y ∘ w := by
    funext i
    dsimp only [Function.comp_apply]
    exact setWire_of_ne (fun h => hq ⟨i, h⟩) b y
  by_cases hxy : x q = y q
  · have hswap : swapBit q (y q) b x = t9_setWire q b x := by
      simp [swapBit, hxy]
    have hcomp_x : (t9_setWire q b x) ∘ w = x ∘ w := by
      funext i
      dsimp only [Function.comp_apply]
      exact setWire_of_ne (fun h => hq ⟨i, h⟩) b x
    rw [hswap]
    simp only [embedOp, Matrix.of_apply, hcomp_y, hcomp_x]
    congr 1
    apply propext
    constructor
    · intro h a ha
      by_cases haq : a = q
      · subst haq; simp [setWire_self]
      · simp [setWire_of_ne haq, h a ha]
    · intro h a ha
      by_cases haq : a = q
      · subst haq; exact hxy.symm
      · have := h a ha
        simpa [setWire_of_ne haq] using this
  · have h1 : embedOp M w y x = 0 := by
      simp only [embedOp, Matrix.of_apply]
      rw [if_neg (fun h => hxy (h q hq).symm)]
    have h2 : embedOp M w (t9_setWire q b y) (swapBit q (y q) b x) = 0 := by
      simp only [embedOp, Matrix.of_apply]
      rw [if_neg]
      intro h
      have hq' := h q hq
      rw [setWire_self] at hq'
      have hx' : swapBit q (y q) b x q = b := hq'.symm
      rw [swapBit_apply_eq_iff] at hx'
      exact hxy hx'
    rw [h1, h2]

private theorem traceAndSetWire_unitConj_embedOp_aux {k N m_ref : ℕ}
    (M : Matrix (Qubits k) (Qubits k) ℂ) (w : Fin k ↪ Fin N) {q : Fin N}
    (hq : q ∉ Set.range w) (v : Bool → ℂ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    t9_unitConj (embedOp M w) (t9_traceAndSetWire q v σ) =
      t9_traceAndSetWire q v (t9_unitConj (embedOp M w) σ) := by
  ext p₁ p₂
  rcases p₁ with ⟨r₁, y₁⟩
  rcases p₂ with ⟨r₂, y₂⟩
  rw [t9_unitConj_apply]
  simp only [t9_traceAndSetWire, Matrix.of_apply, t9_unitConj_apply]
  have hleft : (∑ x₁ : Qubits N, ∑ x₂ : Qubits N,
      embedOp M w y₁ x₁ *
        ((∑ b : Bool, σ (r₁, t9_setWire q b x₁) (r₂, t9_setWire q b x₂)) *
          v (x₁ q) * star (v (x₂ q))) *
        star (embedOp M w y₂ x₂)) =
      (∑ b : Bool, ∑ x₁ : Qubits N, ∑ x₂ : Qubits N,
        embedOp M w y₁ x₁ * σ (r₁, t9_setWire q b x₁) (r₂, t9_setWire q b x₂) *
          star (embedOp M w y₂ x₂)) *
        v (y₁ q) * star (v (y₂ q)) := by
    have hterm : ∀ x₁ x₂ : Qubits N,
        embedOp M w y₁ x₁ *
          ((∑ b : Bool, σ (r₁, t9_setWire q b x₁) (r₂, t9_setWire q b x₂)) *
            v (x₁ q) * star (v (x₂ q))) *
          star (embedOp M w y₂ x₂) =
        ∑ b : Bool,
          (embedOp M w y₁ x₁ * σ (r₁, t9_setWire q b x₁) (r₂, t9_setWire q b x₂) *
            star (embedOp M w y₂ x₂)) *
            v (y₁ q) * star (v (y₂ q)) := by
      intro x₁ x₂
      by_cases hx₁ : x₁ q = y₁ q
      · by_cases hx₂ : x₂ q = y₂ q
        · rw [hx₁, hx₂]
          simp only [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun b _ => by ring)
        · have h0 : embedOp M w y₂ x₂ = 0 := by
            simp only [embedOp, Matrix.of_apply]
            exact if_neg (fun h => hx₂ (h q hq).symm)
          simp [h0]
      · have h0 : embedOp M w y₁ x₁ = 0 := by
          simp only [embedOp, Matrix.of_apply]
          exact if_neg (fun h => hx₁ (h q hq).symm)
        simp [h0]
    simp_rw [hterm]
    rw [Finset.sum_congr rfl (fun x₁ _ => Finset.sum_comm)]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul]
  rw [hleft]
  congr 2
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have reindex : ∀ (f : Qubits N → Qubits N → ℂ),
      (∑ x₁ : Qubits N, ∑ x₂ : Qubits N, f x₁ x₂) =
        ∑ x₁ : Qubits N, ∑ x₂ : Qubits N, f (swapBit q (y₁ q) b x₁) (swapBit q (y₂ q) b x₂) := by
    intro f
    refine Fintype.sum_equiv
      ⟨swapBit q (y₁ q) b, swapBit q (y₁ q) b, swapBit_invol q (y₁ q) b, swapBit_invol q (y₁ q) b⟩
      _ _ (fun x₁ => ?_)
    refine Fintype.sum_equiv
      ⟨swapBit q (y₂ q) b, swapBit q (y₂ q) b, swapBit_invol q (y₂ q) b, swapBit_invol q (y₂ q) b⟩
      _ _ (fun x₂ => ?_)
    dsimp only [Equiv.coe_fn_mk]
    rw [swapBit_invol, swapBit_invol]
  rw [reindex (fun x₁ x₂ =>
    embedOp M w (t9_setWire q b y₁) x₁ * σ (r₁, x₁) (r₂, x₂) *
      star (embedOp M w (t9_setWire q b y₂) x₂))]
  refine Finset.sum_congr rfl (fun x₁ _ => Finset.sum_congr rfl (fun x₂ _ => ?_))
  rw [← embedOp_swapBit_eq M w hq b y₁ x₁, ← embedOp_swapBit_eq M w hq b y₂ x₂]
  by_cases hx₁ : x₁ q = y₁ q
  · by_cases hx₂ : x₂ q = y₂ q
    · have hs₁ : t9_setWire q b x₁ = swapBit q (y₁ q) b x₁ := by simp [swapBit, hx₁]
      have hs₂ : t9_setWire q b x₂ = swapBit q (y₂ q) b x₂ := by simp [swapBit, hx₂]
      rw [hs₁, hs₂]
    · have h0 : embedOp M w y₂ x₂ = 0 := by
        simp only [embedOp, Matrix.of_apply]
        exact if_neg (fun h => hx₂ (h q hq).symm)
      simp [h0]
  · have h0 : embedOp M w y₁ x₁ = 0 := by
      simp only [embedOp, Matrix.of_apply]
      exact if_neg (fun h => hx₁ (h q hq).symm)
    simp [h0]

private theorem proj_eq_embedOp {N : ℕ} (q : Fin N) (b : Bool) :
    AdaptiveCircuit.proj q b =
      embedOp (Matrix.diagonal fun a : Qubits 1 => if a 0 = b then 1 else 0)
        (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) := by
  ext y z
  simp only [AdaptiveCircuit.proj, embedOp, Matrix.diagonal_apply, Matrix.of_apply]
  have hw0 : (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) 0 = q := rfl
  by_cases hyz : y = z
  · subst hyz
    simp [hw0]
  · rw [if_neg hyz]
    by_cases h1 : ∀ a : Fin N, a ∉ Set.range
        (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) → y a = z a
    · rw [if_pos h1]
      by_cases h2 : y ∘ (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) =
          z ∘ (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N)
      · exfalso; apply hyz; funext a
        by_cases ha : a = q
        · subst ha; simpa [hw0] using congrFun h2 0
        · exact h1 a (by rintro ⟨i, hi⟩; exact ha hi.symm)
      · rw [if_neg h2]
    · rw [if_neg h1]

private theorem traceAndSetWire_unitConj_proj_aux {N m_ref : ℕ} {q' q : Fin N} (hq : q ≠ q')
    (b : Bool) (v : Bool → ℂ)
    (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ) :
    t9_unitConj (AdaptiveCircuit.proj q' b) (t9_traceAndSetWire q v σ) =
      t9_traceAndSetWire q v (t9_unitConj (AdaptiveCircuit.proj q' b) σ) := by
  rw [proj_eq_embedOp]
  apply traceAndSetWire_unitConj_embedOp_aux
  rintro ⟨i, hi⟩
  exact hq hi.symm

private theorem partialTraceAnc_traceAndSetWire_aux {n a m_ref : ℕ} (u : Fin a) (v : Bool → ℂ)
    (hv : ‖v false‖ ^ 2 + ‖v true‖ ^ 2 = 1)
    (σ : Matrix (Fin m_ref × Qubits (n + a)) (Fin m_ref × Qubits (n + a)) ℂ) :
    t9_partialTraceAnc (t9_traceAndSetWire (Fin.natAdd n u) v σ) = t9_partialTraceAnc σ := by
  ext p₁ p₂
  simp only [t9_partialTraceAnc, t9_traceAndSetWire, Matrix.of_apply]
  have happend_set : ∀ (p : Qubits n) (j : Qubits a) (b : Bool),
      t9_setWire (Fin.natAdd n u) b (Fin.append p j) = Fin.append p (t9_setWire u b j) := by
    intro p j b
    funext k
    rcases lt_or_ge k.val n with hlt | hge
    · let i : Fin n := ⟨k.val, hlt⟩
      have hk : k = Fin.castAdd a i := Fin.ext rfl
      have hne : k ≠ Fin.natAdd n u := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      rw [setWire_of_ne hne, hk, Fin.append_left, Fin.append_left]
    · have hk : k = Fin.natAdd n ⟨k.val - n, by omega⟩ := by
        ext; simp; omega
      rw [hk]
      by_cases hju : (⟨k.val - n, by omega⟩ : Fin a) = u
      · rw [hju, setWire_self, Fin.append_right, setWire_self]
      · have hne : Fin.natAdd n ⟨k.val - n, by omega⟩ ≠ Fin.natAdd n u :=
          fun h => hju (Fin.natAdd_injective a n h)
        rw [setWire_of_ne hne, Fin.append_right, Fin.append_right, setWire_of_ne hju]
  have happend_at : ∀ (p : Qubits n) (j : Qubits a),
      Fin.append p j (Fin.natAdd n u) = j u := fun p j => Fin.append_right p j u
  simp_rw [happend_set, happend_at]
  let G : Qubits a → ℂ := fun j => σ (p₁.1, Fin.append p₁.2 j) (p₂.1, Fin.append p₂.2 j)
  change (∑ j : Qubits a, (∑ b : Bool, G (t9_setWire u b j)) * v (j u) * star (v (j u))) =
    ∑ j : Qubits a, G j
  have hsplit : ∀ b : Bool,
      (∑ j : Qubits a, G (t9_setWire u b j) * (v (j u) * star (v (j u)))) =
        ∑ j' : Qubits a, if j' u = b then G j' else 0 := by
    intro b
    have hsplit_c : (∑ j : Qubits a, G (t9_setWire u b j) * (v (j u) * star (v (j u)))) =
        ∑ c : Bool, (v c * star (v c)) *
          (∑ j : Qubits a, if j u = c then G (t9_setWire u b j) else 0) := by
      have h1 : ∀ j : Qubits a,
          G (t9_setWire u b j) * (v (j u) * star (v (j u))) =
            ∑ c : Bool, (v c * star (v c)) * (if j u = c then G (t9_setWire u b j) else 0) := by
        intro j
        rw [Fintype.sum_bool]
        cases hj : j u <;> simp [mul_comm]
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun c _ => by rw [Finset.mul_sum])
    rw [hsplit_c]
    have hconst : ∀ c : Bool,
        (∑ j : Qubits a, if j u = c then G (t9_setWire u b j) else 0) =
          ∑ j' : Qubits a, if j' u = b then G j' else 0 := by
      intro c
      rw [Fintype.sum_equiv
        ⟨swapBit u c b, swapBit u c b, swapBit_invol u c b, swapBit_invol u c b⟩
        _ (fun j' => if j' u = b then G j' else 0)]
      intro j
      dsimp only [Equiv.coe_fn_mk]
      by_cases hj : j u = c
      · have hj' : swapBit u c b j u = b := (swapBit_apply_eq_iff u c b j).2 hj
        have hset : t9_setWire u b j = swapBit u c b j := by simp [swapBit, hj]
        simp [hj, hj', hset]
      · have hj' : swapBit u c b j u ≠ b := fun h => hj ((swapBit_apply_eq_iff u c b j).1 h)
        simp [hj, hj']
    simp_rw [hconst, ← Finset.sum_mul, sum_bool_mul_star hv, one_mul]
  calc
    (∑ j : Qubits a, (∑ b : Bool, G (t9_setWire u b j)) * v (j u) * star (v (j u)))
      = ∑ b : Bool, ∑ j : Qubits a, G (t9_setWire u b j) * (v (j u) * star (v (j u))) := by
          simp_rw [mul_assoc, Finset.sum_mul]
          exact Finset.sum_comm
    _ = ∑ b : Bool, ∑ j' : Qubits a, if j' u = b then G j' else 0 := by
          refine Finset.sum_congr rfl (fun b _ => hsplit b)
    _ = ∑ j' : Qubits a, ∑ b : Bool, if j' u = b then G j' else 0 := Finset.sum_comm
    _ = ∑ j' : Qubits a, G j' := by
          refine Finset.sum_congr rfl (fun j' _ => by
            rw [Fintype.sum_bool]
            cases j' u <;> simp)

/-! ### `t9_rotOnWire` algebra -/

private theorem embedOp_mul {m n : ℕ} (A B : Matrix (Qubits m) (Qubits m) ℂ)
    (w : Fin m ↪ Fin n) :
    embedOp (A * B) w = embedOp A w * embedOp B w := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.mul_apply]
  by_cases hyz : ∀ a : Fin n, a ∉ Set.range w → y a = z a
  · rw [if_pos hyz]
    have hsum : (∑ x : Qubits n,
        (if ∀ a : Fin n, a ∉ Set.range w → y a = x a then A (y ∘ w) (x ∘ w) else 0) *
          (if ∀ a : Fin n, a ∉ Set.range w → x a = z a then B (x ∘ w) (z ∘ w) else 0)) =
        ∑ x : Qubits n,
          if ∀ a : Fin n, a ∉ Set.range w → y a = x a then
            A (y ∘ w) (x ∘ w) * B (x ∘ w) (z ∘ w) else 0 := by
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hyx : ∀ a : Fin n, a ∉ Set.range w → y a = x a
      · have hxz : ∀ a : Fin n, a ∉ Set.range w → x a = z a := fun a ha =>
          (hyx a ha).symm.trans (hyz a ha)
        rw [if_pos hyx, if_pos hxz, if_pos hyx]
      · rw [if_neg hyx, zero_mul, if_neg hyx]
    rw [hsum, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun x _ => x ∘ w)
      (fun _ _ => Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ h => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        funext a
        by_cases ha : a ∈ Set.range w
        · rcases ha with ⟨b, rfl⟩
          exact congrFun h b
        · exact (hx₁ a ha).symm.trans (hx₂ a ha))
      (fun x' _ => by
        refine ⟨fun a => if h : ∃ b : Fin m, w b = a then x' (Classical.choose h) else y a, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro a ha
          have hnot : ¬ ∃ b : Fin m, w b = a := by simpa [Set.mem_range] using ha
          simp [hnot]
        · funext b
          have h : ∃ b' : Fin m, w b' = w b := ⟨b, rfl⟩
          simp only [Function.comp_apply, h, ↓reduceDIte]
          exact congrArg x' (w.injective (Classical.choose_spec h)))
      (fun _ _ => rfl)
  · rw [if_neg hyz]
    symm
    refine Finset.sum_eq_zero (fun x _ => ?_)
    by_cases hyx : ∀ a : Fin n, a ∉ Set.range w → y a = x a
    · have hxz : ¬ ∀ a : Fin n, a ∉ Set.range w → x a = z a := fun hxz =>
        hyz (fun a ha => (hyx a ha).trans (hxz a ha))
      rw [if_neg hxz, mul_zero]
    · rw [if_neg hyx, zero_mul]

private theorem embedOp_trans {k m n : ℕ} (M : Matrix (Qubits k) (Qubits k) ℂ)
    (u : Fin k ↪ Fin m) (w : Fin m ↪ Fin n) :
    embedOp (embedOp M u) w = embedOp M (u.trans w) := by
  ext y z
  simp only [embedOp, Matrix.of_apply]
  by_cases hR : ∀ a : Fin n, a ∉ Set.range (u.trans w) → y a = z a
  · rw [if_pos hR]
    have hw : ∀ a : Fin n, a ∉ Set.range w → y a = z a := by
      intro a ha
      apply hR a
      rintro ⟨c, hc⟩
      exact ha ⟨u c, hc⟩
    have hu : ∀ b : Fin m, b ∉ Set.range u → y (w b) = z (w b) := by
      intro b hb
      apply hR (w b)
      rintro ⟨c, hc⟩
      exact hb ⟨c, w.injective hc⟩
    rw [if_pos hw]
    change (if ∀ b : Fin m, b ∉ Set.range u → y (w b) = z (w b)
      then M (y ∘ u.trans w) (z ∘ u.trans w) else 0) = _
    rw [if_pos hu]
  · rw [if_neg hR]
    simp only [not_forall] at hR
    rcases hR with ⟨a, ha, hne⟩
    by_cases haw : a ∈ Set.range w
    · rcases haw with ⟨b, rfl⟩
      have hbu : b ∉ Set.range u := by
        rintro ⟨c, rfl⟩
        exact ha ⟨c, rfl⟩
      by_cases hw : ∀ a : Fin n, a ∉ Set.range w → y a = z a
      · rw [if_pos hw]
        change (if ∀ b : Fin m, b ∉ Set.range u → y (w b) = z (w b)
          then M (y ∘ u.trans w) (z ∘ u.trans w) else 0) = 0
        rw [if_neg (fun hu => hne (hu b hbu))]
      · rw [if_neg hw]
    · rw [if_neg (fun hw => hne (hw a haw))]

private theorem submatrix1_one :
    ((1 : Matrix Bool Bool ℂ).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) = 1 := by
  ext y z
  simp only [Matrix.submatrix_apply, Matrix.one_apply]
  by_cases h : y 0 = z 0
  · have hyz : y = z := by funext i; fin_cases i; exact h
    simp [hyz]
  · have hyz : y ≠ z := fun heq => h (congrFun heq 0)
    simp [h, hyz]

private theorem submatrix1_mul (A B : Matrix Bool Bool ℂ) :
    ((A * B).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) =
      (A.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) *
        (B.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) := by
  ext y z
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm]
  simp [Equiv.funUnique]

private theorem rot_zero : rot 0 = 1 := by
  ext a b
  cases a <;> cases b <;> simp [rot]

private theorem rot_two_pi_nat (k : ℕ) : rot (2 * Real.pi * (k : ℝ)) = 1 := by
  ext a b
  cases a <;> cases b <;> simp [rot]
  rw [show 2 * (Real.pi : ℂ) * (k : ℂ) * Complex.I =
      (k : ℂ) * (2 * Real.pi * Complex.I) by ring]
  rw [Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

private theorem rot_add (α β : ℝ) : rot (α + β) = rot α * rot β := by
  ext a b
  cases a <;> cases b <;> simp [rot, Matrix.mul_apply]
  rw [add_mul, Complex.exp_add]

private theorem rotOnWire_zero_aux {N : ℕ} (q : Fin N) : t9_rotOnWire 0 q = 1 := by
  unfold t9_rotOnWire
  rw [rot_zero]
  change embedOp ((1 : Matrix Bool Bool ℂ).submatrix (fun b : Qubits 1 => b 0)
    (fun b : Qubits 1 => b 0)) _ = 1
  rw [submatrix1_one, embedOp_one]

private theorem rotOnWire_two_pi_nat_aux {N : ℕ} (k : ℕ) (q : Fin N) :
    t9_rotOnWire (2 * Real.pi * (k : ℝ)) q = 1 := by
  unfold t9_rotOnWire
  rw [rot_two_pi_nat]
  change embedOp ((1 : Matrix Bool Bool ℂ).submatrix (fun b : Qubits 1 => b 0)
    (fun b : Qubits 1 => b 0)) _ = 1
  rw [submatrix1_one, embedOp_one]

private theorem rotOnWire_add_aux {N : ℕ} (α β : ℝ) (q : Fin N) :
    t9_rotOnWire (α + β) q = t9_rotOnWire α q * t9_rotOnWire β q := by
  unfold t9_rotOnWire
  rw [rot_add]
  change embedOp (((rot α * rot β).submatrix (fun b : Qubits 1 => b 0)
      (fun b : Qubits 1 => b 0))) _ =
    embedOp ((rot α).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) _ *
      embedOp ((rot β).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) _
  rw [submatrix1_mul, embedOp_mul]

/-! ### State-injection step -/

private theorem hadamard_mem : Gate.ofMatrix1 hadamard ∈ CliffordT := by
  simp [CliffordT]

private theorem gateT_mem : Gate.ofMatrix1 gateT ∈ CliffordT := by
  simp [CliffordT]

private theorem cnot_mem : Gate.ofMatrix2 cnot ∈ CliffordT := by
  simp [CliffordT]

private theorem unitary_nil {S : Set Gate} {n : ℕ} :
    Circuit.unitary ([] : Circuit S n) = 1 := rfl

private theorem unitary_cons {S : Set Gate} {n : ℕ} (g : GateApp S n) (c : Circuit S n) :
    Circuit.unitary (g :: c) = Circuit.unitary c * embedOp g.gate.mat g.wires := by
  simp [Circuit.unitary]

private theorem unitary_append {S : Set Gate} {n : ℕ} (c₁ c₂ : Circuit S n) :
    Circuit.unitary (c₁ ++ c₂) = Circuit.unitary c₂ * Circuit.unitary c₁ := by
  simp [Circuit.unitary, List.map_append, List.reverse_append, List.prod_append]

private theorem unitary_replicate {S : Set Gate} {n : ℕ} (k : ℕ) (g : GateApp S n) :
    Circuit.unitary (List.replicate k g) = (embedOp g.gate.mat g.wires) ^ k := by
  induction k with
  | zero => simp [Circuit.unitary]
  | succ k ih =>
      rw [List.replicate_succ, unitary_cons, ih, pow_succ]

private noncomputable def resetFalseCirc : Circuit CliffordT 1 :=
  [app1 hadamard hadamard_mem 0]

private noncomputable def resetTrueCirc : Circuit CliffordT 1 :=
  [app1 hadamard hadamard_mem 0] ++ List.replicate 4 (app1 gateT gateT_mem 0)

private theorem resetFalseCirc_size : resetFalseCirc.size ≤ 1 := by
  simp [resetFalseCirc, Circuit.size]

private theorem resetTrueCirc_size : resetTrueCirc.size ≤ 5 := by
  simp [resetTrueCirc, Circuit.size]

private theorem gateT_pow_4 : gateT ^ 4 = pauliZ := by
  ext a b
  have hpow : (gateT ^ 4) a b = if a = b then (gateT a a) ^ 4 else 0 := by
    have h : gateT ^ 4 = Matrix.diagonal (fun x => (if x then Complex.exp (Complex.I * Real.pi / 4) else 1) ^ 4) := by
      dsimp [gateT]
      rw [Matrix.diagonal_pow]
      rfl
    rw [h, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; simp [gateT]
    · simp [hab]
  rw [hpow]
  cases a <;> cases b <;> simp [gateT, pauliZ]
  rw [← Complex.exp_nat_mul]
  have hpi : ((4 : ℕ) : ℂ) * (Complex.I * Real.pi / 4) = Real.pi * Complex.I := by
    push_cast; ring
  rw [hpi, Complex.exp_pi_mul_I]

private theorem embedOp_submatrix1 {n : ℕ} (M : Matrix Bool Bool ℂ)
    (w : Fin 1 ↪ Fin n) :
    embedOp (M.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) w =
      Matrix.of fun y z : Qubits n =>
        if ∀ a : Fin n, a ≠ w 0 → y a = z a then M (y (w 0)) (z (w 0)) else 0 := by
  ext y z
  have hr : ∀ a : Fin n, (a ∉ Set.range w) ↔ a ≠ w 0 := by
    intro a
    constructor
    · intro h heq; exact h ⟨0, heq.symm⟩
    · rintro h ⟨i, hi⟩; fin_cases i; exact h hi.symm
  simp only [embedOp, Matrix.submatrix_apply, Matrix.of_apply, Function.comp_apply]
  rw [if_congr (forall_congr' fun a => imp_congr_left (hr a)) rfl rfl]

private theorem gateApp1_unitary_eq (M : Matrix Bool Bool ℂ) (hm : Gate.ofMatrix1 M ∈ CliffordT) :
    embedOp (app1 M hm (0 : Fin 1)).gate.mat (app1 M hm (0 : Fin 1)).wires =
      M.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0) := by
  change embedOp (M.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0))
    (⟨fun _ => (0 : Fin 1), fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin 1) = _
  ext y z
  have hrange : ∀ a : Fin 1, a ∈ Set.range
      (⟨fun _ => (0 : Fin 1), fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin 1) :=
    fun a => ⟨0, Fin.ext (by simp)⟩
  dsimp only [embedOp, Matrix.of_apply, Matrix.submatrix_apply]
  rw [if_pos (fun a ha => absurd (hrange a) ha)]
  rfl

private theorem resetFalseCirc_unitary_embed {N : ℕ} (q : Fin N) :
    embedOp resetFalseCirc.unitary (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) =
      Matrix.of fun y z : Qubits N =>
        if ∀ a : Fin N, a ≠ q → y a = z a then hadamard (y q) (z q) else 0 := by
  have hu : resetFalseCirc.unitary =
      hadamard.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0) := by
    rw [resetFalseCirc, unitary_cons, unitary_nil, one_mul]
    exact gateApp1_unitary_eq hadamard hadamard_mem
  rw [hu, embedOp_submatrix1]
  rfl

private theorem resetTrueCirc_unitary_embed {N : ℕ} (q : Fin N) :
    embedOp resetTrueCirc.unitary (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) =
      Matrix.of fun y z : Qubits N =>
        if ∀ a : Fin N, a ≠ q → y a = z a then (pauliZ * hadamard) (y q) (z q) else 0 := by
  have hu : resetTrueCirc.unitary =
      (pauliZ * hadamard).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0) := by
    rw [resetTrueCirc, unitary_append, unitary_replicate, unitary_cons, unitary_nil, one_mul]
    rw [gateApp1_unitary_eq gateT gateT_mem, gateApp1_unitary_eq hadamard hadamard_mem]
    have hpow : (gateT.submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0)) ^ 4 =
        (gateT ^ 4).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0) := by
      rw [pow_succ, pow_succ, pow_succ, pow_one,
          pow_succ, pow_succ, pow_succ, pow_one,
          ← submatrix1_mul, ← submatrix1_mul, ← submatrix1_mul]
    rw [hpow, gateT_pow_4, ← submatrix1_mul]
  rw [hu, embedOp_submatrix1]
  rfl

private def cnotFun {n : ℕ} (a t : Fin n) (x : Qubits n) : Qubits n :=
  fun k => if k = t then xor (x t) (x a) else x k

private theorem cnotFun_invol {n : ℕ} (a t : Fin n) (hat : a ≠ t) (x : Qubits n) :
    cnotFun a t (cnotFun a t x) = x := by
  funext k
  by_cases hkt : k = t
  · subst hkt; simp [cnotFun, hat]
  · simp [cnotFun, hkt]

private theorem embedOp_cnotApp_apply {S : Set Gate} {n : ℕ} (h : Gate.ofMatrix2 cnot ∈ S)
    (a t : Fin n) (hat : a ≠ t) (z x : Qubits n) :
    embedOp (cnotApp h a t hat).gate.mat (cnotApp h a t hat).wires z x =
      if z = cnotFun a t x then 1 else 0 := by
  change (if ∀ k : Fin n, k ∉ Set.range ![a, t] → z k = x k
    then (if z a = x a ∧ z t = xor (x t) (x a) then (1 : ℂ) else 0) else 0) =
    if z = cnotFun a t x then 1 else 0
  have hc : (∀ k : Fin n, k ∉ Set.range ![a, t] → z k = x k) ∧
      (z a = x a ∧ z t = xor (x t) (x a)) ↔ z = cnotFun a t x := by
    constructor
    · rintro ⟨hk, ha, ht⟩
      funext k
      by_cases hkt : k = t
      · subst hkt; simp [cnotFun, ht]
      · by_cases hka : k = a
        · subst hka; simp [cnotFun, hat, ha]
        · have hnot : k ∉ Set.range ![a, t] := by
            rintro ⟨i, hi⟩
            fin_cases i
            · exact hka hi.symm
            · exact hkt hi.symm
          simp [cnotFun, hkt, hk k hnot]
    · intro hz
      subst hz
      refine ⟨?_, ?_, ?_⟩
      · intro k hk
        have hkt : k ≠ t := fun h => hk ⟨1, by simp [h]⟩
        simp [cnotFun, hkt]
      · simp [cnotFun, hat]
      · simp [cnotFun]
  by_cases h1 : ∀ k : Fin n, k ∉ Set.range ![a, t] → z k = x k
  · rw [if_pos h1]
    by_cases h2 : z a = x a ∧ z t = xor (x t) (x a)
    · rw [if_pos h2, if_pos (hc.1 ⟨h1, h2⟩)]
    · rw [if_neg h2, if_neg (fun h3 => h2 (hc.2 h3).2)]
  · rw [if_neg h1, if_neg (fun h3 => h1 (hc.2 h3).1)]

private theorem stateInjection_kraus_apply {N : ℕ} (w_targ w_bank : Fin N) (hne : w_targ ≠ w_bank)
    (b : Bool) (M : Matrix Bool Bool ℂ) (y x : Qubits N) :
    ((Matrix.of fun y z : Qubits N =>
        if ∀ a : Fin N, a ≠ w_bank → y a = z a then M (y w_bank) (z w_bank) else 0) *
      AdaptiveCircuit.proj w_bank b *
      embedOp (cnotApp t9_cnot_mem_cliffordT w_targ w_bank hne).gate.mat
        (cnotApp t9_cnot_mem_cliffordT w_targ w_bank hne).wires) y x =
      if x = t9_setWire w_bank (xor b (y w_targ)) y then M (y w_bank) b else 0 := by
  rw [Matrix.mul_apply]
  have h1 : ∀ z : Qubits N,
      ((Matrix.of fun y z : Qubits N =>
          if ∀ a : Fin N, a ≠ w_bank → y a = z a then M (y w_bank) (z w_bank) else 0) *
        AdaptiveCircuit.proj w_bank b) y z =
        if (∀ a : Fin N, a ≠ w_bank → y a = z a) ∧ z w_bank = b then M (y w_bank) b else 0 := by
    intro z
    rw [Matrix.mul_apply]
    simp only [AdaptiveCircuit.proj, Matrix.diagonal_apply, Matrix.of_apply]
    rw [Fintype.sum_eq_single z (fun z' hz' => by simp [hz'])]
    by_cases hzw : z w_bank = b
    · simp [hzw]
    · simp [hzw]
  simp_rw [h1, embedOp_cnotApp_apply]
  rw [Fintype.sum_eq_single (cnotFun w_targ w_bank x) (fun z hz => by simp [hz])]
  simp only [↓reduceIte, mul_one]
  have heq : ((∀ a : Fin N, a ≠ w_bank → y a = cnotFun w_targ w_bank x a) ∧
      cnotFun w_targ w_bank x w_bank = b) ↔
      x = t9_setWire w_bank (xor b (y w_targ)) y := by
    constructor
    · rintro ⟨ha, hb⟩
      funext a
      by_cases hab : a = w_bank
      · subst hab
        simp only [cnotFun, ↓reduceIte] at hb
        have hwt : y w_targ = x w_targ := by simpa [cnotFun, hne] using ha w_targ hne
        rw [setWire_self, ← hb, hwt]
        cases hx1 : x a <;> cases hx2 : x w_targ <;> simp
      · rw [setWire_of_ne hab]
        have := ha a hab
        simpa [cnotFun, hab] using this.symm
    · intro hx
      subst hx
      refine ⟨?_, ?_⟩
      · intro a ha
        simp [cnotFun, ha, setWire_of_ne ha]
      · simp only [cnotFun, ↓reduceIte, setWire_self, setWire_of_ne hne]
        cases b <;> cases y w_targ <;> decide
  by_cases hcond : (∀ a : Fin N, a ≠ w_bank → y a = cnotFun w_targ w_bank x a) ∧
      cnotFun w_targ w_bank x w_bank = b
  · rw [if_pos hcond, if_pos (heq.1 hcond)]
  · rw [if_neg hcond, if_neg (fun h => hcond (heq.2 h))]

private theorem hadamard_col_false (a : Bool) :
    hadamard a false = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  cases a <;> simp [hadamard]

private theorem pauliZ_hadamard_col_true (a : Bool) :
    (pauliZ * hadamard) a true = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  cases a <;> simp [pauliZ, hadamard, Matrix.mul_apply]

private theorem t9_rotOnWire_apply {N : ℕ} (θ : ℝ) (q : Fin N) (y x : Qubits N) :
    t9_rotOnWire θ q y x = if y = x then rot θ (y q) (y q) else 0 := by
  change embedOp ((rot θ).submatrix (fun b : Qubits 1 => b 0) (fun b : Qubits 1 => b 0))
    (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) y x = _
  rw [embedOp_submatrix1, Matrix.of_apply]
  have hq0 : (⟨fun _ => q, fun i j _ => Subsingleton.elim i j⟩ : Fin 1 ↪ Fin N) 0 = q := rfl
  rw [hq0]
  by_cases hyx : y = x
  · subst hyx; simp
  · rw [if_neg hyx]
    split_ifs with h1
    · have hq : y q ≠ x q := fun hq => by
        apply hyx; funext a
        by_cases ha : a = q
        · subst ha; exact hq
        · exact h1 a ha
      simp [rot, Matrix.diagonal_apply]
      intro h; exact absurd h hq
    · rfl

private theorem stateInjection_step_aux :
    ∃ (resetFalse resetTrue : Circuit CliffordT 1),
      resetFalse.size ≤ 1 ∧ resetTrue.size ≤ 5 ∧
      ∀ (N m_ref : ℕ) (w_targ w_bank : Fin N) (hne : w_targ ≠ w_bank) (θ : ℝ)
        (σ : Matrix (Fin m_ref × Qubits N) (Fin m_ref × Qubits N) ℂ),
        t9_HasPureWire w_bank (resourceVec θ) σ →
        let w1_bank : Fin 1 ↪ Fin N := ⟨fun _ => w_bank, fun i j _ => Subsingleton.elim i j⟩
        let g_cnot := cnotApp t9_cnot_mem_cliffordT w_targ w_bank hne
        let σ_cnot := t9_unitConj (embedOp g_cnot.gate.mat g_cnot.wires) σ
        let P (b : Bool) := AdaptiveCircuit.proj w_bank b
        t9_unitConj (embedOp resetFalse.unitary w1_bank)
            (t9_unitConj (P false) σ_cnot) =
          ((1 / 2 : ℝ) : ℂ) •
            t9_unitConj (t9_rotOnWire θ w_targ)
              (t9_traceAndSetWire w_bank plusVec σ) ∧
        t9_unitConj (embedOp resetTrue.unitary w1_bank)
            (t9_unitConj (P true) σ_cnot) =
          ((1 / 2 : ℝ) : ℂ) •
            t9_unitConj (t9_rotOnWire (-θ) w_targ)
              (t9_traceAndSetWire w_bank plusVec σ) := by
  refine ⟨resetFalseCirc, resetTrueCirc, resetFalseCirc_size, resetTrueCirc_size, ?_⟩
  intro N m_ref w_targ w_bank hne θ σ h_pure
  dsimp only
  rw [t9_unitConj_mul, t9_unitConj_mul, t9_unitConj_mul, t9_unitConj_mul]
  rw [resetFalseCirc_unitary_embed, resetTrueCirc_unitary_embed]
  have h2_inv : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((1 / 2 : ℝ) : ℂ) := by
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have hne0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
    field_simp [hne0]
    rw [hsq]
    norm_num
  constructor
  · ext ⟨r₁, y₁⟩ ⟨r₂, y₂⟩
    rw [t9_unitConj_apply, Matrix.smul_apply, smul_eq_mul, t9_unitConj_apply]
    simp_rw [stateInjection_kraus_apply w_targ w_bank hne false hadamard]
    rw [Fintype.sum_eq_single (t9_setWire w_bank (y₁ w_targ) y₁) (fun x₁ hx₁ => by simp [hx₁])]
    rw [Fintype.sum_eq_single (t9_setWire w_bank (y₂ w_targ) y₂) (fun x₂ hx₂ => by simp [hx₂])]
    simp only [Bool.false_xor, ↓reduceIte, hadamard_col_false]
    rw [Fintype.sum_eq_single y₁ (fun x₁ hx₁ => by simp [t9_rotOnWire_apply, hx₁.symm])]
    rw [Fintype.sum_eq_single y₂ (fun x₂ hx₂ => by simp [t9_rotOnWire_apply, hx₂.symm])]
    simp only [t9_rotOnWire_apply, ↓reduceIte, t9_traceAndSetWire, Matrix.of_apply]
    nth_rw 1 [← h_pure]
    simp only [t9_traceAndSetWire, Matrix.of_apply, setWire_idem, setWire_self]
    have hrv : ∀ a : Bool,
        resourceVec θ a * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ =
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * rot θ a a * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      intro a
      cases a <;> simp [resourceVec_false, resourceVec_true, rot]
      ring
    have hrv₁ := hrv (y₁ w_targ)
    have hrv₂ : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (resourceVec θ (y₂ w_targ)) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (rot θ (y₂ w_targ) (y₂ w_targ)) *
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      have hs := congrArg star (hrv (y₂ w_targ))
      simp only [star_mul'] at hs
      have hstar_half : star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
        simp [Complex.conj_ofReal]
      rw [hstar_half] at hs
      rw [mul_comm ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ _, hs]
    have hstar_half : star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      simp [Complex.conj_ofReal]
    simp only [plusVec]
    calc
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          ((∑ b : Bool, σ (r₁, t9_setWire w_bank b y₁) (r₂, t9_setWire w_bank b y₂)) *
            resourceVec θ (y₁ w_targ) * star (resourceVec θ (y₂ w_targ))) *
          star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
        = (∑ b : Bool, σ (r₁, t9_setWire w_bank b y₁) (r₂, t9_setWire w_bank b y₂)) *
            (resourceVec θ (y₁ w_targ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (resourceVec θ (y₂ w_targ))) := by
              rw [hstar_half]; ring
      _ = (∑ b : Bool, σ (r₁, t9_setWire w_bank b y₁) (r₂, t9_setWire w_bank b y₂)) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * rot θ (y₁ w_targ) (y₁ w_targ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (rot θ (y₂ w_targ) (y₂ w_targ)) *
              ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by
              rw [hrv₁, hrv₂]
      _ = ((1 / 2 : ℝ) : ℂ) *
            (rot θ (y₁ w_targ) (y₁ w_targ) *
              ((∑ b : Bool, σ (r₁, t9_setWire w_bank b y₁) (r₂, t9_setWire w_bank b y₂)) *
                ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
              star (rot θ (y₂ w_targ) (y₂ w_targ))) := by
              rw [← h2_inv, hstar_half]; ring
  · ext ⟨r₁, y₁⟩ ⟨r₂, y₂⟩
    rw [t9_unitConj_apply, Matrix.smul_apply, smul_eq_mul, t9_unitConj_apply]
    simp_rw [stateInjection_kraus_apply w_targ w_bank hne true (pauliZ * hadamard)]
    rw [Fintype.sum_eq_single (t9_setWire w_bank (xor true (y₁ w_targ)) y₁)
      (fun x₁ hx₁ => by simp only [Bool.true_xor] at hx₁ ⊢; simp [hx₁])]
    rw [Fintype.sum_eq_single (t9_setWire w_bank (xor true (y₂ w_targ)) y₂)
      (fun x₂ hx₂ => by simp only [Bool.true_xor] at hx₂ ⊢; simp [hx₂])]
    simp only [↓reduceIte, pauliZ_hadamard_col_true]
    rw [Fintype.sum_eq_single y₁ (fun x₁ hx₁ => by simp [t9_rotOnWire_apply, hx₁.symm])]
    rw [Fintype.sum_eq_single y₂ (fun x₂ hx₂ => by simp [t9_rotOnWire_apply, hx₂.symm])]
    simp only [t9_rotOnWire_apply, ↓reduceIte, t9_traceAndSetWire, Matrix.of_apply]
    nth_rw 1 [← h_pure]
    simp only [t9_traceAndSetWire, Matrix.of_apply, setWire_idem, setWire_self]
    have hrv : ∀ a : Bool,
        resourceVec θ (xor true a) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ =
          Complex.exp ((θ : ℂ) * Complex.I) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * rot (-θ) a a * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by
      intro a
      cases a <;> simp [resourceVec_false, resourceVec_true, rot]
      · ring
      · rw [Complex.exp_neg]
        have hne_exp : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
        field_simp [hne_exp]
    have hrv₁ := hrv (y₁ w_targ)
    have hrv₂ := congrArg star (hrv (y₂ w_targ))
    have hstar_half : star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
      simp [Complex.conj_ofReal]
    have hexp_star : Complex.exp ((θ : ℂ) * Complex.I) *
        star (Complex.exp ((θ : ℂ) * Complex.I)) = 1 := by
      change Complex.exp ((θ : ℂ) * Complex.I) * starRingEnd ℂ (Complex.exp ((θ : ℂ) * Complex.I)) = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
      norm_num
    simp only [plusVec]
    calc
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          ((∑ b : Bool, σ (r₁, t9_setWire w_bank b y₁) (r₂, t9_setWire w_bank b y₂)) *
            resourceVec θ (xor true (y₁ w_targ)) * star (resourceVec θ (xor true (y₂ w_targ)))) *
          star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
        = (∑ b : Bool, σ (r₁, t9_setWire w_bank b y₁) (r₂, t9_setWire w_bank b y₂)) *
            (resourceVec θ (xor true (y₁ w_targ)) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            star (resourceVec θ (xor true (y₂ w_targ)) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by
              simp only [star_mul', hstar_half]; ring
      _ = (Complex.exp ((θ : ℂ) * Complex.I) * star (Complex.exp ((θ : ℂ) * Complex.I))) *
            (∑ b : Bool, σ (r₁, t9_setWire w_bank b y₁) (r₂, t9_setWire w_bank b y₂)) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * rot (-θ) (y₁ w_targ) (y₁ w_targ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * rot (-θ) (y₂ w_targ) (y₂ w_targ) *
              ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) := by
              rw [hrv₁, hrv₂]
              simp only [star_mul']
              ring
      _ = ((1 / 2 : ℝ) : ℂ) *
            (rot (-θ) (y₁ w_targ) (y₁ w_targ) *
              ((∑ b : Bool, σ (r₁, t9_setWire w_bank b y₁) (r₂, t9_setWire w_bank b y₂)) *
                ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
              star (rot (-θ) (y₂ w_targ) (y₂ w_targ))) := by
              rw [hexp_star, one_mul, ← h2_inv]
              simp only [star_mul', hstar_half]
              ring

/-! ### Phase-halving split: Toffoli synthesis and splitting `phaseHalving` -/

private noncomputable def hGate3 (q : Fin 3) : GateApp CliffordT 3 :=
  app1 hadamard hadamard_mem q

private noncomputable def tGate3 (q : Fin 3) : GateApp CliffordT 3 :=
  app1 gateT gateT_mem q

private def cnotGate3 (a t : Fin 3) (hat : a ≠ t) : GateApp CliffordT 3 :=
  cnotApp cnot_mem a t hat

private noncomputable def midCircuit : Circuit CliffordT 3 :=
  [tGate3 0, tGate3 1, tGate3 2, cnotGate3 0 1 (by decide)] ++
    List.replicate 7 (tGate3 1) ++
    [cnotGate3 2 1 (by decide), tGate3 1, cnotGate3 0 2 (by decide)] ++
    List.replicate 7 (tGate3 2) ++
    [cnotGate3 0 1 (by decide)] ++
    List.replicate 7 (tGate3 1) ++
    [cnotGate3 0 2 (by decide), cnotGate3 2 1 (by decide)]

private noncomputable def toffoliCircuit : Circuit CliffordT 3 :=
  [hGate3 2] ++ midCircuit ++ [hGate3 2]

private theorem toffoliCircuit_size : toffoliCircuit.size = 33 := by
  simp [toffoliCircuit, midCircuit, Circuit.size]

private noncomputable def ω : ℂ := Complex.exp (Complex.I * Real.pi / 4)

private theorem ω_pow_4 : ω ^ 4 = -1 := by
  dsimp [ω]
  rw [← Complex.exp_nat_mul]
  have h : ((4 : ℕ) : ℂ) * (Complex.I * Real.pi / 4) = Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_mul_I]

private theorem ω_pow_8 : ω ^ 8 = 1 := by
  calc
    ω ^ 8 = (ω ^ 4) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [ω_pow_4]
    _ = 1 := by norm_num

private theorem ω_pow_mod_8 (k : ℕ) : ω ^ k = ω ^ (k % 8) := by
  have h := Nat.div_add_mod k 8
  conv_lhs => rw [← h, pow_add, pow_mul, ω_pow_8, one_pow, one_mul]

private theorem embedOp_app1 {S : Set Gate} {n : ℕ} (M : Matrix Bool Bool ℂ)
    (h : Gate.ofMatrix1 M ∈ S) (q : Fin n) :
    embedOp (app1 M h q).gate.mat (app1 M h q).wires =
      Matrix.of fun y z => if ∀ a : Fin n, a ≠ q → y a = z a then M (y q) (z q) else 0 := by
  ext y z
  change (if ∀ a : Fin n, a ∉ Set.range (fun _ : Fin 1 => q) → y a = z a
    then M (y q) (z q) else 0) = _
  have hr : ∀ a : Fin n, (a ∉ Set.range (fun _ : Fin 1 => q)) ↔ a ≠ q := by
    intro a; simp
  simp only [hr, Matrix.of_apply]

private theorem embedOp_tGate {n : ℕ} (q : Fin n) (h : Gate.ofMatrix1 gateT ∈ CliffordT) :
    embedOp (app1 gateT h q).gate.mat (app1 gateT h q).wires =
      Matrix.diagonal (fun x : Qubits n => ω ^ (if x q then 1 else 0)) := by
  rw [embedOp_app1]
  ext y z
  simp only [Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hyz : y = z
  · subst hyz
    simp only [ne_eq, implies_true, ↓reduceIte, gateT, Matrix.diagonal_apply]
    cases y q <;> simp [ω]
  · rw [if_neg hyz]
    split_ifs with h1
    · simp only [gateT, Matrix.diagonal_apply]
      have hq : y q ≠ z q := by
        intro hq
        apply hyz
        funext a
        by_cases ha : a = q
        · subst ha; exact hq
        · exact h1 a ha
      exact if_neg hq
    · rfl

private theorem diag_ω_pow {n : ℕ} (f : Qubits n → ℕ) (k : ℕ) :
    (Matrix.diagonal (fun x => ω ^ f x)) ^ k = Matrix.diagonal (fun x => ω ^ (k * f x)) := by
  rw [Matrix.diagonal_pow]
  congr 1
  funext x
  simp only [Pi.pow_apply, ← pow_mul, mul_comm]

private def permMatrix {α : Type*} [DecidableEq α] (f : α → α) : Matrix α α ℂ :=
  Matrix.of fun y z => if y = f z then 1 else 0

private theorem permMatrix_id {α : Type*} [DecidableEq α] :
    permMatrix (id : α → α) = 1 := by
  ext y z
  simp [permMatrix, Matrix.one_apply]

private theorem permMatrix_mul_permMatrix {α : Type*} [Fintype α] [DecidableEq α]
    (f g : α → α) :
    permMatrix f * permMatrix g = permMatrix (f ∘ g) := by
  ext y z
  simp [permMatrix, Matrix.mul_apply]

private theorem permMatrix_cnot_mul_diag_mul {n : ℕ} (a t : Fin n) (hat : a ≠ t)
    (d : Qubits n → ℂ) (X : Matrix (Qubits n) (Qubits n) ℂ) :
    permMatrix (cnotFun a t) * (Matrix.diagonal d * X) =
      Matrix.diagonal (fun x => d (cnotFun a t x)) * (permMatrix (cnotFun a t) * X) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
  congr 1
  ext y z
  simp only [permMatrix, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
    mul_ite, mul_zero, mul_one, ite_mul, zero_mul, one_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hyz : y = cnotFun a t z <;> simp [hyz, cnotFun_invol a t hat z]

private theorem diag_mul_diag_mul {α : Type*} [Fintype α] [DecidableEq α]
    (d₁ d₂ : α → ℂ) (X : Matrix α α ℂ) :
    Matrix.diagonal d₁ * (Matrix.diagonal d₂ * X) =
      Matrix.diagonal (fun x => d₁ x * d₂ x) * X := by
  rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]

private theorem embedOp_cnotApp {S : Set Gate} {n : ℕ} (h : Gate.ofMatrix2 cnot ∈ S)
    (a t : Fin n) (hat : a ≠ t) :
    embedOp (cnotApp h a t hat).gate.mat (cnotApp h a t hat).wires = permMatrix (cnotFun a t) := by
  ext y z
  rw [embedOp_cnotApp_apply h a t hat]
  rfl

private theorem midCircuit_unitary :
    midCircuit.unitary =
      Matrix.diagonal (fun x : Qubits 3 => if x 0 && x 1 && x 2 then (-1 : ℂ) else 1) := by
  have hunit : midCircuit.unitary = midCircuit.unitary * permMatrix id := by
    rw [permMatrix_id, Matrix.mul_one]
  rw [hunit, midCircuit]
  simp only [unitary_append, unitary_cons, unitary_nil, unitary_replicate, one_mul]
  simp only [tGate3, cnotGate3, embedOp_tGate, diag_ω_pow, embedOp_cnotApp]
  simp only [Matrix.mul_assoc,
    permMatrix_cnot_mul_diag_mul (0 : Fin 3) 1 (by decide),
    permMatrix_cnot_mul_diag_mul (2 : Fin 3) 1 (by decide),
    permMatrix_cnot_mul_diag_mul (0 : Fin 3) 2 (by decide),
    diag_mul_diag_mul]
  simp only [permMatrix_mul_permMatrix]
  have hid : (cnotFun (2 : Fin 3) 1 ∘ cnotFun 0 2 ∘ cnotFun 0 1 ∘ cnotFun 0 2 ∘ cnotFun 2 1 ∘
      cnotFun 0 1 ∘ id : Qubits 3 → Qubits 3) = id := by
    funext x k
    fin_cases k <;> cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
      simp [cnotFun, h0, h1, h2]
  rw [hid, permMatrix_id, Matrix.mul_one]
  congr 1
  funext x
  simp only [← pow_add]
  rw [ω_pow_mod_8,
    show (if (x 0 && x 1 && x 2) = true then (-1 : ℂ) else 1) =
      ω ^ (if x 0 && x 1 && x 2 then 4 else 0) by
        by_cases h0 : x 0 && x 1 && x 2 <;> simp [h0, ω_pow_4]]
  congr 1
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
    simp [cnotFun, h0, h1, h2]

private theorem hadamard_pauliZ_hadamard : hadamard * pauliZ * hadamard = pauliX := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  ext a b
  cases a <;> cases b <;>
    simp [hadamard, pauliZ, pauliX, Matrix.mul_apply] <;>
    ring_nf <;> field_simp <;> simp [h2]

private theorem hGate3_2_apply (y x : Qubits 3) :
    embedOp (hGate3 2).gate.mat (hGate3 2).wires y x =
      if y 0 = x 0 ∧ y 1 = x 1 then hadamard (y 2) (x 2) else 0 := by
  rw [hGate3, embedOp_app1, Matrix.of_apply]
  have hr : (∀ a : Fin 3, a ≠ 2 → y a = x a) ↔ (y 0 = x 0 ∧ y 1 = x 1) := by
    constructor
    · intro h; exact ⟨h 0 (by decide), h 1 (by decide)⟩
    · intro ⟨h0, h1⟩ a ha
      fin_cases a
      · exact h0
      · exact h1
      · exact absurd rfl ha
  simp only [hr]

private theorem mul_diag_mul_apply {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Matrix α α ℂ) (d : α → ℂ) (y z : α) :
    (A * Matrix.diagonal d * B) y z = ∑ x : α, A y x * d x * B x z := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp [Matrix.mul_apply, Matrix.diagonal_apply]

private def qubits3Equiv : Qubits 3 ≃ Bool × Bool × Bool where
  toFun x := (x 0, x 1, x 2)
  invFun t := ![t.1, t.2.1, t.2.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

private theorem sum_qubits3 (f : Qubits 3 → ℂ) :
    (∑ x : Qubits 3, f x) = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, f ![a, b, c] := by
  rw [← Equiv.sum_comp qubits3Equiv.symm]
  simp_rw [Fintype.sum_prod_type]
  rfl

private theorem toffoliCircuit_unitary : toffoliCircuit.unitary = toffoliMat := by
  rw [toffoliCircuit, unitary_append, unitary_append, unitary_cons, unitary_nil, one_mul]
  rw [midCircuit_unitary]
  ext y z
  rw [← Matrix.mul_assoc, mul_diag_mul_apply]
  simp only [hGate3_2_apply]
  by_cases hyz : y 0 = z 0 ∧ y 1 = z 1
  · have hsum : (∑ x : Qubits 3,
        (if y 0 = x 0 ∧ y 1 = x 1 then hadamard (y 2) (x 2) else 0) *
          (if (x 0 && x 1 && x 2) = true then (-1 : ℂ) else 1) *
          (if x 0 = z 0 ∧ x 1 = z 1 then hadamard (x 2) (z 2) else 0)) =
        ∑ c : Bool, hadamard (y 2) c * (if z 0 && z 1 && c then (-1 : ℂ) else 1) *
          hadamard c (z 2) := by
      rw [sum_qubits3]
      rw [Fintype.sum_eq_single (z 0) (fun a ha => by simp [hyz.1, ha.symm])]
      rw [Fintype.sum_eq_single (z 1) (fun b hb => by simp [hyz.2, hb.symm])]
      simp [hyz.1, hyz.2]
    rw [hsum]
    by_cases h01 : z 0 = true ∧ z 1 = true
    · simp only [h01.1, h01.2, Bool.true_and]
      have hzh : ∑ c : Bool, hadamard (y 2) c * (if c = true then (-1 : ℂ) else 1) *
          hadamard c (z 2) = (hadamard * pauliZ * hadamard) (y 2) (z 2) := by
        simp [Matrix.mul_apply, pauliZ]
      rw [hzh, hadamard_pauliZ_hadamard]
      cases hy2 : y 2 <;> cases hz2 : z 2 <;>
        simp [pauliX, toffoliMat, hyz.1, hyz.2, h01.1, h01.2, hy2, hz2]
    · have hfalse : (z 0 && z 1) = false := by
        cases h0 : z 0 <;> cases h1 : z 1 <;> simp_all
      simp only [hfalse, Bool.false_and, Bool.false_eq_true, ↓reduceIte, mul_one]
      have hh : ∑ c : Bool, hadamard (y 2) c * hadamard c (z 2) =
          (hadamard * hadamard) (y 2) (z 2) := rfl
      rw [hh, hadamard_mul_self, Matrix.one_apply]
      simp [toffoliMat, hyz.1, hyz.2, hfalse]
  · have hzero : (∑ x : Qubits 3,
        (if y 0 = x 0 ∧ y 1 = x 1 then hadamard (y 2) (x 2) else 0) *
          (if (x 0 && x 1 && x 2) = true then (-1 : ℂ) else 1) *
          (if x 0 = z 0 ∧ x 1 = z 1 then hadamard (x 2) (z 2) else 0)) = 0 := by
      refine Finset.sum_eq_zero (fun x _ => ?_)
      by_cases h1 : y 0 = x 0 ∧ y 1 = x 1
      · have h2 : ¬ (x 0 = z 0 ∧ x 1 = z 1) := fun h2 =>
          hyz ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
        rw [if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul, zero_mul]
    rw [hzero]
    simp only [toffoliMat, Matrix.of_apply]
    rw [if_neg (fun h => hyz ⟨h.1, h.2.1⟩)]

/-! ## Part 3: three-qubit gadgets (wires 0, 1 = controls, 2 = target) -/

open ConstOverheadCompile.Main.Supplement

theorem ph_h_memS : Gate.ofMatrix1 hadamard ∈ CliffordTS := Or.inl (by simp [CliffordT])
theorem ph_t_memS : Gate.ofMatrix1 gateT ∈ CliffordTS := Or.inl (by simp [CliffordT])
theorem ph_cx_memS : Gate.ofMatrix2 cnot ∈ CliffordTS := Or.inl (by simp [CliffordT])
theorem ph_s_memS : Gate.ofMatrix1 (rot (Real.pi / 2)) ∈ CliffordTS := Or.inr rfl

noncomputable def hS {n : ℕ} (q : Fin n) : GateApp CliffordTS n := app1 hadamard ph_h_memS q
noncomputable def tS {n : ℕ} (q : Fin n) : GateApp CliffordTS n := app1 gateT ph_t_memS q
noncomputable def sS {n : ℕ} (q : Fin n) : GateApp CliffordTS n := app1 (rot (Real.pi / 2)) ph_s_memS q
def cxS {n : ℕ} (a t : Fin n) (h : a ≠ t) : GateApp CliffordTS n := cnotApp ph_cx_memS a t h

theorem ph_embedOp_diag1 {S : Set Gate} {n : ℕ} (g : Bool → ℂ) (h : Gate.ofMatrix1 (Matrix.diagonal g) ∈ S)
    (q : Fin n) :
    embedOp (app1 (Matrix.diagonal g) h q).gate.mat (app1 (Matrix.diagonal g) h q).wires =
      Matrix.diagonal (fun x : Qubits n => g (x q)) := by
  rw [embedOp_app1]
  ext y z
  simp only [Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hyz : y = z
  · subst hyz; simp
  · rw [if_neg hyz]
    split_ifs with h1 h2
    · exact absurd (funext fun a => by
        by_cases ha : a = q
        · subst ha; exact h2
        · exact h1 a ha) hyz
    · rfl
    · rfl

theorem ω_sq : ω ^ 2 = Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
  dsimp [ω]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem embed_tS {n : ℕ} (q : Fin n) :
    embedOp (tS q).gate.mat (tS q).wires = Matrix.diagonal (fun x : Qubits n => ω ^ (if x q then 1 else 0)) := by
  refine (ph_embedOp_diag1 (S := CliffordTS)
    (fun a => if a then Complex.exp (Complex.I * Real.pi / 4) else 1) ph_t_memS q).trans ?_
  congr 1; funext x; by_cases h : x q <;> simp [h, ω]

theorem embed_sS {n : ℕ} (q : Fin n) :
    embedOp (sS q).gate.mat (sS q).wires = Matrix.diagonal (fun x : Qubits n => ω ^ (if x q then 2 else 0)) := by
  refine (ph_embedOp_diag1 (S := CliffordTS)
    (fun a => if a then Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) else 1) ph_s_memS q).trans ?_
  congr 1; funext x; by_cases h : x q <;> simp [h, ω_sq]

theorem embed_cxS {n : ℕ} (a t : Fin n) (h : a ≠ t) :
    embedOp (cxS a t h).gate.mat (cxS a t h).wires = permMatrix (cnotFun a t) :=
  embedOp_cnotApp ph_cx_memS a t h

theorem ω_sub4 {k : ℕ} (h : 4 ≤ k) : ω ^ k = -ω ^ (k - 4) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
  rw [pow_add, ω_pow_4, Nat.add_sub_cancel]; ring

/-- The middle (diagonal and CNOT) part of the temporary logical-AND of [Gid18, Fig. 3]. -/
noncomputable def andMid : Circuit CliffordTS 3 :=
  [tS 2, cxS 0 2 (by decide), cxS 1 2 (by decide), cxS 2 0 (by decide), cxS 2 1 (by decide),
   sS 0, sS 0, sS 0, tS 0, sS 1, sS 1, sS 1, tS 1, tS 2, cxS 2 1 (by decide), cxS 2 0 (by decide)]

/-- Temporary logical-AND: `H T`, CNOTs, `T† T† T`, CNOTs, `H S` on the target (four T gates). -/
noncomputable def andCirc : Circuit CliffordTS 3 := [hS 2] ++ andMid ++ [hS 2, sS 2]

def andPerm (x : Qubits 3) : Qubits 3 := cnotFun 1 2 (cnotFun 0 2 x)

def andExp (x : Qubits 3) : ℕ :=
  ((if xor (xor (x 2) (x 0)) (x 1) then 1 else 0) + 7 * (if xor (x 0) (x 2) then 1 else 0) +
    7 * (if xor (x 1) (x 2) then 1 else 0) + (if x 2 then 1 else 0)) % 8

theorem andMid_unitary :
    andMid.unitary = Matrix.diagonal (fun x => ω ^ andExp x) * permMatrix andPerm := by
  have hunit : andMid.unitary = andMid.unitary * permMatrix id := by
    rw [permMatrix_id, Matrix.mul_one]
  rw [hunit, andMid]
  simp only [unitary_cons, unitary_nil, one_mul]
  simp only [embed_tS, embed_sS, embed_cxS]
  simp only [Matrix.mul_assoc,
    permMatrix_cnot_mul_diag_mul (0 : Fin 3) 2 (by decide),
    permMatrix_cnot_mul_diag_mul (1 : Fin 3) 2 (by decide),
    permMatrix_cnot_mul_diag_mul (2 : Fin 3) 0 (by decide),
    permMatrix_cnot_mul_diag_mul (2 : Fin 3) 1 (by decide),
    diag_mul_diag_mul]
  simp only [permMatrix_mul_permMatrix]
  have hid : (cnotFun (2 : Fin 3) 0 ∘ cnotFun 2 1 ∘ cnotFun 2 1 ∘ cnotFun 2 0 ∘ cnotFun 1 2 ∘
      cnotFun 0 2 ∘ id : Qubits 3 → Qubits 3) = andPerm := by
    funext x k
    fin_cases k <;> cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
      simp [andPerm, cnotFun, h0, h1, h2]
  rw [hid]
  congr 1
  congr 1
  funext x
  simp only [← pow_add]
  rw [ω_pow_mod_8]
  congr 1
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
    simp [cnotFun, andExp, h0, h1, h2]

theorem embed_hS_apply {n : ℕ} (q : Fin n) (y z : Qubits n) :
    embedOp (hS q).gate.mat (hS q).wires y z =
      if ∀ a : Fin n, a ≠ q → y a = z a then hadamard (y q) (z q) else 0 := by
  rw [hS, embedOp_app1, Matrix.of_apply]

theorem sqrt2_inv_sq : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem sqrt2_inv_sq2 : ((Real.sqrt 2 : ℂ))⁻¹ ^ 2 * 2 = 1 := by
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem permMatrix_mul_apply {α : Type*} [Fintype α] [DecidableEq α] (f : α → α)
    (hf : ∀ x, f (f x) = x) (B : Matrix α α ℂ) (x z : α) :
    (permMatrix f * B) x z = B (f x) z := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (f x)]
  · simp [permMatrix, hf]
  · intro w hw
    simp only [permMatrix, Matrix.of_apply]
    rw [if_neg (fun h => hw (by rw [h, hf]))]; simp

def Z3 : Matrix (Qubits 3) (Qubits 3) ℂ := Matrix.diagonal (fun x => if x 2 then 0 else 1)

theorem andPerm_invol (x : Qubits 3) : andPerm (andPerm x) = x := by
  funext k
  fin_cases k <;> cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
    simp [andPerm, cnotFun, h0, h1, h2]

theorem dpB_apply {α : Type*} [Fintype α] [DecidableEq α] (d : α → ℂ) (f : α → α)
    (hf : ∀ x, f (f x) = x) (B : Matrix α α ℂ) (x z : α) :
    (Matrix.diagonal d * permMatrix f * B) x z = d x * B (f x) z := by
  rw [Matrix.mul_assoc, Matrix.diagonal_mul, permMatrix_mul_apply f hf]

theorem qubits3_eq (y : Qubits 3) : ∃ a b c : Bool, y = ![a, b, c] :=
  ⟨y 0, y 1, y 2, funext fun k => by fin_cases k <;> rfl⟩

/-- [Gid18, Fig. 3]: on a target initialised to `|0⟩` the temporary AND equals the Toffoli. -/
theorem andCirc_Z : andCirc.unitary * Z3 = toffoliMat * Z3 := by
  rw [andCirc, unitary_append, unitary_append, unitary_cons, unitary_cons, unitary_cons,
    unitary_nil, one_mul, one_mul, andMid_unitary, embed_sS]
  ext y z
  simp only [Z3, Matrix.mul_diagonal]
  by_cases hz2 : z 2 = true
  · simp [hz2]
  simp only [hz2, Bool.false_eq_true, ↓reduceIte, mul_one]
  have hz2' : z 2 = false := by simpa using hz2
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_apply]
  simp only [← Matrix.mul_assoc, dpB_apply _ andPerm andPerm_invol, embed_hS_apply]
  by_cases hyz : y 0 = z 0 ∧ y 1 = z 1
  · obtain ⟨h0, h1⟩ := hyz
    obtain ⟨a, b, c, rfl⟩ := qubits3_eq y
    obtain ⟨a', b', c', rfl⟩ := qubits3_eq z
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hz2'
    subst h0 h1 hz2'
    rw [sum_qubits3]
    simp only [Fintype.sum_bool]
    cases a <;> cases b <;> cases c <;>
      simp (config := {decide := true}) [andPerm, andExp, cnotFun, hadamard, toffoliMat]
    all_goals (try ring_nf)
    all_goals (try simp only [ω_sub4 (by norm_num : 4 ≤ 4), ω_sub4 (by norm_num : 4 ≤ 5),
        ω_sub4 (by norm_num : 4 ≤ 6), ω_sub4 (by norm_num : 4 ≤ 7), ω_sub4 (by norm_num : 4 ≤ 8),
        ω_sub4 (by norm_num : 4 ≤ 9)])
    all_goals (try ring_nf)
    all_goals (try simp only [ω_sub4 (by norm_num : 4 ≤ 4), ω_sub4 (by norm_num : 4 ≤ 5)])
    all_goals (try ring_nf)
    all_goals exact sqrt2_inv_sq2
  · rw [Finset.sum_eq_zero, mul_zero]
    · simp only [toffoliMat, Matrix.of_apply]
      rw [if_neg (fun h => hyz ⟨h.1, h.2.1⟩)]
    · intro x _
      by_cases hx : ∀ k : Fin 3, k ≠ 2 → y k = x k
      · have hx' : ¬ ∀ k : Fin 3, k ≠ 2 → andPerm x k = z k := by
          intro hk
          apply hyz
          have a0 := hk 0 (by decide); have a1 := hk 1 (by decide)
          simp only [andPerm, cnotFun] at a0 a1
          exact ⟨(hx 0 (by decide)).trans (by simpa using a0), (hx 1 (by decide)).trans (by simpa using a1)⟩
        rw [if_neg hx']; ring
      · rw [if_neg hx]; ring

/-! ## Part 4: measurement-based uncomputation on three qubits -/

/-- CZ on wires 0,1 from CNOTs and S gates (a phase polynomial). -/
noncomputable def czCirc : Circuit CliffordTS 3 :=
  [cxS 0 1 (by decide), sS 1, sS 1, sS 1, cxS 0 1 (by decide), sS 0, sS 1]

/-- `X = H S S H` on wire 2. -/
noncomputable def xCirc : Circuit CliffordTS 3 := [hS 2, sS 2, sS 2, hS 2]

noncomputable def fixCirc : Circuit CliffordTS 3 := czCirc ++ xCirc

theorem czCirc_unitary :
    czCirc.unitary = Matrix.diagonal (fun x : Qubits 3 => if x 0 && x 1 then (-1 : ℂ) else 1) := by
  have hunit : czCirc.unitary = czCirc.unitary * permMatrix id := by
    rw [permMatrix_id, Matrix.mul_one]
  rw [hunit, czCirc]
  simp only [unitary_cons, unitary_nil, one_mul]
  simp only [embed_sS, embed_cxS]
  simp only [Matrix.mul_assoc, permMatrix_cnot_mul_diag_mul (0 : Fin 3) 1 (by decide),
    diag_mul_diag_mul]
  simp only [permMatrix_mul_permMatrix]
  have hid : (cnotFun (0 : Fin 3) 1 ∘ cnotFun 0 1 ∘ id : Qubits 3 → Qubits 3) = id := by
    funext x; exact cnotFun_invol 0 1 (by decide) x
  rw [hid, permMatrix_id, Matrix.mul_one]
  congr 1
  funext x
  simp only [← pow_add]
  cases h0 : x 0 <;> cases h1 : x 1 <;> simp [cnotFun, h0, h1, ω_pow_4] <;>
    simp only [ω_pow_8]

def flip2 (x : Qubits 3) : Qubits 3 := Function.update x 2 (!x 2)

theorem flip2_invol (x : Qubits 3) : flip2 (flip2 x) = x := by
  funext k; by_cases hk : k = 2
  · subst hk; simp [flip2]
  · simp [flip2, hk]

theorem rot_half_sq : rot (Real.pi / 2) * rot (Real.pi / 2) = pauliZ := by
  rw [rot, Matrix.diagonal_mul_diagonal, pauliZ]
  congr 1; funext a
  cases a
  · simp
  · simp only [ite_true]
    rw [← Complex.exp_add]
    have : ((Real.pi / 2 : ℝ) : ℂ) * Complex.I + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I =
        Real.pi * Complex.I := by push_cast; ring
    rw [this, Complex.exp_pi_mul_I]

theorem xCirc_unitary : xCirc.unitary = permMatrix flip2 := by
  rw [xCirc]
  simp only [unitary_cons, unitary_nil, one_mul]
  simp only [hS, sS, app1, Gate.ofMatrix1]
  rw [← embedOp_mul, ← embedOp_mul, ← embedOp_mul, ← submatrix1_mul, ← submatrix1_mul,
    ← submatrix1_mul, Matrix.mul_assoc hadamard, rot_half_sq,
    hadamard_pauliZ_hadamard, embedOp_submatrix1]
  ext y z
  simp only [Matrix.of_apply, permMatrix, pauliX]
  change (if ∀ a : Fin 3, a ≠ 2 → y a = z a then (if y 2 = z 2 then (0 : ℂ) else 1) else 0) =
    if y = flip2 z then 1 else 0
  by_cases h : y = flip2 z
  · subst h
    rw [if_pos (fun a ha => by simp [flip2, ha]), if_pos rfl]
    simp [flip2]
  · rw [if_neg h]
    split_ifs with h1 h2
    · rfl
    · exfalso; apply h; funext a
      by_cases ha : a = 2
      · subst ha; simp only [flip2, Function.update_self]
        cases hy : y 2 <;> cases hz : z 2 <;> simp_all
      · simp [flip2, ha, h1 a ha]
    · rfl

def Sx : Matrix (Qubits 3) (Qubits 3) ℂ :=
  Matrix.diagonal (fun x => if x 2 = (x 0 && x 1) then 1 else 0)

noncomputable def mbu3 (b : Bool) : Matrix (Qubits 3) (Qubits 3) ℂ :=
  if b then fixCirc.unitary * AdaptiveCircuit.proj (2 : Fin 3) true * embedOp (hS 2).gate.mat (hS 2).wires
  else AdaptiveCircuit.proj (2 : Fin 3) false * embedOp (hS 2).gate.mat (hS 2).wires

theorem mbu3_Sx (b : Bool) :
    mbu3 b * Sx = ((Real.sqrt 2 : ℂ))⁻¹ • (toffoliMat * Sx) := by
  ext y x
  obtain ⟨a, b', c, rfl⟩ := qubits3_eq y
  obtain ⟨a', b'', c', rfl⟩ := qubits3_eq x
  cases b
  · simp only [mbu3, Bool.false_eq_true, ↓reduceIte, Sx, Matrix.mul_diagonal, AdaptiveCircuit.proj,
      Matrix.diagonal_mul, embed_hS_apply, Matrix.smul_apply, toffoliMat, Matrix.of_apply, smul_eq_mul]
    cases a <;> cases b' <;> cases c <;> cases a' <;> cases b'' <;> cases c' <;>
      simp (config := {decide := true}) [hadamard]
  · simp only [mbu3, ↓reduceIte, Sx, Matrix.mul_diagonal, fixCirc, unitary_append, xCirc_unitary,
      czCirc_unitary, Matrix.mul_assoc, permMatrix_mul_apply flip2 flip2_invol, AdaptiveCircuit.proj,
      Matrix.diagonal_mul, embed_hS_apply, Matrix.smul_apply, toffoliMat, Matrix.of_apply, smul_eq_mul]
    cases a <;> cases b' <;> cases c <;> cases a' <;> cases b'' <;> cases c' <;>
      simp (config := {decide := true}) [hadamard, flip2]

theorem Sx_toffoli_Z : Sx * toffoliMat * Z3 = toffoliMat * Z3 := by
  ext y x
  obtain ⟨a, b, c, rfl⟩ := qubits3_eq y
  obtain ⟨a', b', c', rfl⟩ := qubits3_eq x
  simp only [Sx, Z3, Matrix.mul_diagonal, Matrix.diagonal_mul, toffoliMat, Matrix.of_apply]
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;>
    simp (config := {decide := true})

/-! ## Part 5: four wires, lifting and commutation facts -/

theorem ph_embedOp_diagonal {k n : ℕ} (d : Qubits k → ℂ) (w : Fin k ↪ Fin n) :
    embedOp (Matrix.diagonal d) w = Matrix.diagonal (fun x : Qubits n => d (fun i => x (w i))) := by
  ext y z
  simp only [embedOp, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hyz : y = z
  · subst hyz; simp; rfl
  · rw [if_neg hyz]
    split_ifs with h1 h2 <;> try rfl
    exfalso; apply hyz; funext a
    by_cases ha : a ∈ Set.range w
    · obtain ⟨i, rfl⟩ := ha; exact congrFun h2 i
    · exact h1 a ha

def lift3 (c : Circuit CliffordTS 3) : Circuit CliffordTS 4 :=
  c.map fun g => ⟨g.gate, g.mem, g.wires.trans toffoliWires⟩

theorem lift3_unitary (c : Circuit CliffordTS 3) :
    (lift3 c).unitary = embedOp c.unitary toffoliWires := by
  induction c with
  | nil => simp [lift3, unitary_nil, embedOp_one]
  | cons g cs ih =>
      simp only [lift3, List.map_cons, unitary_cons] at ih ⊢
      rw [ih, ← embedOp_trans, ← embedOp_mul]

def Z4 : Matrix (Qubits 4) (Qubits 4) ℂ := Matrix.diagonal (fun x => if x 3 then 0 else 1)

theorem Z4_eq : Z4 = embedOp Z3 toffoliWires := by
  rw [Z3, ph_embedOp_diagonal, Z4]; rfl

theorem proj_lift (b : Bool) :
    AdaptiveCircuit.proj (3 : Fin 4) b = embedOp (AdaptiveCircuit.proj (2 : Fin 3) b) toffoliWires := by
  rw [AdaptiveCircuit.proj, AdaptiveCircuit.proj, ph_embedOp_diagonal]; rfl

theorem hS_lift : embedOp (hS (3 : Fin 4)).gate.mat (hS (3 : Fin 4)).wires =
    embedOp (embedOp (hS (2 : Fin 3)).gate.mat (hS (2 : Fin 3)).wires) toffoliWires := by
  rw [embedOp_trans]; rfl

theorem perm_comm_diag {α : Type*} [Fintype α] [DecidableEq α] (f : α → α) (d : α → ℂ)
    (hd : ∀ x, d (f x) = d x) :
    permMatrix f * Matrix.diagonal d = Matrix.diagonal d * permMatrix f := by
  ext y z
  simp only [permMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
  by_cases h : y = f z
  · subst h; simp [hd]
  · simp [h]

theorem cnot_comm_Z4 (a t : Fin 4) (ht : t ≠ 3) :
    permMatrix (cnotFun a t) * Z4 = Z4 * permMatrix (cnotFun a t) :=
  perm_comm_diag _ _ (fun x => by simp [cnotFun, Ne.symm ht])

noncomputable def Rθ (θ : ℝ) : Matrix (Qubits 4) (Qubits 4) ℂ :=
  Matrix.diagonal (fun x => if x 3 then Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) else 1)

theorem embed_rot3 {S : Set Gate} (θ : ℝ) (h : Gate.ofMatrix1 (rot (2 * θ)) ∈ S) :
    embedOp (app1 (rot (2 * θ)) h (3 : Fin 4)).gate.mat (app1 (rot (2 * θ)) h (3 : Fin 4)).wires = Rθ θ :=
  ph_embedOp_diag1 (fun a => if a then Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) else 1) h 3

theorem mid_diag (θ : ℝ) :
    permMatrix (cnotFun (0 : Fin 4) 3) * Rθ θ * permMatrix (cnotFun (0 : Fin 4) 3) =
      Matrix.diagonal (fun x : Qubits 4 =>
        if xor (x 3) (x 0) then Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) else 1) := by
  rw [Rθ, Matrix.mul_assoc, permMatrix_cnot_mul_diag_mul (0 : Fin 4) 3 (by decide),
    permMatrix_mul_permMatrix]
  have hid : (cnotFun (0 : Fin 4) 3 ∘ cnotFun 0 3 : Qubits 4 → Qubits 4) = id := by
    funext x; exact cnotFun_invol 0 3 (by decide) x
  rw [hid, permMatrix_id, Matrix.mul_one]
  congr 1

theorem diag_comm {α : Type*} [Fintype α] [DecidableEq α] (d e : α → ℂ) :
    Matrix.diagonal d * Matrix.diagonal e = Matrix.diagonal e * Matrix.diagonal d := by
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]; congr 1; funext x; ring

theorem embed_Sx_diag : ∃ e : Qubits 4 → ℂ, embedOp Sx toffoliWires = Matrix.diagonal e :=
  ⟨_, by rw [Sx, ph_embedOp_diagonal]⟩

theorem chain_abstract {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L M Mid A T Pre Z X : Matrix ι ι ℂ) (r : ℂ)
    (F1 : Pre * Z = Z * Pre) (F2 : A * Z = T * Z) (F3 : T * Z = X * (T * Z))
    (F4 : Mid * X = X * Mid) (F5 : M * X = r • (T * X)) :
    L * M * Mid * A * Pre * Z = r • (L * T * Mid * T * Pre * Z) := by
  have hL : L * M * Mid * A * Pre * Z = r • (L * (T * (X * (Mid * ((T * Z) * Pre))))) := by
    simp only [Matrix.mul_assoc]
    rw [F1, ← Matrix.mul_assoc A Z Pre, F2, F3, Matrix.mul_assoc X, ← Matrix.mul_assoc Mid X, F4,
      Matrix.mul_assoc X Mid, ← Matrix.mul_assoc M X, F5]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  have hR : L * T * Mid * T * Pre * Z = L * (T * (X * (Mid * ((T * Z) * Pre)))) := by
    simp only [Matrix.mul_assoc]
    conv_lhs => rw [F1, ← Matrix.mul_assoc T Z Pre, F3, Matrix.mul_assoc X, ← Matrix.mul_assoc Mid X, F4,
      Matrix.mul_assoc X Mid]
    simp only [Matrix.mul_assoc]
  rw [hL, hR]

/-- The Kraus-level identity: for either measurement outcome,
`K_b Z = 2^{-1/2} U Z` where `U` is the published phase-halving unitary. -/
theorem kraus_identity (θ : ℝ) (Mbu : Matrix (Qubits 3) (Qubits 3) ℂ)
    (hMbu : Mbu * Sx = ((Real.sqrt 2 : ℂ))⁻¹ • (toffoliMat * Sx)) :
    permMatrix (cnotFun (0 : Fin 4) 1) * permMatrix (cnotFun (0 : Fin 4) 2) * embedOp Mbu toffoliWires *
        (permMatrix (cnotFun (0 : Fin 4) 3) * Rθ θ * permMatrix (cnotFun (0 : Fin 4) 3)) *
        embedOp andCirc.unitary toffoliWires *
        (permMatrix (cnotFun (0 : Fin 4) 2) * permMatrix (cnotFun (0 : Fin 4) 1) *
          permMatrix (cnotFun (2 : Fin 4) 0) * permMatrix (cnotFun (1 : Fin 4) 0)) * Z4 =
      ((Real.sqrt 2 : ℂ))⁻¹ •
        (permMatrix (cnotFun (0 : Fin 4) 1) * permMatrix (cnotFun (0 : Fin 4) 2) *
          embedOp toffoliMat toffoliWires *
          (permMatrix (cnotFun (0 : Fin 4) 3) * Rθ θ * permMatrix (cnotFun (0 : Fin 4) 3)) *
          embedOp toffoliMat toffoliWires *
          (permMatrix (cnotFun (0 : Fin 4) 2) * permMatrix (cnotFun (0 : Fin 4) 1) *
            permMatrix (cnotFun (2 : Fin 4) 0) * permMatrix (cnotFun (1 : Fin 4) 0)) * Z4) := by
  apply chain_abstract _ _ _ _ _ _ _ (embedOp Sx toffoliWires)
  · simp only [Matrix.mul_assoc, cnot_comm_Z4 1 0 (by decide)]
    simp only [← Matrix.mul_assoc, cnot_comm_Z4 2 0 (by decide)]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (permMatrix (cnotFun (0 : Fin 4) 1)) Z4,
      cnot_comm_Z4 0 1 (by decide)]
    simp only [← Matrix.mul_assoc, cnot_comm_Z4 0 2 (by decide)]
  · rw [Z4_eq, ← embedOp_mul, andCirc_Z, embedOp_mul]
  · rw [Z4_eq, ← embedOp_mul, ← embedOp_mul, ← Matrix.mul_assoc, Sx_toffoli_Z]
  · obtain ⟨e, he⟩ := embed_Sx_diag
    rw [he, mid_diag, diag_comm]
  · rw [← embedOp_mul, hMbu, ← embedOp_mul]
    ext y z; simp [embedOp, Matrix.smul_apply]

/-! ## Part 6: the query template, its budget and its channel -/

def ofCirc {n : ℕ} (c : Circuit CliffordTS n) (rest : HalvingQuery n) : HalvingQuery n :=
  c.foldr HalvingQuery.gate rest

theorem run_ofCirc {n : ℕ} (θ : ℝ) (c : Circuit CliffordTS n) (rest : HalvingQuery n) :
    (HalvingQuery.run θ (ofCirc c rest)).krausList =
      (HalvingQuery.run θ rest).krausList.map (· * c.unitary) := by
  induction c with
  | nil => simp [ofCirc, unitary_nil]
  | cons g cs ih =>
      simp only [ofCirc, List.foldr_cons] at ih ⊢
      simp only [HalvingQuery.run, AdaptiveCircuit.krausList, ih, List.map_map, unitary_cons]
      congr 1; funext K; simp [Matrix.mul_assoc]

theorem gate_ofMatrix1_ne {A B : Matrix Bool Bool ℂ} (h : A false true ≠ B false true) :
    Gate.ofMatrix1 A ≠ Gate.ofMatrix1 B := by
  intro hAB
  simp only [Gate.ofMatrix1, Gate.mk.injEq, heq_eq_eq, true_and] at hAB
  exact h (by simpa using congrFun (congrFun hAB (fun _ => false)) (fun _ => true))

theorem ω_ne_ω_sq : ω ^ 2 ≠ ω := by
  intro h
  have h0 : ω ≠ 0 := Complex.exp_ne_zero _
  have h1 : ω = 1 := by
    have : ω * (ω - 1) = 0 := by rw [mul_sub, ← sq, h]; ring
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' h0
    · exact sub_eq_zero.mp h'
  have h4 := ω_pow_4; rw [h1] at h4; norm_num at h4

theorem hS_ne {n : ℕ} (q : Fin n) : (hS q).gate ≠ tGate :=
  gate_ofMatrix1_ne (by simp [hadamard, gateT])

theorem cxS_ne {n : ℕ} (a t : Fin n) (h : a ≠ t) : (cxS a t h).gate ≠ tGate := by
  intro hg
  have := congrArg Gate.arity hg
  simp [cxS, cnotApp, Gate.ofMatrix2, tGate, Gate.ofMatrix1] at this

theorem sS_ne {n : ℕ} (q : Fin n) : (sS q).gate ≠ tGate := by
  intro hg
  simp only [sS, app1, tGate, Gate.ofMatrix1, Gate.mk.injEq, heq_eq_eq, true_and] at hg
  have := congrFun (congrFun hg (fun _ => true)) (fun _ => true)
  simp only [Matrix.submatrix_apply, rot, gateT, Matrix.diagonal_apply_eq, ite_true] at this
  apply ω_ne_ω_sq
  rw [ω_sq, this]; rfl

theorem tS_eq {n : ℕ} (q : Fin n) : (tS q).gate = tGate := rfl

theorem budget_gate_ne {n : ℕ} (g : GateApp CliffordTS n) (hg : g.gate ≠ tGate)
    (rest : HalvingQuery n) (q t : ℕ) :
    (HalvingQuery.gate g rest).budget q t = rest.budget q t := by
  simp [HalvingQuery.budget, hg]

theorem budget_gate_T {n : ℕ} (g : GateApp CliffordTS n) (hg : g.gate = tGate)
    (rest : HalvingQuery n) (q t : ℕ) :
    (HalvingQuery.gate g rest).budget q t = (0 < t ∧ rest.budget q (t - 1)) := by
  simp [HalvingQuery.budget, hg]

noncomputable def preC : Circuit CliffordTS 4 :=
  [cxS 1 0 (by decide), cxS 2 0 (by decide), cxS 0 1 (by decide), cxS 0 2 (by decide)]
noncomputable def finC : Circuit CliffordTS 4 := [cxS 0 2 (by decide), cxS 0 1 (by decide)]

/-- The template: Fig. 1 (right) with the first Toffoli replaced by the temporary AND
and the second by measurement-based uncomputation (Appendix B). -/
noncomputable def template : HalvingQuery 4 :=
  ofCirc preC (ofCirc (lift3 andCirc) (ofCirc [cxS 0 3 (by decide)]
    (.oracle 3 (ofCirc [cxS 0 3 (by decide), hS 3]
      (.measure 3 (fun b => if b then ofCirc (lift3 fixCirc ++ finC) .stop else ofCirc finC .stop))))))

theorem template_budget : template.budget 1 4 := by
  simp only [template, ofCirc, preC, finC, lift3, andCirc, andMid, fixCirc, czCirc, xCirc,
    List.foldr_cons, List.foldr_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.foldr_append]
  simp [HalvingQuery.budget, hS_ne, sS_ne, cxS_ne, tS_eq]

/-! ## Part 7: Kraus operators and the channel identity -/

noncomputable def Wcore (θ : ℝ) : Matrix (Qubits 4) (Qubits 4) ℂ :=
  Circuit.unitary [cxS (0 : Fin 4) 3 (by decide), hS 3] * (Rθ θ * (Circuit.unitary [cxS (0 : Fin 4) 3 (by decide)] *
    ((lift3 andCirc).unitary * preC.unitary)))

theorem template_kraus (θ : ℝ) :
    (HalvingQuery.run θ template).krausList =
      [finC.unitary * (AdaptiveCircuit.proj (3 : Fin 4) false * Wcore θ),
       (lift3 fixCirc ++ finC).unitary * (AdaptiveCircuit.proj (3 : Fin 4) true * Wcore θ)] := by
  simp only [template, run_ofCirc, HalvingQuery.run, AdaptiveCircuit.krausList, Bool.false_eq_true,
    ↓reduceIte, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.map_map,
    Function.comp_def, one_mul, Wcore, embed_rot3]
  simp only [Matrix.mul_assoc]

theorem krausList_asAdaptive {S : Set Gate} {n : ℕ} (c : Circuit S n) :
    (asAdaptive c).krausList = [c.unitary] := by
  induction c with
  | nil => rfl
  | cons g cs ih =>
      simp only [asAdaptive, List.foldr_cons] at ih ⊢
      rw [AdaptiveCircuit.krausList, ih, unitary_cons]; rfl

theorem U_eq (θ : ℝ) :
    (phaseHalving θ).unitary =
      permMatrix (cnotFun (0 : Fin 4) 1) * permMatrix (cnotFun (0 : Fin 4) 2) *
          embedOp toffoliMat toffoliWires *
          (permMatrix (cnotFun (0 : Fin 4) 3) * Rθ θ * permMatrix (cnotFun (0 : Fin 4) 3)) *
          embedOp toffoliMat toffoliWires *
          (permMatrix (cnotFun (0 : Fin 4) 2) * permMatrix (cnotFun (0 : Fin 4) 1) *
            permMatrix (cnotFun (2 : Fin 4) 0) * permMatrix (cnotFun (1 : Fin 4) 0)) := by
  simp only [phaseHalving, unitary_cons, unitary_nil, one_mul, embedOp_cnotApp, embed_rot3]
  simp only [Matrix.mul_assoc]; rfl

theorem K_forms (θ : ℝ) (b : Bool) :
    (if b then (lift3 fixCirc ++ finC).unitary * (AdaptiveCircuit.proj (3 : Fin 4) true * Wcore θ)
      else finC.unitary * (AdaptiveCircuit.proj (3 : Fin 4) false * Wcore θ)) =
    permMatrix (cnotFun (0 : Fin 4) 1) * permMatrix (cnotFun (0 : Fin 4) 2) *
        embedOp (mbu3 b) toffoliWires *
        (permMatrix (cnotFun (0 : Fin 4) 3) * Rθ θ * permMatrix (cnotFun (0 : Fin 4) 3)) *
        embedOp andCirc.unitary toffoliWires *
        (permMatrix (cnotFun (0 : Fin 4) 2) * permMatrix (cnotFun (0 : Fin 4) 1) *
          permMatrix (cnotFun (2 : Fin 4) 0) * permMatrix (cnotFun (1 : Fin 4) 0)) := by
  have hfin : finC.unitary = permMatrix (cnotFun (0 : Fin 4) 1) * permMatrix (cnotFun (0 : Fin 4) 2) := by
    simp only [finC, unitary_cons, unitary_nil, one_mul, embed_cxS]
  have hpre : preC.unitary = permMatrix (cnotFun (0 : Fin 4) 2) * permMatrix (cnotFun (0 : Fin 4) 1) *
      permMatrix (cnotFun (2 : Fin 4) 0) * permMatrix (cnotFun (1 : Fin 4) 0) := by
    simp only [preC, unitary_cons, unitary_nil, one_mul, embed_cxS, Matrix.mul_assoc]
  have hW : Wcore θ = embedOp (embedOp (hS (2 : Fin 3)).gate.mat (hS (2 : Fin 3)).wires) toffoliWires *
      (permMatrix (cnotFun (0 : Fin 4) 3) * Rθ θ * permMatrix (cnotFun (0 : Fin 4) 3)) *
      embedOp andCirc.unitary toffoliWires * preC.unitary := by
    simp only [Wcore, unitary_cons, unitary_nil, one_mul, embed_cxS, lift3_unitary, hS_lift,
      Matrix.mul_assoc]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, mbu3, hfin, hW, hpre, proj_lift, embedOp_mul,
      Matrix.mul_assoc]
  · simp only [↓reduceIte, mbu3, unitary_append, hfin, lift3_unitary, hW, hpre, proj_lift, embedOp_mul,
      Matrix.mul_assoc]

theorem kron_one_diag {m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℂ) :
    ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ Matrix.diagonal d) =
      Matrix.diagonal (fun p : Fin m × ι => d p.2) := by
  rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]; congr 1; funext p; simp

theorem zeroLast_sandwich {m : ℕ} (ρ : Matrix (Fin m × Qubits 3) (Fin m × Qubits 3) ℂ) :
    zeroLast ρ = ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ Z4) * zeroLast ρ *
      ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ Z4)ᴴ := by
  rw [Z4, kron_one_diag]
  ext x y
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hl : (Fin.last 3 : Fin 4) = 3 := rfl
  simp only [zeroLast, Matrix.of_apply, hl, Pi.star_apply]
  by_cases hx : x.2 3 <;> by_cases hy : y.2 3 <;> simp [hx, hy]

theorem kraus_term {m : ℕ} (K U : Matrix (Qubits 4) (Qubits 4) ℂ)
    (hK : K * Z4 = ((Real.sqrt 2 : ℂ))⁻¹ • (U * Z4))
    (X : Matrix (Fin m × Qubits 4) (Fin m × Qubits 4) ℂ)
    (hX : X = ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ Z4) * X * ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ Z4)ᴴ) :
    ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K) * X * ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ K)ᴴ =
      (1 / 2 : ℂ) • (((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ U) * X * ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ U)ᴴ) := by
  have key : ∀ V : Matrix (Qubits 4) (Qubits 4) ℂ,
      ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ V) * X * ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ V)ᴴ =
        ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (V * Z4)) * X *
          ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (V * Z4))ᴴ := by
    intro V
    conv_lhs => rw [hX]
    have h1 : ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ (V * Z4)) =
        ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ V) * ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ Z4) := by
      rw [← Matrix.mul_kronecker_mul, one_mul]
    rw [h1, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [key K, key U, hK, Matrix.kronecker_smul, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  congr 1
  rw [mul_comm, Complex.star_def, map_inv₀, Complex.conj_ofReal, sqrt2_inv_sq]

theorem compress0 (K : Matrix (Qubits (4 + 0)) (Qubits (4 + 0)) ℂ) (j : Qubits 0) :
    AdaptiveCircuit.ancillaCompress (n := 4) K j = K := by
  ext x y
  simp only [AdaptiveCircuit.ancillaCompress, Matrix.of_apply]
  rw [Fin.append_right_nil _ _ rfl, Fin.append_right_nil _ _ rfl]
  rfl

theorem solution :
    ∃ (a : ℕ) (P : HalvingQuery (4 + a)), P.budget 1 4 ∧
      ∀ (θ : ℝ) (m : ℕ) (ρ : Matrix (Fin m × Qubits 3) (Fin m × Qubits 3) ℂ),
        AdaptiveCircuit.dataChannelRef (n := 4) (a := a) (P.run θ) m (zeroLast ρ) =
          (asAdaptive (phaseHalving θ)).channelRef m (zeroLast ρ) := by
  refine ⟨0, template, template_budget, fun θ m ρ => ?_⟩
  rw [AdaptiveCircuit.dataChannelRef, template_kraus, Fintype.sum_unique]
  simp only [compress0, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [AdaptiveCircuit.channelRef, krausList_asAdaptive, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero]
  have hX := zeroLast_sandwich ρ
  have hK : ∀ b : Bool, (if b then (lift3 fixCirc ++ finC).unitary * (AdaptiveCircuit.proj (3 : Fin 4) true * Wcore θ)
      else finC.unitary * (AdaptiveCircuit.proj (3 : Fin 4) false * Wcore θ)) * Z4 =
      ((Real.sqrt 2 : ℂ))⁻¹ • ((phaseHalving θ).unitary * Z4) := by
    intro b
    rw [K_forms, U_eq]
    exact kraus_identity θ (mbu3 b) (mbu3_Sx b)
  have hf := hK false
  have ht := hK true
  simp only [Bool.false_eq_true, ↓reduceIte] at hf ht
  rw [kraus_term _ _ hf _ hX, kraus_term _ _ ht _ hX, ← add_smul]
  norm_num

end PHHelpers
