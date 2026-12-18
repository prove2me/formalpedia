-- Prove2me | solution 1 for TriangleMagic.theorem_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:18:56.609784+00:00
-- url     : https://prove2.me/submissions/aa26a112-c587-4877-96c0-b6336334016b

import Mathlib
import Definitions.hex_e1.hex_21.Def_TriangleMagic_Witness

set_option autoImplicit false

open scoped Kronecker ComplexOrder

open QThermalClassical QThermalClassical.Supplement TriangleMagic Matrix

namespace W77T

/-! ## Single-qubit Paulis and tensor products -/

lemma sum_prod_univ {Q : Type} [Fintype Q] [DecidableEq Q] (g : Q → Bool → ℂ) :
    ∑ x : Q → Bool, ∏ q, g q (x q) = ∏ q, ∑ b, g q b := by
  rw [Finset.prod_univ_sum (fun _ => Finset.univ) g, Fintype.piFinset_univ]

lemma pauli1_zero : pauli1 0 = 1 := by simp [pauli1]

lemma pauli1_mul_self (a : Fin 4) : pauli1 a * pauli1 a = 1 := by
  fin_cases a <;> ext b c <;> cases b <;> cases c <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply,
      Fintype.sum_bool, Matrix.one_apply]

lemma pauli1_trace (a : Fin 4) : (pauli1 a).trace = if a = 0 then 2 else 0 := by
  fin_cases a <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.trace,
      Fintype.sum_bool, Matrix.one_apply] <;> norm_num

lemma pauli1_ff (a : Fin 4) : pauli1 a false false = if a = 0 ∨ a = 3 then 1 else 0 := by
  fin_cases a <;> simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ]

lemma pauli1_ft (a : Fin 4) (ha : a = 0 ∨ a = 3) : pauli1 a false true = 0 := by
  rcases ha with rfl | rfl <;> simp [pauli1, QAlgorithms.pauliZ]

lemma pauli1_tf (a : Fin 4) (ha : a = 0 ∨ a = 3) : pauli1 a true false = 0 := by
  rcases ha with rfl | rfl <;> simp [pauli1, QAlgorithms.pauliZ]

lemma tensorOp_mul {Q : Type} [Fintype Q] [DecidableEq Q] (M N : Q → Matrix Bool Bool ℂ) :
    tensorOp M * tensorOp N = tensorOp (fun q => M q * N q) := by
  ext a c
  simp only [tensorOp, Matrix.mul_apply, Matrix.of_apply]
  simp_rw [← Finset.prod_mul_distrib]
  exact sum_prod_univ (fun q b => M q (a q) b * N q b (c q))

lemma tensorOp_one {Q : Type} [Fintype Q] [DecidableEq Q] :
    tensorOp (fun _ : Q => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext a c
  simp only [tensorOp, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.prod_boole]
  congr 1
  apply propext
  exact ⟨fun h => funext h, fun h q => by rw [h]⟩

lemma trace_tensorOp {Q : Type} [Fintype Q] [DecidableEq Q] (M : Q → Matrix Bool Bool ℂ) :
    (tensorOp M).trace = ∏ q, (M q).trace := by
  simp only [Matrix.trace, Matrix.diag, tensorOp, Matrix.of_apply]
  exact sum_prod_univ (fun q b => M q b b)

lemma pauliOp_zero {Q : Type} [Fintype Q] [DecidableEq Q] : pauliOp (0 : PauliWord Q) = 1 := by
  simp only [pauliOp, Pi.zero_apply, pauli1_zero]
  exact tensorOp_one

lemma pauliOp_mul_self {Q : Type} [Fintype Q] [DecidableEq Q] (P : PauliWord Q) :
    pauliOp P * pauliOp P = 1 := by
  rw [pauliOp, tensorOp_mul]
  simp only [pauli1_mul_self]
  exact tensorOp_one

lemma trace_pauliOp_ne {Q : Type} [Fintype Q] [DecidableEq Q] (P : PauliWord Q) (hP : P ≠ 0) :
    (pauliOp P).trace = 0 := by
  rw [pauliOp, trace_tensorOp]
  obtain ⟨q, hq⟩ : ∃ q, P q ≠ 0 := by
    by_contra h
    push Not at h
    exact hP (funext h)
  apply Finset.prod_eq_zero (Finset.mem_univ q)
  rw [pauli1_trace, if_neg hq]

/-! ## Stabilizer groups -/

/-- The defining properties of the stabilizer group of a pure stabilizer state (without the
cardinality condition). -/
def SG {Q : Type} [Fintype Q] [DecidableEq Q] (S : Set (Op Q)) : Prop :=
  S ⊆ pauliGroup Q ∧ (1 : Op Q) ∈ S ∧ (∀ g ∈ S, ∀ h ∈ S, g * h ∈ S) ∧
    (∀ g ∈ S, ∀ h ∈ S, Commute g h) ∧ (-1 : Op Q) ∉ S

lemma pauliGroup_finite (Q : Type) [Fintype Q] [DecidableEq Q] : (pauliGroup Q).Finite := by
  have : pauliGroup Q = Set.range (fun jP : Fin 4 × PauliWord Q =>
      (Complex.I ^ (jP.1 : ℕ)) • pauliOp jP.2) := by
    ext M
    simp only [pauliGroup, Set.mem_setOf_eq, Set.mem_range, Prod.exists]
    constructor
    · rintro ⟨j, P, rfl⟩
      exact ⟨j, P, rfl⟩
    · rintro ⟨j, P, rfl⟩
      exact ⟨j, P, rfl⟩
  rw [this]
  exact Set.finite_range _

lemma SG.finite {Q : Type} [Fintype Q] [DecidableEq Q] {S : Set (Op Q)} (hS : SG S) :
    S.Finite :=
  (pauliGroup_finite Q).subset hS.1

lemma I_pow_sq (j : ℕ) : (Complex.I ^ j) ^ 2 = 1 ∨ (Complex.I ^ j) ^ 2 = -1 := by
  rw [← pow_mul, mul_comm, pow_mul, Complex.I_sq]
  rcases Nat.even_or_odd j with h | h
  · left; exact h.neg_one_pow
  · right; exact h.neg_one_pow

lemma SG.sq {Q : Type} [Fintype Q] [DecidableEq Q] {S : Set (Op Q)} (hS : SG S) {g : Op Q}
    (hg : g ∈ S) : g * g = 1 := by
  obtain ⟨j, P, rfl⟩ := hS.1 hg
  have hgg : ((Complex.I ^ (j : ℕ)) • pauliOp P) * ((Complex.I ^ (j : ℕ)) • pauliOp P) =
      ((Complex.I ^ (j : ℕ)) ^ 2) • (1 : Op Q) := by
    rw [smul_mul_smul_comm, pauliOp_mul_self, ← pow_two]
  rw [hgg]
  rcases I_pow_sq (j : ℕ) with h | h
  · rw [h, one_smul]
  · exfalso
    apply hS.2.2.2.2
    have := hS.2.2.1 _ hg _ hg
    rw [hgg, h, neg_one_smul] at this
    exact this

lemma SG.trace {Q : Type} [Fintype Q] [DecidableEq Q] {S : Set (Op Q)} (hS : SG S) {g : Op Q}
    (hg : g ∈ S) (hg1 : g ≠ 1) : g.trace = 0 := by
  obtain ⟨j, P, rfl⟩ := hS.1 hg
  by_cases hP : P = 0
  · exfalso
    subst hP
    rw [pauliOp_zero] at hg hg1
    have hsq := hS.sq hg
    rw [smul_mul_smul_comm, one_mul] at hsq
    have hsq' : Complex.I ^ (j : ℕ) * Complex.I ^ (j : ℕ) = 1 := by
      have := congrFun (congrFun hsq (fun _ => false)) (fun _ => false)
      simpa using this
    rcases mul_self_eq_one_iff.mp hsq' with h2 | h2
    · exact hg1 (by rw [h2, one_smul])
    · apply hS.2.2.2.2
      rw [h2, neg_one_smul] at hg
      exact hg
  · rw [Matrix.trace_smul, trace_pauliOp_ne P hP, smul_zero]


/-! ## The averaging projector of a stabilizer group -/

/-- `Π_S = |S|⁻¹ Σ_{g ∈ S} g`. -/
noncomputable def avgP {Q : Type} [Fintype Q] [DecidableEq Q] (S : Set (Op Q)) (hf : S.Finite) :
    Op Q :=
  ((hf.toFinset.card : ℂ)⁻¹) • ∑ g ∈ hf.toFinset, g

section avg

variable {Q : Type} [Fintype Q] [DecidableEq Q] {S : Set (Op Q)}

lemma card_ne_zero_of_SG (hS : SG S) (hf : S.Finite) : (hf.toFinset.card : ℂ) ≠ 0 := by
  have : 0 < hf.toFinset.card := Finset.card_pos.mpr ⟨1, by simpa using hS.2.1⟩
  exact_mod_cast this.ne'

lemma avgP_mul_left (hS : SG S) (hf : S.Finite) {h : Op Q} (hh : h ∈ S) :
    h * avgP S hf = avgP S hf := by
  unfold avgP
  rw [Matrix.mul_smul, Finset.mul_sum]
  congr 1
  apply Finset.sum_nbij' (fun g => h * g) (fun g => h * g)
  · intro g hg
    simp only [Set.Finite.mem_toFinset] at hg ⊢
    exact hS.2.2.1 h hh g hg
  · intro g hg
    simp only [Set.Finite.mem_toFinset] at hg ⊢
    exact hS.2.2.1 h hh g hg
  · intro g _
    rw [← mul_assoc, hS.sq hh, one_mul]
  · intro g _
    rw [← mul_assoc, hS.sq hh, one_mul]
  · intro g _
    rfl

lemma avgP_idem (hS : SG S) (hf : S.Finite) : avgP S hf * avgP S hf = avgP S hf := by
  have e : avgP S hf * avgP S hf =
      ((hf.toFinset.card : ℂ)⁻¹) • ∑ g ∈ hf.toFinset, g * avgP S hf := by
    calc avgP S hf * avgP S hf =
        (((hf.toFinset.card : ℂ)⁻¹) • ∑ g ∈ hf.toFinset, g) * avgP S hf := rfl
      _ = _ := by rw [Matrix.smul_mul, Finset.sum_mul]
  rw [e]
  have : ∀ g ∈ hf.toFinset, g * avgP S hf = avgP S hf := by
    intro g hg
    rw [Set.Finite.mem_toFinset] at hg
    exact avgP_mul_left hS hf hg
  rw [Finset.sum_congr rfl this, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (card_ne_zero_of_SG hS hf), one_smul]

lemma avgP_fix (hS : SG S) (hf : S.Finite) (v : (Q → Bool) → ℂ) (hv : ∀ g ∈ S, g *ᵥ v = v) :
    avgP S hf *ᵥ v = v := by
  unfold avgP
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
  have : ∀ g ∈ hf.toFinset, g *ᵥ v = v := by
    intro g hg
    rw [Set.Finite.mem_toFinset] at hg
    exact hv g hg
  rw [Finset.sum_congr rfl this, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (card_ne_zero_of_SG hS hf), one_smul]

lemma avgP_inv (hS : SG S) (hf : S.Finite) (v : (Q → Bool) → ℂ) {h : Op Q} (hh : h ∈ S) :
    h *ᵥ (avgP S hf *ᵥ v) = avgP S hf *ᵥ v := by
  rw [Matrix.mulVec_mulVec, avgP_mul_left hS hf hh]

lemma avgP_trace (hS : SG S) (hf : S.Finite) :
    (avgP S hf).trace = (2 : ℂ) ^ Fintype.card Q / (hf.toFinset.card : ℂ) := by
  unfold avgP
  rw [Matrix.trace_smul, Matrix.trace_sum, Finset.sum_eq_single (1 : Op Q)]
  · rw [Matrix.trace_one, Fintype.card_fun, Fintype.card_bool, smul_eq_mul]
    push_cast
    ring
  · intro g hg hg1
    rw [Set.Finite.mem_toFinset] at hg
    exact hS.trace hg hg1
  · intro h
    exact absurd (by simpa using hS.2.1) h

lemma avgP_finrank (hS : SG S) (hf : S.Finite) :
    (Module.finrank ℂ (LinearMap.range (Matrix.toLin' (avgP S hf))) : ℂ) =
      (2 : ℂ) ^ Fintype.card Q / (hf.toFinset.card : ℂ) := by
  have hidem : IsIdempotentElem (Matrix.toLin' (avgP S hf)) := by
    unfold IsIdempotentElem
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, avgP_idem hS hf]
  rw [← avgP_trace hS hf, ← Matrix.trace_toLin'_eq,
    ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hidem).trace]

end avg


lemma stab_range {Q : Type} [Fintype Q] [DecidableEq Q] {S : Set (Op Q)} (hS : SG S)
    (hf : S.Finite) (hcard : S.ncard = 2 ^ Fintype.card Q) (ψ : (Q → Bool) → ℂ) (hψ0 : ψ ≠ 0)
    (hfix : ∀ g ∈ S, g *ᵥ ψ = ψ) (v : (Q → Bool) → ℂ) : ∃ c : ℂ, avgP S hf *ᵥ v = c • ψ := by
  have hrank : Module.finrank ℂ (LinearMap.range (toLin' (avgP S hf))) = 1 := by
    have h := avgP_finrank hS hf
    rw [← Set.ncard_eq_toFinset_card S hf, hcard] at h
    push_cast at h
    rw [div_self (pow_ne_zero _ two_ne_zero)] at h
    exact_mod_cast h
  have hψmem : ψ ∈ LinearMap.range (toLin' (avgP S hf)) :=
    ⟨ψ, by rw [toLin'_apply, avgP_fix hS hf ψ hfix]⟩
  have hvmem : avgP S hf *ᵥ v ∈ LinearMap.range (toLin' (avgP S hf)) :=
    ⟨v, by rw [toLin'_apply]⟩
  have hne : (⟨ψ, hψmem⟩ : LinearMap.range (toLin' (avgP S hf))) ≠ 0 := by
    intro h
    apply hψ0
    exact congrArg Subtype.val h
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).mp hrank ⟨_, hvmem⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simpa using this.symm

/-! ## Post-selection on `|0^t⟩` -/

section proj

variable {n t : ℕ}

/-- `x ↦ x ⊗ 0^t`. -/
def ext (n t : ℕ) (x : Fin n → Bool) : Fin (n + t) → Bool := Fin.append x (fun _ => false)

lemma ext_castAdd (x : Fin n → Bool) (i : Fin n) : ext n t x (Fin.castAdd t i) = x i := by
  simp [ext]

lemma ext_natAdd (x : Fin n → Bool) (j : Fin t) : ext n t x (Fin.natAdd n j) = false := by
  simp [ext]

lemma ext_injective : Function.Injective (ext n t) := by
  intro x y h
  funext i
  have := congrFun h (Fin.castAdd t i)
  rwa [ext_castAdd, ext_castAdd] at this

/-- The first `n` bits. -/
def trunc (z : Fin (n + t) → Bool) : Fin n → Bool := fun i => z (Fin.castAdd t i)

lemma trunc_ext (x : Fin n → Bool) : trunc (t := t) (ext n t x) = x := by
  funext i
  exact ext_castAdd x i

lemma mem_range_ext_iff (z : Fin (n + t) → Bool) :
    z ∈ Set.range (ext n t) ↔ ∀ j : Fin t, z (Fin.natAdd n j) = false := by
  constructor
  · rintro ⟨x, rfl⟩ j
    exact ext_natAdd x j
  · intro h
    refine ⟨trunc z, ?_⟩
    funext q
    refine Fin.addCases (fun i => ?_) (fun j => ?_) q
    · rw [ext_castAdd]
      rfl
    · rw [ext_natAdd, h j]

lemma sum_ext {M : Type} [AddCommMonoid M] (f : (Fin (n + t) → Bool) → M)
    (hf : ∀ z, z ∉ Set.range (ext n t) → f z = 0) :
    ∑ z, f z = ∑ y, f (ext n t y) := by
  classical
  rw [← Finset.sum_image (s := Finset.univ) (g := ext n t)
    (fun x _ y _ h => ext_injective h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro z _ hz
  apply hf
  rintro ⟨y, rfl⟩
  exact hz (Finset.mem_image_of_mem _ (Finset.mem_univ y))

/-- Restriction `M ↦ (I ⊗ ⟨0^t|) M (I ⊗ |0^t⟩)`. -/
def rM (M : Op (Fin (n + t))) : Op (Fin n) := Matrix.of fun x y => M (ext n t x) (ext n t y)

/-- `M` maps `ℂ^{2^n} ⊗ |0^t⟩` into itself and its orthogonal complement into itself. -/
def GoodRC (M : Op (Fin (n + t))) : Prop :=
  ∀ x z, z ∉ Set.range (ext n t) → M (ext n t x) z = 0 ∧ M z (ext n t x) = 0

lemma rM_mul (M N : Op (Fin (n + t))) (hM : GoodRC M) : rM (M * N) = rM M * rM N := by
  ext x y
  simp only [rM, Matrix.of_apply, Matrix.mul_apply]
  exact sum_ext _ (fun z hz => by rw [(hM x z hz).1, zero_mul])

lemma GoodRC_mul (M N : Op (Fin (n + t))) (hM : GoodRC M) (hN : GoodRC N) : GoodRC (M * N) := by
  intro x z hz
  constructor
  · rw [Matrix.mul_apply, sum_ext _ (fun w hw => by rw [(hM x w hw).1, zero_mul])]
    apply Finset.sum_eq_zero
    intro y _
    rw [(hN y z hz).1, mul_zero]
  · rw [Matrix.mul_apply, sum_ext _ (fun w hw => by rw [(hN x w hw).2, mul_zero])]
    apply Finset.sum_eq_zero
    intro y _
    rw [(hM y z hz).2, zero_mul]

lemma rM_one : rM (1 : Op (Fin (n + t))) = 1 := by
  ext x y
  simp only [rM, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h, if_neg (fun h' => h (ext_injective h'))]

lemma GoodRC_one : GoodRC (1 : Op (Fin (n + t))) := by
  intro x z hz
  constructor
  · rw [Matrix.one_apply, if_neg]
    rintro rfl
    exact hz ⟨x, rfl⟩
  · rw [Matrix.one_apply, if_neg]
    rintro rfl
    exact hz ⟨x, rfl⟩

lemma rM_mulVec (M : Op (Fin (n + t))) (hM : GoodRC M) (ψ : (Fin (n + t) → Bool) → ℂ) :
    rM M *ᵥ (fun y => ψ (ext n t y)) = fun x => (M *ᵥ ψ) (ext n t x) := by
  funext x
  simp only [Matrix.mulVec, dotProduct, rM, Matrix.of_apply]
  exact (sum_ext (fun z => M (ext n t x) z * ψ z)
    (fun z hz => by rw [(hM x z hz).1, zero_mul])).symm

/-- A Pauli word acting as `I` or `Z` on the last `t` qubits. -/
def GoodW (P : PauliWord (Fin (n + t))) : Prop :=
  ∀ j : Fin t, P (Fin.natAdd n j) = 0 ∨ P (Fin.natAdd n j) = 3

lemma pauliOp_apply {Q : Type} [Fintype Q] (P : PauliWord Q) (a b : Q → Bool) :
    pauliOp P a b = ∏ q, pauli1 (P q) (a q) (b q) := rfl

lemma GoodRC_pauli (P : PauliWord (Fin (n + t))) (hP : GoodW P) (c : ℂ) :
    GoodRC (c • pauliOp P) := by
  intro x z hz
  rw [mem_range_ext_iff] at hz
  push Not at hz
  obtain ⟨j, hj⟩ := hz
  have hj' : z (Fin.natAdd n j) = true := by simpa using hj
  constructor
  · rw [Matrix.smul_apply, pauliOp_apply, Finset.prod_eq_zero (Finset.mem_univ (Fin.natAdd n j)),
      smul_zero]
    rw [ext_natAdd, hj']
    exact pauli1_ft _ (hP j)
  · rw [Matrix.smul_apply, pauliOp_apply, Finset.prod_eq_zero (Finset.mem_univ (Fin.natAdd n j)),
      smul_zero]
    rw [ext_natAdd, hj']
    exact pauli1_tf _ (hP j)

lemma rM_pauli (P : PauliWord (Fin (n + t))) (hP : GoodW P) (c : ℂ) :
    rM (c • pauliOp P) = c • pauliOp (fun i => P (Fin.castAdd t i)) := by
  ext x y
  simp only [rM, Matrix.of_apply, Matrix.smul_apply, pauliOp_apply]
  congr 1
  rw [Fin.prod_univ_add]
  simp only [ext_castAdd, ext_natAdd]
  have : ∏ j : Fin t, pauli1 (P (Fin.natAdd n j)) false false = 1 := by
    apply Finset.prod_eq_one
    intro j _
    rw [pauli1_ff, if_pos (hP j)]
  rw [this, mul_one]

lemma pauli_ext_zero (P : PauliWord (Fin (n + t))) (hP : ¬ GoodW P) (x y : Fin n → Bool) :
    pauliOp P (ext n t x) (ext n t y) = 0 := by
  unfold GoodW at hP
  push Not at hP
  obtain ⟨j, hj1, hj2⟩ := hP
  rw [pauliOp_apply, Finset.prod_eq_zero (Finset.mem_univ (Fin.natAdd n j))]
  rw [ext_natAdd, ext_natAdd, pauli1_ff, if_neg (by tauto)]

lemma pauli1_flip_ne (a : Fin 4) (b : Bool) :
    pauli1 a b (if a = 1 ∨ a = 2 then !b else b) ≠ 0 := by
  fin_cases a <;> cases b <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.one_apply,
      Fin.ext_iff]

lemma GoodW_of_GoodRC (P : PauliWord (Fin (n + t))) (j0 : Fin 4)
    (h : GoodRC ((Complex.I ^ (j0 : ℕ)) • pauliOp P)) : GoodW P := by
  classical
  by_contra hP
  unfold GoodW at hP
  push Not at hP
  obtain ⟨j, hj1, hj2⟩ := hP
  set x : Fin n → Bool := fun _ => false
  set z : Fin (n + t) → Bool := fun q => if P q = 1 ∨ P q = 2 then !(ext n t x q) else ext n t x q
  have hz : z ∉ Set.range (ext n t) := by
    rw [mem_range_ext_iff]
    intro hall
    have := hall j
    simp only [z, ext_natAdd] at this
    have hP12 : P (Fin.natAdd n j) = 1 ∨ P (Fin.natAdd n j) = 2 := by
      have hlt := (P (Fin.natAdd n j)).isLt
      omega
    rw [if_pos hP12] at this
    simp at this
  have h1 := (h x z hz).1
  rw [Matrix.smul_apply, pauliOp_apply, smul_eq_mul] at h1
  rcases mul_eq_zero.mp h1 with h2 | h2
  · exact pow_ne_zero _ Complex.I_ne_zero h2
  · rw [Finset.prod_eq_zero_iff] at h2
    obtain ⟨q, _, hq⟩ := h2
    exact pauli1_flip_ne (P q) (ext n t x q) hq


/-- The post-selected stabilizer group. -/
def postGroup (S : Set (Op (Fin (n + t)))) : Set (Op (Fin n)) :=
  {g' | ∃ j : Fin 4, ∃ P : PauliWord (Fin (n + t)), (Complex.I ^ (j : ℕ)) • pauliOp P ∈ S ∧
    GoodW P ∧ g' = rM ((Complex.I ^ (j : ℕ)) • pauliOp P)}

lemma ne_zero_of_unit {Q : Type} [Fintype Q] [DecidableEq Q] (ψ : (Q → Bool) → ℂ)
    (h : ∑ a, ‖ψ a‖ ^ 2 = 1) : ψ ≠ 0 := by
  intro h0
  rw [h0] at h
  simp at h

theorem post_select (ψ : (Fin (n + t) → Bool) → ℂ) (hψ : IsStabilizerState ψ)
    (hφ : (fun x => ψ (ext n t x)) ≠ 0) :
    IsStabilizerState (((Real.sqrt (∑ x, ‖ψ (ext n t x)‖ ^ 2) : ℝ)⁻¹ : ℂ) •
      (fun x => ψ (ext n t x))) := by
  classical
  obtain ⟨hnorm, S, hsub, h1, hmul, hcomm, hneg, hcard, hfix⟩ := hψ
  have hSG : SG S := ⟨hsub, h1, hmul, hcomm, hneg⟩
  have hf := hSG.finite
  have hψ0 := ne_zero_of_unit ψ hnorm
  set φ : (Fin n → Bool) → ℂ := fun x => ψ (ext n t x) with hφdef
  set S' := postGroup (n := n) (t := t) S with hS'
  -- basic facts about `S'`
  have hfix' : ∀ g' ∈ S', g' *ᵥ φ = φ := by
    rintro g' ⟨j, P, hgS, hP, rfl⟩
    rw [hφdef, rM_mulVec _ (GoodRC_pauli P hP _), hfix _ hgS]
  have hsub' : S' ⊆ pauliGroup (Fin n) := by
    rintro g' ⟨j, P, hgS, hP, rfl⟩
    rw [rM_pauli P hP]
    exact ⟨j, fun i => P (Fin.castAdd t i), rfl⟩
  have h1' : (1 : Op (Fin n)) ∈ S' := by
    refine ⟨0, 0, ?_, fun j => Or.inl rfl, ?_⟩
    · simpa [pauliOp_zero] using h1
    · simp [pauliOp_zero, rM_one]
  have hprod : ∀ g ∈ S', ∀ h ∈ S', ∃ g₀ ∈ S, ∃ h₀ ∈ S, GoodRC g₀ ∧ GoodRC h₀ ∧
      g = rM g₀ ∧ h = rM h₀ := by
    rintro _ ⟨j, P, hgS, hP, rfl⟩ _ ⟨k, R, hhS, hR, rfl⟩
    exact ⟨_, hgS, _, hhS, GoodRC_pauli P hP _, GoodRC_pauli R hR _, rfl, rfl⟩
  have hclosed : ∀ g ∈ S', ∀ h ∈ S', g * h ∈ S' := by
    intro g hg h hh
    obtain ⟨g₀, hg₀, h₀, hh₀, hgg, hhg, rfl, rfl⟩ := hprod g hg h hh
    have hgh : g₀ * h₀ ∈ S := hmul g₀ hg₀ h₀ hh₀
    obtain ⟨j, P, hjP⟩ := hsub hgh
    have hgood : GoodRC (g₀ * h₀) := GoodRC_mul g₀ h₀ hgg hhg
    rw [hjP] at hgood
    have hP := GoodW_of_GoodRC P j hgood
    refine ⟨j, P, by rw [← hjP]; exact hgh, hP, ?_⟩
    rw [← rM_mul g₀ h₀ hgg, hjP]
  have hcomm' : ∀ g ∈ S', ∀ h ∈ S', Commute g h := by
    intro g hg h hh
    obtain ⟨g₀, hg₀, h₀, hh₀, hgg, hhg, rfl, rfl⟩ := hprod g hg h hh
    show rM g₀ * rM h₀ = rM h₀ * rM g₀
    rw [← rM_mul g₀ h₀ hgg, ← rM_mul h₀ g₀ hhg, (hcomm g₀ hg₀ h₀ hh₀).eq]
  have hneg' : (-1 : Op (Fin n)) ∉ S' := by
    intro hm
    have := hfix' _ hm
    rw [Matrix.neg_mulVec, Matrix.one_mulVec] at this
    apply hφ
    have h2 : (2 : ℂ) • φ = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← this]
      exact neg_add_cancel φ
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hSG' : SG S' := ⟨hsub', h1', hclosed, hcomm', hneg'⟩
  have hf' := hSG'.finite
  -- every `S'`-invariant vector is a multiple of `φ`
  have hinv : ∀ χ : (Fin n → Bool) → ℂ, (∀ g' ∈ S', g' *ᵥ χ = χ) → ∃ c : ℂ, χ = c • φ := by
    intro χ hχ
    set χt : (Fin (n + t) → Bool) → ℂ :=
      fun z => if z ∈ Set.range (ext n t) then χ (trunc z) else 0 with hχt
    have hχt_ext : ∀ y, χt (ext n t y) = χ y := by
      intro y
      simp only [hχt, Set.mem_range_self, if_true, trunc_ext]
    have hχt0 : ∀ z, z ∉ Set.range (ext n t) → χt z = 0 := by
      intro z hz
      simp only [hχt, if_neg hz]
    let good : Op (Fin (n + t)) → Prop := fun g =>
      ∃ j : Fin 4, ∃ P : PauliWord (Fin (n + t)), g = (Complex.I ^ (j : ℕ)) • pauliOp P ∧ GoodW P
    have heval : ∀ g ∈ S, ∀ x, (g *ᵥ χt) (ext n t x) = if good g then χ x else 0 := by
      intro g hg x
      split_ifs with hgood
      · obtain ⟨j, P, rfl, hP⟩ := hgood
        have hm : rM ((Complex.I ^ (j : ℕ)) • pauliOp P) ∈ S' := ⟨j, P, hg, hP, rfl⟩
        have := congrFun (rM_mulVec ((Complex.I ^ (j : ℕ)) • pauliOp P)
          (GoodRC_pauli P hP (Complex.I ^ (j : ℕ))) χt) x
        rw [← this]
        have e : (fun y => χt (ext n t y)) = χ := funext hχt_ext
        rw [e, hχ _ hm]
      · obtain ⟨j, P, rfl⟩ := hsub hg
        have hP : ¬ GoodW P := fun hP => hgood ⟨j, P, rfl, hP⟩
        simp only [Matrix.mulVec, dotProduct]
        rw [sum_ext _ (fun z hz => by rw [hχt0 z hz, mul_zero])]
        apply Finset.sum_eq_zero
        intro y _
        rw [Matrix.smul_apply, pauli_ext_zero P hP, smul_zero, zero_mul]
    obtain ⟨c₀, hc₀⟩ := stab_range hSG hf hcard ψ hψ0 hfix χt
    set T := hf.toFinset.filter good with hT
    have hTpos : (T.card : ℂ) ≠ 0 := by
      have : 0 < T.card := by
        apply Finset.card_pos.mpr
        refine ⟨1, ?_⟩
        simp only [hT, Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨h1, 0, 0, by simp [pauliOp_zero], fun j => Or.inl rfl⟩
      exact_mod_cast this.ne'
    have hsum : ∀ x, (T.card : ℂ) * χ x = (hf.toFinset.card : ℂ) * c₀ * φ x := by
      intro x
      have e1 : ∑ g ∈ hf.toFinset, (g *ᵥ χt) (ext n t x) = (T.card : ℂ) * χ x := by
        rw [Finset.sum_congr rfl (fun g hg => heval g ((Set.Finite.mem_toFinset hf).mp hg) x),
          Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have e2 : ∑ g ∈ hf.toFinset, (g *ᵥ χt) (ext n t x) =
          (hf.toFinset.card : ℂ) * c₀ * φ x := by
        have h3 : avgP S hf *ᵥ χt = ((hf.toFinset.card : ℂ)⁻¹) • ∑ g ∈ hf.toFinset, g *ᵥ χt := by
          unfold avgP
          rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
        have h4 : ∑ g ∈ hf.toFinset, g *ᵥ χt = (hf.toFinset.card : ℂ) • (c₀ • ψ) := by
          rw [← hc₀, h3, smul_smul, mul_inv_cancel₀ (card_ne_zero_of_SG hSG hf), one_smul]
        have h5 := congrFun h4 (ext n t x)
        rw [Finset.sum_apply] at h5
        rw [h5]
        simp only [Pi.smul_apply, smul_eq_mul, hφdef]
        ring
      rw [← e1, e2]
    refine ⟨(hf.toFinset.card : ℂ) * c₀ / (T.card : ℂ), ?_⟩
    funext x
    have := hsum x
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination this
  -- the rank of the averaging projector of `S'` is one
  have hrank : Module.finrank ℂ (LinearMap.range (toLin' (avgP S' hf'))) = 1 := by
    have hφmem : φ ∈ LinearMap.range (toLin' (avgP S' hf')) :=
      ⟨φ, by rw [toLin'_apply, avgP_fix hSG' hf' φ hfix']⟩
    have hne : (⟨φ, hφmem⟩ : LinearMap.range (toLin' (avgP S' hf'))) ≠ 0 := by
      intro h
      apply hφ
      exact congrArg Subtype.val h
    apply (finrank_eq_one_iff_of_nonzero' _ hne).mpr
    rintro ⟨w, v, rfl⟩
    obtain ⟨c, hc⟩ := hinv (avgP S' hf' *ᵥ v) (fun g' hg' => avgP_inv hSG' hf' v hg')
    refine ⟨c, ?_⟩
    apply Subtype.ext
    simp only [SetLike.val_smul, toLin'_apply]
    exact hc.symm
  have hcard' : S'.ncard = 2 ^ n := by
    have h := avgP_finrank hSG' hf'
    rw [hrank, Fintype.card_fin] at h
    rw [Set.ncard_eq_toFinset_card S' hf']
    have hc0 := card_ne_zero_of_SG hSG' hf'
    have h2 : (hf'.toFinset.card : ℂ) = (2 : ℂ) ^ n := by
      field_simp at h
      linear_combination h
    exact_mod_cast h2
  -- normalization
  have hsq : 0 < ∑ x, ‖φ x‖ ^ 2 := by
    obtain ⟨x, hx⟩ : ∃ x, φ x ≠ 0 := by
      by_contra h
      push Not at h
      exact hφ (funext h)
    exact Finset.sum_pos' (fun y _ => by positivity) ⟨x, Finset.mem_univ x, by
      have := norm_pos_iff.mpr hx
      positivity⟩
  refine ⟨?_, S', hsub', h1', hclosed, hcomm', hneg', ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    rw [← Finset.mul_sum]
    have hs : ‖((Real.sqrt (∑ x, ‖φ x‖ ^ 2) : ℝ)⁻¹ : ℂ)‖ ^ 2 = (∑ x, ‖φ x‖ ^ 2)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt hsq.le]
    rw [hs, inv_mul_cancel₀ hsq.ne']
  · rw [hcard', Fintype.card_fin]
  · intro g' hg'
    rw [Matrix.mulVec_smul, hfix' g' hg']


lemma trace_vecMulVec_self {Q : Type} [Fintype Q] [DecidableEq Q] (φ : (Q → Bool) → ℂ) :
    (vecMulVec φ (star φ)).trace = ((∑ x, ‖φ x‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, vecMulVec_apply, Pi.star_apply]
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

lemma vecMulVec_real_smul {Q : Type} (c : ℝ) (φ : (Q → Bool) → ℂ) :
    vecMulVec ((c : ℂ) • φ) (star ((c : ℂ) • φ)) = ((c ^ 2 : ℝ) : ℂ) • vecMulVec φ (star φ) := by
  ext x y
  simp only [vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, Matrix.smul_apply,
    star_mul', Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

/-- Post-selection maps `STAB_{n+t}` into the cone over `STAB_n`. -/
theorem rM_STAB (X : Op (Fin (n + t))) (hX : X ∈ (STAB : Set (Op (Fin (n + t)))))
    (ρ : Op (Fin n)) (a : ℝ) (ha : 0 < a) (hρ : rM X = (a : ℂ) • ρ) (htr : ρ.trace = 1) :
    ρ ∈ (STAB : Set (Op (Fin n))) := by
  classical
  rw [STAB, convexHull_eq] at hX
  obtain ⟨ι, T, w, z, hw0, hw1, hz, hcm⟩ := hX
  have hz' : ∀ i ∈ T, ∃ ψ, IsStabilizerState ψ ∧ z i = vecMulVec ψ (star ψ) := hz
  choose! ψ hψ hzψ using hz'
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
  set φ : ι → (Fin n → Bool) → ℂ := fun i x => ψ i (ext n t x) with hφ
  set s2 : ι → ℝ := fun i => ∑ x, ‖φ i x‖ ^ 2 with hs2
  have hs2nn : ∀ i, 0 ≤ s2 i := fun i => Finset.sum_nonneg (fun x _ => by positivity)
  have hrM : (a : ℂ) • ρ = ∑ i ∈ T, ((w i : ℝ) : ℂ) • vecMulVec (φ i) (star (φ i)) := by
    rw [← hρ, ← hcm]
    ext x y
    simp only [rM, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hzψ i hi]
    simp only [vecMulVec_apply, Pi.star_apply, hφ, Complex.real_smul, smul_eq_mul]
  -- trace identity
  have htrace : a = ∑ i ∈ T, w i * s2 i := by
    have h := congrArg Matrix.trace hrM
    rw [Matrix.trace_smul, htr, smul_eq_mul, mul_one, Matrix.trace_sum] at h
    simp only [Matrix.trace_smul, trace_vecMulVec_self, smul_eq_mul] at h
    have h2 : ((a : ℝ) : ℂ) = ((∑ i ∈ T, w i * s2 i : ℝ) : ℂ) := by
      rw [h, hs2]
      push_cast
      rfl
    exact_mod_cast h2
  -- the normalized post-selected states
  set φh : ι → (Fin n → Bool) → ℂ := fun i => (((Real.sqrt (s2 i)) : ℝ)⁻¹ : ℂ) • φ i with hφh
  set T' := T.filter (fun i => φ i ≠ 0) with hT'
  have hstab : ∀ i ∈ T', IsStabilizerState (φh i) := by
    intro i hi
    rw [hT', Finset.mem_filter] at hi
    exact post_select (ψ i) (hψ i hi.1) hi.2
  have hs2pos : ∀ i ∈ T', 0 < s2 i := by
    intro i hi
    rw [hT', Finset.mem_filter] at hi
    obtain ⟨x, hx⟩ : ∃ x, φ i x ≠ 0 := by
      by_contra h
      push Not at h
      exact hi.2 (funext h)
    exact Finset.sum_pos' (fun y _ => by positivity) ⟨x, Finset.mem_univ x, by
      have := norm_pos_iff.mpr hx
      positivity⟩
  have hzero : ∀ i ∈ T, i ∉ T' → s2 i = 0 := by
    intro i hi hi'
    rw [hT', Finset.mem_filter] at hi'
    push Not at hi'
    have := hi' hi
    simp only [hs2, this, Pi.zero_apply, norm_zero]
    norm_num
  have hzero' : ∀ i ∈ T, i ∉ T' → φ i = 0 := by
    intro i hi hi'
    rw [hT', Finset.mem_filter] at hi'
    push Not at hi'
    exact hi' hi
  have hsumT' : ∑ i ∈ T', w i * s2 i = a := by
    rw [htrace]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hi'
    rw [hzero i hi hi', mul_zero]
  have hproj : ∀ i ∈ T', vecMulVec (φh i) (star (φh i)) =
      (((s2 i)⁻¹ : ℝ) : ℂ) • vecMulVec (φ i) (star (φ i)) := by
    intro i hi
    simp only [hφh]
    have e : (((Real.sqrt (s2 i)) : ℝ)⁻¹ : ℂ) = (((Real.sqrt (s2 i))⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [e, vecMulVec_real_smul]
    congr 2
    rw [inv_pow, Real.sq_sqrt (hs2nn i)]
  rw [STAB, convexHull_eq]
  refine ⟨ι, T', fun i => w i * s2 i / a, fun i => vecMulVec (φh i) (star (φh i)), ?_, ?_, ?_, ?_⟩
  · intro i _
    exact div_nonneg (mul_nonneg (hw0 i (Finset.mem_of_mem_filter i ‹_›)) (hs2nn i)) ha.le
  · rw [← Finset.sum_div, hsumT', div_self ha.ne']
  · intro i hi
    exact ⟨φh i, hstab i hi, rfl⟩
  · have hsum1 : ∑ i ∈ T', w i * s2 i / a = 1 := by
      rw [← Finset.sum_div, hsumT', div_self ha.ne']
    rw [Finset.centerMass_eq_of_sum_1 _ _ hsum1]
    have e1 : ∑ i ∈ T', (w i * s2 i / a) • vecMulVec (φh i) (star (φh i)) =
        ((a⁻¹ : ℝ) : ℂ) • ∑ i ∈ T, ((w i : ℝ) : ℂ) • vecMulVec (φ i) (star (φ i)) := by
      rw [Finset.smul_sum]
      symm
      rw [← Finset.sum_subset (Finset.filter_subset (fun i => φ i ≠ 0) T)]
      · apply Finset.sum_congr rfl
        intro i hi
        rw [hproj i hi]
        ext x y
        simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
        have := (hs2pos i hi).ne'
        push_cast
        field_simp
      · intro i hi hi'
        rw [hzero' i hi hi']
        ext x y
        simp [vecMulVec_apply]
    rw [e1, ← hrM, smul_smul]
    push_cast
    rw [inv_mul_cancel₀ (by exact_mod_cast ha.ne'), one_smul]


/-! ## The block construction -/

/-- The isometry `|x⟩ ↦ |x⟩ ⊗ |0^t⟩`. -/
def Emb (n t : ℕ) : Matrix (Fin (n + t) → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun z x => if z = ext n t x then 1 else 0

/-- The projector onto the orthogonal complement of `ℂ^{2^n} ⊗ |0^t⟩`. -/
def complP (n t : ℕ) : Op (Fin (n + t)) :=
  Matrix.diagonal fun z => if z ∈ Set.range (ext n t) then 0 else 1

lemma Emb_isom : (Emb n t)ᴴ * Emb n t = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Emb, Matrix.of_apply, Matrix.one_apply]
  rw [sum_ext _ (fun z hz => by
    rw [if_neg (fun h => hz ⟨x, h.symm⟩), star_zero, zero_mul])]
  rw [Finset.sum_eq_single x]
  · simp only [if_true, star_one, one_mul]
    by_cases h : x = y
    · subst h; simp
    · rw [if_neg (fun h' => h (ext_injective h')), if_neg h]
  · intro y' _ hy'
    rw [if_neg (fun h => hy' (ext_injective h)), star_zero, zero_mul]
  · simp

lemma Emb_complP : (Emb n t)ᴴ * complP n t = 0 := by
  ext x z
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Emb, Matrix.of_apply, complP,
    Matrix.diagonal_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro w _
  by_cases h : w = ext n t x
  · subst h
    simp only [if_true, star_one, one_mul, Set.mem_range_self]
    split_ifs <;> rfl
  · simp [h]

lemma complP_Emb : complP n t * Emb n t = 0 := by
  ext z x
  simp only [Matrix.mul_apply, Emb, Matrix.of_apply, complP, Matrix.diagonal_apply,
    Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro w _
  by_cases h : w = ext n t x
  · subst h
    simp only [if_true, mul_one, Set.mem_range_self]
    split_ifs with h1 h2
    · rfl
    · exact absurd ⟨x, h1.symm⟩ h2
    · rfl
  · simp [h]

lemma complP_idem : complP n t * complP n t = complP n t := by
  rw [complP, Matrix.diagonal_mul_diagonal]
  congr 1
  funext z
  split_ifs <;> simp

lemma trace_complP :
    (complP n t).trace = (2 : ℂ) ^ (n + t) - (2 : ℂ) ^ n := by
  classical
  simp only [complP, Matrix.trace_diagonal]
  have h1 : ∑ z : Fin (n + t) → Bool, (if z ∈ Set.range (ext n t) then (0 : ℂ) else 1) =
      ∑ z : Fin (n + t) → Bool, (1 : ℂ) -
        ∑ z : Fin (n + t) → Bool, (if z ∈ Set.range (ext n t) then (1 : ℂ) else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z _
    split_ifs <;> simp
  rw [h1, sum_ext (fun z => if z ∈ Set.range (ext n t) then (1 : ℂ) else 0)
    (fun z hz => by rw [if_neg hz])]
  simp only [Set.mem_range_self, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  ring

lemma rM_eq (M : Op (Fin (n + t))) : rM M = (Emb n t)ᴴ * M * Emb n t := by
  ext x y
  simp only [rM, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Emb]
  rw [Finset.sum_eq_single (ext n t y)]
  · rw [Finset.sum_eq_single (ext n t x)]
    · simp
    · intro z _ hz
      simp [hz]
    · simp
  · intro w _ hw
    simp [hw]
  · simp

lemma rM_emb (ρ : Op (Fin n)) : rM (Emb n t * ρ * (Emb n t)ᴴ) = ρ := by
  rw [rM_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Emb_isom, Matrix.one_mul, Matrix.mul_assoc,
    Emb_isom, Matrix.mul_one]

lemma rM_complP : rM (complP n t) = 0 := by
  ext x y
  simp [rM, complP, Matrix.diagonal_apply]

lemma rM_add (A B : Op (Fin (n + t))) : rM (A + B) = rM A + rM B := by
  ext x y
  simp [rM]

lemma rM_smul (c : ℂ) (A : Op (Fin (n + t))) : rM (c • A) = c • rM A := by
  ext x y
  simp [rM]

lemma trace_emb (M : Op (Fin n)) : (Emb n t * M * (Emb n t)ᴴ).trace = M.trace := by
  rw [Matrix.trace_mul_cycle, Emb_isom, Matrix.one_mul]

/-- The block state `a ρ ⊗ |0^t⟩⟨0^t| + b (I − I ⊗ |0^t⟩⟨0^t|)`. -/
noncomputable def bigρ (ρ : Op (Fin n)) (a b : ℝ) : Op (Fin (n + t)) :=
  (a : ℂ) • (Emb n t * ρ * (Emb n t)ᴴ) + (b : ℂ) • complP n t

lemma rM_bigρ (ρ : Op (Fin n)) (a b : ℝ) : rM (bigρ (t := t) ρ a b) = (a : ℂ) • ρ := by
  rw [bigρ, rM_add, rM_smul, rM_smul, rM_emb, rM_complP, smul_zero, add_zero]

lemma bigρ_sq (ρ : Op (Fin n)) (a b : ℝ) :
    bigρ (t := t) ρ a b * bigρ ρ a b =
      ((a ^ 2 : ℝ) : ℂ) • (Emb n t * (ρ * ρ) * (Emb n t)ᴴ) + ((b ^ 2 : ℝ) : ℂ) • complP n t := by
  have e1 : (Emb n t * ρ * (Emb n t)ᴴ) * (Emb n t * ρ * (Emb n t)ᴴ) =
      Emb n t * (ρ * ρ) * (Emb n t)ᴴ := by
    calc (Emb n t * ρ * (Emb n t)ᴴ) * (Emb n t * ρ * (Emb n t)ᴴ)
        = Emb n t * ρ * ((Emb n t)ᴴ * Emb n t) * ρ * (Emb n t)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = Emb n t * (ρ * ρ) * (Emb n t)ᴴ := by
          rw [Emb_isom, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
  have e2 : (Emb n t * ρ * (Emb n t)ᴴ) * complP n t = 0 := by
    rw [Matrix.mul_assoc, Emb_complP, Matrix.mul_zero]
  have e3 : complP n t * (Emb n t * ρ * (Emb n t)ᴴ) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, complP_Emb, Matrix.zero_mul, Matrix.zero_mul]
  simp only [bigρ, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, e1, e2, e3, complP_idem,
    smul_zero, add_zero, zero_add, smul_smul]
  push_cast
  ring_nf

lemma purity_bigρ (ρ : Op (Fin n)) (a b : ℝ) :
    purity (bigρ (t := t) ρ a b) = a ^ 2 * purity ρ + b ^ 2 * ((2 : ℝ) ^ (n + t) - 2 ^ n) := by
  simp only [purity, ovl]
  rw [bigρ_sq, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_emb, trace_complP]
  have e : ((2 : ℂ) ^ (n + t) - 2 ^ n) = (((2 : ℝ) ^ (n + t) - 2 ^ n : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e]
  simp only [smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]


lemma bigρ_density (ρ : Op (Fin n)) (hρ : TriangleMagic.IsDensity ρ) (a b : ℝ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b * ((2 : ℝ) ^ (n + t) - 2 ^ n) = 1) :
    TriangleMagic.IsDensity (bigρ (t := t) ρ a b) := by
  refine ⟨?_, ?_⟩
  · apply Matrix.PosSemidef.add
    · exact (hρ.1.mul_mul_conjTranspose_same (Emb n t)).smul (Complex.zero_le_real.mpr ha)
    · apply Matrix.PosSemidef.smul _ (Complex.zero_le_real.mpr hb)
      apply Matrix.PosSemidef.diagonal
      intro z
      simp only [Pi.zero_apply]
      split_ifs <;> norm_num
  · rw [bigρ, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_emb, hρ.2,
      trace_complP]
    simp only [smul_eq_mul, mul_one]
    have := congrArg (fun r : ℝ => (r : ℂ)) hab
    push_cast at this
    linear_combination this

lemma bigρ_not_STAB (ρ : Op (Fin n)) (hρ : TriangleMagic.IsDensity ρ)
    (hρS : ρ ∉ (STAB : Set (Op (Fin n)))) (a b : ℝ) (ha : 0 < a) :
    bigρ (t := t) ρ a b ∉ (STAB : Set (Op (Fin (n + t)))) := by
  intro h
  exact hρS (rM_STAB _ h ρ a ha (rM_bigρ ρ a b) hρ.2)

end proj

/-! ## Pure states in the stabilizer polytope -/

lemma pure_in_STAB {Q : Type} [Fintype Q] [DecidableEq Q] (v : (Q → Bool) → ℂ)
    (hv : ∑ x, ‖v x‖ ^ 2 = 1) (hS : vecMulVec v (star v) ∈ (STAB : Set (Op Q))) :
    IsStabilizerState v := by
  classical
  rw [STAB, convexHull_eq] at hS
  obtain ⟨ι, T, w, z, hw0, hw1, hz, hcm⟩ := hS
  have hz' : ∀ i ∈ T, ∃ ψ, IsStabilizerState ψ ∧ z i = vecMulVec ψ (star ψ) := hz
  choose! ψ hψ hzψ using hz'
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hcm
  obtain ⟨i₀, hi₀T, hi₀⟩ : ∃ i ∈ T, 0 < w i := by
    by_contra h
    push Not at h
    have : ∑ i ∈ T, w i ≤ 0 := Finset.sum_nonpos h
    linarith
  set c : ℂ := star v ⬝ᵥ ψ i₀ with hc
  set u : (Q → Bool) → ℂ := ψ i₀ - c • v with hu
  have hvv : star v ⬝ᵥ v = 1 := by
    simp only [dotProduct, Pi.star_apply]
    have : ∀ x, star (v x) * v x = ((‖v x‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [this]
    rw [← Complex.ofReal_sum, hv, Complex.ofReal_one]
  have hvu : star v ⬝ᵥ u = 0 := by
    rw [hu, dotProduct_sub, dotProduct_smul, hvv, smul_eq_mul, mul_one, hc, sub_self]
  -- the quadratic form `M ↦ Re ⟨u, M u⟩`
  have hq : ∀ φ : (Q → Bool) → ℂ, (star u ⬝ᵥ (vecMulVec φ (star φ) *ᵥ u)).re =
      Complex.normSq (star φ ⬝ᵥ u) := by
    intro φ
    rw [vecMulVec_mulVec, op_smul_eq_smul, dotProduct_smul, smul_eq_mul]
    have e : star u ⬝ᵥ φ = star (star φ ⬝ᵥ u) := by
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [e, Complex.star_def, Complex.mul_conj]
    simp
  have hzero : (star u ⬝ᵥ (vecMulVec v (star v) *ᵥ u)).re = 0 := by
    rw [hq, hvu]
    simp
  rw [← hcm] at hzero
  have hsum : (star u ⬝ᵥ ((∑ i ∈ T, w i • z i) *ᵥ u)).re =
      ∑ i ∈ T, w i * Complex.normSq (star (ψ i) ⬝ᵥ u) := by
    rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hzψ i hi]
    have e : (w i • vecMulVec (ψ i) (star (ψ i))) *ᵥ u =
        ((w i : ℝ) : ℂ) • (vecMulVec (ψ i) (star (ψ i)) *ᵥ u) := by
      rw [← Matrix.smul_mulVec]
      congr 1
    rw [e, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul, hq]
  rw [hsum] at hzero
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun i hi =>
    mul_nonneg (hw0 i hi) (Complex.normSq_nonneg _))).mp hzero i₀ hi₀T
  have hψu : star (ψ i₀) ⬝ᵥ u = 0 := by
    rcases mul_eq_zero.mp hterm with h | h
    · linarith
    · exact Complex.normSq_eq_zero.mp h
  have huu : star u ⬝ᵥ u = 0 := by
    have e : star u ⬝ᵥ u = star (ψ i₀) ⬝ᵥ u - star c * (star v ⬝ᵥ u) := by
      rw [hu, star_sub, sub_dotProduct, star_smul, smul_dotProduct, smul_eq_mul]
    rw [e, hψu, hvu, mul_zero, sub_zero]
  have hu0 : u = 0 := by
    funext x
    have h2 : ∑ y, Complex.normSq (u y) = 0 := by
      have := congrArg Complex.re huu
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at this
      rw [← this]
      apply Finset.sum_congr rfl
      intro y _
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
      simp
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => Complex.normSq_nonneg (u y))).mp h2 x
      (Finset.mem_univ x)
    exact Complex.normSq_eq_zero.mp this
  have hψv : ψ i₀ = c • v := by
    have := hu0
    rw [hu, sub_eq_zero] at this
    exact this
  obtain ⟨hn, S, hsub, h1, hmul, hcomm, hneg, hcard, hfix⟩ := hψ i₀ hi₀T
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hψv
    rw [hψv] at hn
    simp at hn
  refine ⟨hv, S, hsub, h1, hmul, hcomm, hneg, hcard, fun g hg => ?_⟩
  have := hfix g hg
  rw [hψv, Matrix.mulVec_smul] at this
  exact smul_right_injective _ hc0 this

/-! ## A one-qubit non-stabilizer state -/

/-- `(2|0⟩ + |1⟩)/√5`. -/
noncomputable def v1 : (Fin 1 → Bool) → ℂ := fun x =>
  if x 0 then ((Real.sqrt 5 : ℝ)⁻¹ : ℂ) else (2 : ℂ) * ((Real.sqrt 5 : ℝ)⁻¹ : ℂ)

lemma sum_fin1 (f : (Fin 1 → Bool) → ℂ) :
    ∑ x, f x = f (fun _ => false) + f (fun _ => true) := by
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, add_comm]
  rfl

lemma v1_norm : ∑ x, ‖v1 x‖ ^ 2 = 1 := by
  have h5 : (0:ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have e : ∀ x : Fin 1 → Bool, ‖v1 x‖ ^ 2 = if x 0 then 1/5 else 4/5 := by
    intro x
    unfold v1
    split_ifs
    · rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg h5.le, inv_pow, hs]
      norm_num
    · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h5.le, mul_pow, inv_pow, hs]
      norm_num
  simp only [e]
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
  norm_num

lemma v1_not_stab : ¬ IsStabilizerState v1 := by
  rintro ⟨_, S, hsub, h1, hmul, hcomm, hneg, hcard, hfix⟩
  have hSG : SG S := ⟨hsub, h1, hmul, hcomm, hneg⟩
  have hf := hSG.finite
  obtain ⟨g, hgS, hg1⟩ : ∃ g ∈ S, g ≠ 1 := by
    by_contra h
    push Not at h
    have : S ⊆ {1} := fun g hg => h g hg
    have h2 := Set.ncard_le_ncard this (Set.finite_singleton 1)
    rw [Set.ncard_singleton, hcard] at h2
    norm_num at h2
  obtain ⟨j, P, rfl⟩ := hsub hgS
  have hfix' := hfix _ hgS
  have h5 : (Real.sqrt 5 : ℂ) ≠ 0 := by
    have : (0:ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    exact_mod_cast this.ne'
  have ef := congrFun hfix' (fun _ => false)
  have et := congrFun hfix' (fun _ => true)
  simp only [Matrix.mulVec, dotProduct, sum_fin1, Matrix.smul_apply, pauliOp_apply,
    Fin.prod_univ_one, smul_eq_mul, v1] at ef et
  set cI := Complex.I ^ (j : ℕ) with hcI
  have hP : P = fun _ => P 0 := by
    funext q
    rw [Subsingleton.elim q 0]
  generalize ha : P 0 = a at ef et hP
  have hs : ((Real.sqrt 5 : ℝ) : ℂ)⁻¹ ≠ 0 := inv_ne_zero h5
  fin_cases a
  · simp [pauli1] at ef et
    apply hg1
    show cI • pauliOp P = 1
    rw [ef, one_smul, hP]
    exact pauliOp_zero
  · simp [pauli1, QAlgorithms.pauliX] at ef et
    rw [ef] at et
    have h3 : (3 : ℂ) * ((Real.sqrt 5 : ℝ) : ℂ)⁻¹ = 0 := by linear_combination et
    rcases mul_eq_zero.mp h3 with h | h
    · norm_num at h
    · exact hs h
  · simp [pauli1, QAlgorithms.pauliY] at ef et
    have h3 : (5 : ℂ) * ((Real.sqrt 5 : ℝ) : ℂ)⁻¹ = 0 := by linear_combination -(2 * ef + et)
    rcases mul_eq_zero.mp h3 with h | h
    · norm_num at h
    · exact hs h
  · simp [pauli1, QAlgorithms.pauliZ] at ef et
    rw [ef] at et
    have h3 : (2 : ℂ) * ((Real.sqrt 5 : ℝ) : ℂ)⁻¹ = 0 := by linear_combination -et
    rcases mul_eq_zero.mp h3 with h | h
    · norm_num at h
    · exact hs h


/-! ## Existence of magic states and the purity bound -/

theorem magic_exists (k : ℕ) : ∃ ρ : Op (Fin (1 + k)), TriangleMagic.IsDensity ρ ∧
    ρ ∉ (STAB : Set (Op (Fin (1 + k)))) := by
  classical
  set w : (Fin (1 + k) → Bool) → ℂ :=
    fun z => if z ∈ Set.range (ext 1 k) then v1 (trunc z) else 0 with hw
  have hw_ext : ∀ y, w (ext 1 k y) = v1 y := by
    intro y
    simp only [hw, Set.mem_range_self, if_true, trunc_ext]
  have hw0 : ∀ z, z ∉ Set.range (ext 1 k) → w z = 0 := by
    intro z hz
    simp only [hw, if_neg hz]
  have hwn : ∑ z, ‖w z‖ ^ 2 = 1 := by
    rw [sum_ext (fun z => ‖w z‖ ^ 2) (fun z hz => by rw [hw0 z hz, norm_zero]; norm_num)]
    simp only [hw_ext]
    exact v1_norm
  refine ⟨vecMulVec w (star w), ⟨posSemidef_vecMulVec_self_star w, ?_⟩, ?_⟩
  · rw [trace_vecMulVec_self, hwn, Complex.ofReal_one]
  · intro h
    have hr : rM (n := 1) (t := k) (vecMulVec w (star w)) =
        ((1 : ℝ) : ℂ) • vecMulVec v1 (star v1) := by
      ext x y
      simp only [rM, Matrix.of_apply, vecMulVec_apply, Pi.star_apply, hw_ext,
        Complex.ofReal_one, one_smul]
    have htr : (vecMulVec v1 (star v1)).trace = 1 := by
      rw [trace_vecMulVec_self, v1_norm, Complex.ofReal_one]
    have h1 := rM_STAB _ h _ 1 one_pos hr htr
    exact v1_not_stab (pure_in_STAB v1 v1_norm h1)

lemma purity_bound {N : ℕ} (ρ : Op (Fin N)) (hρ : TriangleMagic.IsDensity ρ) :
    1 / ((2 : ℝ) ^ N) ^ 2 ≤ purity ρ := by
  have hH := hρ.1.isHermitian
  have hpur : purity ρ = ∑ x, ∑ y, Complex.normSq (ρ x y) := by
    simp only [purity, ovl, Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    have e : ρ y x = star (ρ x y) := (hH.apply y x).symm
    rw [e, Complex.star_def, Complex.mul_conj]
    simp
  have hdiag : ∑ x, (ρ x x).re = 1 := by
    have := congrArg Complex.re hρ.2
    simpa [Matrix.trace, Complex.re_sum] using this
  obtain ⟨x₀, _, hx₀⟩ : ∃ x ∈ (Finset.univ : Finset (Fin N → Bool)), 1 / (2 : ℝ) ^ N ≤ (ρ x x).re := by
    apply Finset.exists_le_of_sum_le Finset.univ_nonempty
    rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [mul_one_div_cancel (by positivity)]
  have h1 : (1 / (2 : ℝ) ^ N) ^ 2 ≤ Complex.normSq (ρ x₀ x₀) := by
    rw [Complex.normSq_apply]
    have h0 : 0 ≤ 1 / (2 : ℝ) ^ N := by positivity
    nlinarith [mul_self_nonneg (ρ x₀ x₀).im]
  have h2 : Complex.normSq (ρ x₀ x₀) ≤ ∑ y, Complex.normSq (ρ x₀ y) :=
    Finset.single_le_sum (f := fun y => Complex.normSq (ρ x₀ y))
      (fun y _ => Complex.normSq_nonneg _) (Finset.mem_univ x₀)
  have h3 : ∑ y, Complex.normSq (ρ x₀ y) ≤ ∑ x, ∑ y, Complex.normSq (ρ x y) :=
    Finset.single_le_sum (f := fun x => ∑ y, Complex.normSq (ρ x y))
      (fun x _ => Finset.sum_nonneg (fun y _ => Complex.normSq_nonneg _)) (Finset.mem_univ x₀)
  rw [hpur]
  calc 1 / ((2 : ℝ) ^ N) ^ 2 = (1 / (2 : ℝ) ^ N) ^ 2 := by rw [div_pow, one_pow]
    _ ≤ _ := h1.trans (h2.trans h3)

end W77T

open W77T in
theorem solution (n m : ℕ) (hn : 1 ≤ n) (hnm : n ≤ m) :
    (2 : ℝ) ^ m - 1 / minMagicPurity m ≤ (2 : ℝ) ^ n - 1 / minMagicPurity n := by
  classical
  obtain ⟨t, rfl⟩ : ∃ t, m = n + t := ⟨m - n, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = 1 + k := ⟨n - 1, by omega⟩
  set N := 1 + k with hN
  unfold minMagicPurity
  set A := {p : ℝ | ∃ ρ : Mat N, TriangleMagic.IsDensity ρ ∧ ρ ∉ (STAB : Set (Mat N)) ∧
    p = purity ρ} with hA
  set B := {p : ℝ | ∃ ρ : Mat (N + t), TriangleMagic.IsDensity ρ ∧
    ρ ∉ (STAB : Set (Mat (N + t))) ∧ p = purity ρ} with hB
  set c : ℝ := (2 : ℝ) ^ (N + t) - 2 ^ N with hc
  have hc0 : 0 ≤ c := by
    rw [hc, sub_nonneg]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hAne : A.Nonempty := by
    obtain ⟨ρ, hρ, hρS⟩ := magic_exists k
    exact ⟨purity ρ, ρ, hρ, hρS, rfl⟩
  have hApos : ∀ p ∈ A, 0 < p := by
    rintro p ⟨ρ, hρ, -, rfl⟩
    exact lt_of_lt_of_le (by positivity) (purity_bound ρ hρ)
  have hmap : ∀ p ∈ A, p / (c * p + 1) ∈ B := by
    rintro p ⟨ρ, hρ, hρS, rfl⟩
    have hp : 0 < purity ρ := lt_of_lt_of_le (by positivity) (purity_bound ρ hρ)
    have hden : 0 < c * purity ρ + 1 := by positivity
    refine ⟨bigρ (t := t) ρ (1 / (c * purity ρ + 1)) (purity ρ / (c * purity ρ + 1)), ?_, ?_, ?_⟩
    · apply bigρ_density ρ hρ _ _ (by positivity) (by positivity)
      rw [← hc]
      field_simp
      ring
    · exact bigρ_not_STAB ρ hρ hρS _ _ (by positivity)
    · rw [purity_bigρ, ← hc]
      field_simp
      ring
  have hBne : B.Nonempty := by
    obtain ⟨p, hp⟩ := hAne
    exact ⟨_, hmap p hp⟩
  have hBbdd : BddBelow B := by
    refine ⟨0, ?_⟩
    rintro q ⟨ρ, hρ, -, rfl⟩
    exact le_trans (by positivity) (purity_bound ρ hρ)
  have hrm_pos : 0 < sInf B := by
    have : 1 / ((2 : ℝ) ^ (N + t)) ^ 2 ≤ sInf B := by
      apply le_csInf hBne
      rintro q ⟨ρ, hρ, -, rfl⟩
      exact purity_bound ρ hρ
    exact lt_of_lt_of_le (by positivity) this
  have hkey : ∀ p ∈ A, c + 1 / p ≤ 1 / sInf B := by
    intro p hp
    have hp0 := hApos p hp
    have h1 : sInf B ≤ p / (c * p + 1) := csInf_le hBbdd (hmap p hp)
    have h2 : 1 / (p / (c * p + 1)) ≤ 1 / sInf B :=
      one_div_le_one_div_of_le hrm_pos h1
    have e : 1 / (p / (c * p + 1)) = c + 1 / p := by
      field_simp
    rw [e] at h2
    exact h2
  set D := 1 / sInf B - c with hD
  have hDpos : 0 < D := by
    obtain ⟨p, hp⟩ := hAne
    have := hkey p hp
    have : 0 < 1 / p := by have := hApos p hp; positivity
    rw [hD]
    linarith
  have hrn : 1 / D ≤ sInf A := by
    apply le_csInf hAne
    intro p hp
    have h1 := hkey p hp
    have hp0 := hApos p hp
    have h2 : 1 / p ≤ D := by rw [hD]; linarith
    rw [div_le_iff₀ hDpos]
    rw [div_le_iff₀ hp0] at h2
    linarith
  have hrn_pos : 0 < sInf A := lt_of_lt_of_le (by positivity) hrn
  have h3 : 1 / sInf A ≤ D := by
    rw [div_le_iff₀ hrn_pos]
    rw [div_le_iff₀ hDpos] at hrn
    linarith
  rw [hD, hc] at h3
  linarith
