-- Prove2me | solution 1 for FTOneShotEnt.lemma_5_1_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:35:27.257923+00:00
-- url     : https://prove2.me/submissions/1d8f5697-9c4b-4788-a8c0-c87ef4ab7b13

import Mathlib
import Definitions.hex_84.hex_2d.Def_FTOneShotEnt_Circuits
import Definitions.hex_e0.hex_76.Def_FTOneShotEnt_Noise
import Definitions.hex_fa.hex_9d.Def_FTOneShotEnt_Moves
import Theorems.hex_5a.hex_24.Thm_FTOneShotEnt_lemma_2_4_2
open MeasureTheory

open FTOneShotEnt

set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace CP

open Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Tensor products of single-qubit operators -/

theorem tensorOp_mul (A B : V → Matrix (Fin 2) (Fin 2) ℂ) :
    tensorOp A * tensorOp B = tensorOp (fun v => A v * B v) := by
  ext i j
  simp only [tensorOp, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.prod_mul_distrib]

theorem tensorOp_smul (c : V → ℂ) (A : V → Matrix (Fin 2) (Fin 2) ℂ) :
    tensorOp (fun v => c v • A v) = (∏ v, c v) • tensorOp A := by
  ext i j
  simp only [tensorOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.prod_mul_distrib]

theorem conjTranspose_tensorOp (A : V → Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorOp A)ᴴ = tensorOp (fun v => (A v)ᴴ) := by
  ext i j
  simp only [tensorOp, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [star_prod]

theorem trace_tensorOp (A : V → Matrix (Fin 2) (Fin 2) ℂ) :
    trace (tensorOp A) = ∏ v, trace (A v) := by
  simp only [Matrix.trace, tensorOp, Matrix.diag, Matrix.of_apply]
  rw [Fintype.prod_sum]

/-! ## Paulis -/

theorem pmat_I : (Pauli.I).mat = 1 := by
  simp [Pauli.mat, Pauli.I]

theorem trace_pmat_mul (P Q : Pauli) :
    trace ((P.mat)ᴴ * Q.mat) = if P = Q then 2 else 0 := by
  obtain ⟨a, b⟩ := P
  obtain ⟨c, d⟩ := Q
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Pauli.mat, matX, matZ, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.conjTranspose_apply] <;> norm_num

theorem trace_pmat (P : Pauli) : trace P.mat = if P = Pauli.I then 2 else 0 := by
  obtain ⟨a, b⟩ := P
  fin_cases a <;> fin_cases b <;>
    simp [Pauli.mat, Pauli.I, matX, matZ, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply] <;>
    norm_num

theorem trace_pauliOp_mul (P Q : V → Pauli) :
    trace ((pauliOp P)ᴴ * pauliOp Q) = if P = Q then (2 : ℂ) ^ Fintype.card V else 0 := by
  unfold pauliOp
  rw [conjTranspose_tensorOp, tensorOp_mul, trace_tensorOp]
  simp only [trace_pmat_mul]
  rw [Finset.prod_ite_zero]
  by_cases h : P = Q
  · subst h; simp
  · rw [if_neg, if_neg h]
    intro hh; apply h; funext v; exact hh v (Finset.mem_univ v)

theorem pauliOp_unique {c c' : ℂ} {Q Q' : V → Pauli} (hc : c ≠ 0)
    (h : c • pauliOp Q = c' • pauliOp Q') : Q = Q' := by
  by_contra hne
  have h1 := congrArg (fun M => trace ((pauliOp Q)ᴴ * M)) h
  simp only [Matrix.mul_smul, Matrix.trace_smul, trace_pauliOp_mul, if_pos rfl, if_neg hne,
    smul_zero, smul_eq_mul] at h1
  have : (2 : ℂ) ^ Fintype.card V ≠ 0 := pow_ne_zero _ two_ne_zero
  exact hc (by simpa [this] using h1)

theorem pmat_unique {c : ℂ} {Q : Pauli} (h : (1 : Matrix (Fin 2) (Fin 2) ℂ) = c • Q.mat) :
    Q = Pauli.I := by
  by_contra hne
  have h1 := congrArg trace h
  rw [Matrix.trace_smul, trace_pmat, if_neg hne, smul_zero] at h1
  simp [Matrix.trace, Fin.sum_univ_two] at h1
  try norm_num at h1

theorem pmat_ne_zero (P : Pauli) : P.mat ≠ 0 := by
  intro h
  have := trace_pmat_mul P P
  rw [h, Matrix.mul_zero, Matrix.trace_zero, if_pos rfl] at this
  norm_num at this

/-! ## Conjugation by a single-qubit gate -/

theorem conj_onQubit (q : V) (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : IsClifford1 U) (P : V → Pauli) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ Q₀ : Pauli,
      onQubit q U * pauliOp P * (onQubit q U)ᴴ = c • pauliOp (Function.update P q Q₀) ∧
      (P q = Pauli.I → Q₀ = Pauli.I) := by
  obtain ⟨Q₀, c, hc⟩ := hU.2 (P q)
  have hUu : Uᴴ * U = 1 := by
    have := hU.1
    rw [Matrix.mem_unitaryGroup_iff'] at this
    exact this
  have hUu' : U * Uᴴ = 1 := by
    have := hU.1
    rw [Matrix.mem_unitaryGroup_iff] at this
    exact this
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hc
    have : (P q).mat = Uᴴ * (U * (P q).mat * Uᴴ) * U := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUu, Matrix.one_mul, Matrix.mul_assoc, hUu,
        Matrix.mul_one]
    rw [hc, Matrix.mul_zero, Matrix.zero_mul] at this
    exact pmat_ne_zero _ this
  refine ⟨c, hc0, Q₀, ?_, ?_⟩
  · unfold onQubit pauliOp
    rw [conjTranspose_tensorOp, tensorOp_mul, tensorOp_mul]
    have : (fun v => Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) q U v * (P v).mat *
        (Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) q U v)ᴴ) =
        fun v => (if v = q then c else 1) • (Function.update P q Q₀ v).mat := by
      funext v
      by_cases hv : v = q
      · subst hv; simp [hc]
      · simp [Function.update_of_ne hv, hv]
    rw [this, tensorOp_smul, Finset.prod_ite_eq' Finset.univ q, if_pos (Finset.mem_univ _)]
  · intro hP
    rw [hP, pmat_I, Matrix.mul_one, hUu'] at hc
    exact pmat_unique hc

/-! ## Two-site operators -/

/-- an operator of the form `M ⊗ (⊗_{v ∉ {q₁,q₂}} G v)` -/
def TS (q₁ q₂ : V) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (G : V → Matrix (Fin 2) (Fin 2) ℂ) :
    Op V :=
  Matrix.of fun i j => M (i q₁, i q₂) (j q₁, j q₂) *
    ∏ v, (if v = q₁ ∨ v = q₂ then 1 else G v (i v) (j v))

theorem prod_split {q₁ q₂ : V} (hq : q₁ ≠ q₂) (h : V → ℂ) :
    ∏ v, h v = h q₁ * h q₂ * ∏ v, (if v = q₁ ∨ v = q₂ then 1 else h v) := by
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
  have hpair : Finset.univ.filter (fun v => v = q₁ ∨ v = q₂) = {q₁, q₂} := by
    ext v; simp
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v => v = q₁ ∨ v = q₂), hpair,
    Finset.prod_pair hq]

theorem onPair_eq_TS (q₁ q₂ : V) (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    onPair q₁ q₂ U = TS q₁ q₂ U (fun _ => 1) := by
  ext i j
  simp [onPair, TS, Matrix.one_apply]

theorem pauliOp_eq_TS {q₁ q₂ : V} (hq : q₁ ≠ q₂) (P : V → Pauli) :
    pauliOp P = TS q₁ q₂ (Matrix.kroneckerMap (· * ·) (P q₁).mat (P q₂).mat) (fun v => (P v).mat) := by
  ext i j
  simp only [pauliOp, tensorOp, TS, Matrix.of_apply, Matrix.kroneckerMap_apply]
  rw [prod_split hq]

theorem TS_conjTranspose (q₁ q₂ : V) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (G : V → Matrix (Fin 2) (Fin 2) ℂ) :
    (TS q₁ q₂ M G)ᴴ = TS q₁ q₂ Mᴴ (fun v => (G v)ᴴ) := by
  ext i j
  simp only [TS, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', star_prod]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  split_ifs <;> simp

theorem TS_smul (q₁ q₂ : V) (c : ℂ) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (G : V → Matrix (Fin 2) (Fin 2) ℂ) : TS q₁ q₂ (c • M) G = c • TS q₁ q₂ M G := by
  ext i j
  simp [TS, mul_assoc]

theorem TS_congr (q₁ q₂ : V) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (G G' : V → Matrix (Fin 2) (Fin 2) ℂ) (h : ∀ v, v ≠ q₁ → v ≠ q₂ → G v = G' v) :
    TS q₁ q₂ M G = TS q₁ q₂ M G' := by
  ext i j
  simp only [TS, Matrix.of_apply]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  split_ifs with hv
  · rfl
  · push_neg at hv; rw [h v hv.1 hv.2]

theorem sum_split {q₁ q₂ : V} (hq : q₁ ≠ q₂) (f : Fin 2 × Fin 2 → ℂ) (h : V → Fin 2 → ℂ) :
    ∑ j : V → Fin 2, f (j q₁, j q₂) * ∏ v, (if v = q₁ ∨ v = q₂ then 1 else h v (j v)) =
      (∑ ab, f ab) * ∏ v, (if v = q₁ ∨ v = q₂ then 1 else ∑ c, h v c) := by
  have key : ∀ j : V → Fin 2, f (j q₁, j q₂) * ∏ v, (if v = q₁ ∨ v = q₂ then 1 else h v (j v)) =
      ∑ ab : Fin 2 × Fin 2, f ab * ∏ v, (if v = q₁ then (if j v = ab.1 then 1 else 0)
        else if v = q₂ then (if j v = ab.2 then 1 else 0) else h v (j v)) := by
    intro j
    rw [Finset.sum_eq_single (j q₁, j q₂)]
    · congr 1
      refine Finset.prod_congr rfl fun v _ => ?_
      by_cases h1 : v = q₁
      · subst h1; simp
      · by_cases h2 : v = q₂
        · subst h2; simp [h1]
        · simp [h1, h2]
    · intro ab _ hab
      apply mul_eq_zero_of_right
      by_cases ha : j q₁ = ab.1
      · have hb : j q₂ ≠ ab.2 := by
          intro hb; apply hab; ext <;> simp [ha, hb]
        apply Finset.prod_eq_zero (Finset.mem_univ q₂)
        simp [hq.symm, hb]
      · apply Finset.prod_eq_zero (Finset.mem_univ q₁)
        simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ab _ => ?_
  rw [← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun v c => if v = q₁ then (if c = ab.1 then (1 : ℂ) else 0)
    else if v = q₂ then (if c = ab.2 then 1 else 0) else h v c)]
  congr 1
  rw [prod_split hq]
  simp only [if_pos rfl, hq.symm, if_false, if_true, Finset.sum_ite_eq', Finset.mem_univ, one_mul]
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases h1 : v = q₁
  · simp [h1]
  · by_cases h2 : v = q₂
    · simp [h2]
    · simp [h1, h2]

theorem TS_mul {q₁ q₂ : V} (hq : q₁ ≠ q₂) (M M' : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (G G' : V → Matrix (Fin 2) (Fin 2) ℂ) :
    TS q₁ q₂ M G * TS q₁ q₂ M' G' = TS q₁ q₂ (M * M') (fun v => G v * G' v) := by
  ext i k
  simp only [TS, Matrix.mul_apply, Matrix.of_apply]
  have e : ∀ j : V → Fin 2,
      M (i q₁, i q₂) (j q₁, j q₂) * (∏ v, if v = q₁ ∨ v = q₂ then 1 else G v (i v) (j v)) *
      (M' (j q₁, j q₂) (k q₁, k q₂) * ∏ v, if v = q₁ ∨ v = q₂ then 1 else G' v (j v) (k v)) =
      (fun ab => M (i q₁, i q₂) ab * M' ab (k q₁, k q₂)) (j q₁, j q₂) *
        ∏ v, (if v = q₁ ∨ v = q₂ then 1 else
          (fun v c => G v (i v) c * G' v c (k v)) v (j v)) := by
    intro j
    simp only
    rw [show (∏ v, if v = q₁ ∨ v = q₂ then (1 : ℂ) else G v (i v) (j v) * G' v (j v) (k v)) =
      (∏ v, if v = q₁ ∨ v = q₂ then (1 : ℂ) else G v (i v) (j v)) *
      ∏ v, if v = q₁ ∨ v = q₂ then (1 : ℂ) else G' v (j v) (k v) by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v _ => ?_
        split_ifs <;> simp]
    ring
  rw [Finset.sum_congr rfl fun j _ => e j, sum_split hq (fun ab => M (i q₁, i q₂) ab * M' ab (k q₁, k q₂))
    (fun v c => G v (i v) c * G' v c (k v))]

theorem kron_ne_zero (P Q : Pauli) : Matrix.kroneckerMap (· * ·) P.mat Q.mat ≠ 0 := by
  intro h
  have h1 := congrArg (fun M => trace ((Matrix.kroneckerMap (· * ·) P.mat Q.mat)ᴴ * M)) h
  simp only [Matrix.mul_zero, Matrix.trace_zero] at h1
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
    trace_pmat_mul, trace_pmat_mul, if_pos rfl, if_pos rfl] at h1
  norm_num at h1

theorem conj_onPair {q₁ q₂ : V} (hq : q₁ ≠ q₂) (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hU : IsClifford2 U) (P : V → Pauli) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ P' Q' : Pauli,
      onPair q₁ q₂ U * pauliOp P * (onPair q₁ q₂ U)ᴴ =
        c • pauliOp (Function.update (Function.update P q₁ P') q₂ Q') ∧
      (P q₁ = Pauli.I → P q₂ = Pauli.I → P' = Pauli.I ∧ Q' = Pauli.I) := by
  obtain ⟨P', Q', c, hc⟩ := hU.2 (P q₁) (P q₂)
  have hUu : Uᴴ * U = 1 := by
    have := hU.1
    rw [Matrix.mem_unitaryGroup_iff'] at this
    exact this
  have hUu' : U * Uᴴ = 1 := by
    have := hU.1
    rw [Matrix.mem_unitaryGroup_iff] at this
    exact this
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hc
    set K := Matrix.kroneckerMap (· * ·) (P q₁).mat (P q₂).mat
    have : K = Uᴴ * (U * K * Uᴴ) * U := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUu, Matrix.one_mul, Matrix.mul_assoc, hUu,
        Matrix.mul_one]
    rw [hc, Matrix.mul_zero, Matrix.zero_mul] at this
    exact kron_ne_zero _ _ this
  refine ⟨c, hc0, P', Q', ?_, ?_⟩
  · rw [onPair_eq_TS, TS_conjTranspose, pauliOp_eq_TS hq P, TS_mul hq, TS_mul hq, hc, TS_smul,
      pauliOp_eq_TS hq]
    congr 1
    have e1 : Function.update (Function.update P q₁ P') q₂ Q' q₁ = P' := by
      rw [Function.update_of_ne hq, Function.update_self]
    have e2 : Function.update (Function.update P q₁ P') q₂ Q' q₂ = Q' := by
      rw [Function.update_self]
    rw [e1, e2]
    apply TS_congr
    intro v h1 h2
    simp [Function.update_of_ne h1, Function.update_of_ne h2]
  · intro h1 h2
    rw [h1, h2, pmat_I, Matrix.one_kronecker_one, Matrix.mul_one, hUu'] at hc
    have ht := congrArg trace hc
    rw [Matrix.trace_smul, Matrix.trace_kronecker, trace_pmat, trace_pmat] at ht
    have h4 : trace (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = 4 := by
      simp [Matrix.trace_one]; try norm_num
    rw [h4] at ht
    constructor
    · by_contra hne; rw [if_neg hne] at ht; simp at ht
    · by_contra hne; rw [if_neg hne] at ht; simp at ht

/-- the record and resets used by `unitaryAfter` -/
abbrev z0 : Record := fun _ => 0
abbrev y0 : V → Fin 2 := fun _ => 0

def WFg (g : Gate V) : Prop := g.IsCliffordUnitaryGate ∧ ∀ q₁ q₂ U, g = Gate.u2 q₁ q₂ U → q₁ ≠ q₂

theorem conj_gate (g : Gate V) (hg : WFg g) (P : V → Pauli) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ Q : V → Pauli,
      Gate.kraus z0 y0 g * pauliOp P * (Gate.kraus z0 y0 g)ᴴ = c • pauliOp Q ∧
      (∀ v, v ∉ g.support → Q v = P v) ∧
      ((∀ u ∈ g.support, P u = Pauli.I) → ∀ u ∈ g.support, Q u = Pauli.I) := by
  obtain ⟨hc, hw⟩ := hg
  cases g with
  | idle q =>
    refine ⟨1, one_ne_zero, P, ?_, fun v _ => rfl, fun h => h⟩
    simp [Gate.kraus]
  | prep q => exact absurd hc (by simp [Gate.IsCliffordUnitaryGate])
  | meas q l => exact absurd hc (by simp [Gate.IsCliffordUnitaryGate])
  | ctrl S U => exact absurd hc (by simp [Gate.IsCliffordUnitaryGate])
  | u1 q U =>
    obtain ⟨c, hc0, Q₀, h1, h2⟩ := conj_onQubit q U hc P
    refine ⟨c, hc0, Function.update P q Q₀, h1, ?_, ?_⟩
    · intro v hv
      simp only [Gate.support, Finset.mem_singleton] at hv
      rw [Function.update_of_ne hv]
    · intro hP u hu
      simp only [Gate.support, Finset.mem_singleton] at hu hP
      subst hu
      rw [Function.update_self]
      exact h2 (hP u rfl)
  | u2 q₁ q₂ U =>
    have hq := hw q₁ q₂ U rfl
    obtain ⟨c, hc0, P', Q', h1, h2⟩ := conj_onPair hq U hc P
    refine ⟨c, hc0, _, h1, ?_, ?_⟩
    · intro v hv
      simp only [Gate.support, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      rw [Function.update_of_ne hv.2, Function.update_of_ne hv.1]
    · intro hP u hu
      simp only [Gate.support, Finset.mem_insert, Finset.mem_singleton] at hu hP
      obtain ⟨e1, e2⟩ := h2 (hP q₁ (Or.inl rfl)) (hP q₂ (Or.inr rfl))
      rcases hu with rfl | rfl
      · rw [Function.update_of_ne hq, Function.update_self, e1]
      · rw [Function.update_self, e2]

theorem conj_list (gs : List (Gate V)) (hg : ∀ g ∈ gs, WFg g)
    (hdisj : gs.Pairwise (fun g h => Disjoint g.support h.support)) (P : V → Pauli) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ Q : V → Pauli,
      (gs.map (Gate.kraus z0 y0)).prod * pauliOp P * ((gs.map (Gate.kraus z0 y0)).prod)ᴴ =
        c • pauliOp Q ∧
      (∀ v, (∀ g ∈ gs, v ∉ g.support) → Q v = P v) ∧
      (∀ g ∈ gs, (∀ u ∈ g.support, P u = Pauli.I) → ∀ u ∈ g.support, Q u = Pauli.I) := by
  induction gs with
  | nil =>
    refine ⟨1, one_ne_zero, P, by simp, fun v _ => rfl, fun g hg => absurd hg (by simp)⟩
  | cons g rest ih =>
    rw [List.pairwise_cons] at hdisj
    obtain ⟨cr, hcr, Qr, hr1, hr2, hr3⟩ :=
      ih (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')) hdisj.2
    obtain ⟨cg, hcg, Q, hg1, hg2, hg3⟩ := conj_gate g (hg g (List.mem_cons_self ..)) Qr
    refine ⟨cr * cg, mul_ne_zero hcr hcg, Q, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.prod_cons, Matrix.conjTranspose_mul]
      calc Gate.kraus z0 y0 g * (rest.map (Gate.kraus z0 y0)).prod * pauliOp P *
            (((rest.map (Gate.kraus z0 y0)).prod)ᴴ * (Gate.kraus z0 y0 g)ᴴ)
          = Gate.kraus z0 y0 g * ((rest.map (Gate.kraus z0 y0)).prod * pauliOp P *
            ((rest.map (Gate.kraus z0 y0)).prod)ᴴ) * (Gate.kraus z0 y0 g)ᴴ := by
            simp only [Matrix.mul_assoc]
        _ = cr • (Gate.kraus z0 y0 g * pauliOp Qr * (Gate.kraus z0 y0 g)ᴴ) := by
            rw [hr1, Matrix.mul_smul, Matrix.smul_mul]
        _ = (cr * cg) • pauliOp Q := by rw [hg1, smul_smul]
    · intro v hv
      rw [hg2 v (hv g (List.mem_cons_self ..)), hr2 v (fun g' hg' => hv g' (List.mem_cons_of_mem _ hg'))]
    · intro g' hg' hP u hu
      rcases List.mem_cons.mp hg' with rfl | hg''
      · apply hg3 _ u hu
        intro u' hu'
        rw [hr2 u' (fun h hh hu'h => Finset.disjoint_left.mp (hdisj.1 h hh) hu' hu'h)]
        exact hP u' hu'
      · have hu' : u ∉ g.support := fun hug =>
          Finset.disjoint_left.mp (hdisj.1 g' hg'') hug hu
        rw [hg2 u hu']
        exact hr3 g' hg'' hP u hu

theorem conj_layer (L : List (Gate V)) (hL : Circuit.IsPartitionLayer L) (hg : ∀ g ∈ L, WFg g)
    (P : V → Pauli) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ Q : V → Pauli,
      layerKraus L z0 y0 * pauliOp P * (layerKraus L z0 y0)ᴴ = c • pauliOp Q ∧
      ∀ v, Q v ≠ Pauli.I → ∃ g ∈ L, v ∈ g.support ∧ ∃ u ∈ g.support, P u ≠ Pauli.I := by
  obtain ⟨c, hc, Q, h1, h2, h3⟩ := conj_list L hg hL.1 P
  refine ⟨c, hc, Q, h1, ?_⟩
  intro v hv
  obtain ⟨g, hgL, hvg⟩ := hL.2 v
  refine ⟨g, hgL, hvg, ?_⟩
  by_contra hcon
  push_neg at hcon
  exact hv (h3 g hgL hcon v hvg)

/-! ## `conjPauli` and products of layers -/

theorem conjPauli_eq {U : Op V} {P Q : V → Pauli} {c : ℂ} (hc : c ≠ 0)
    (h : U * pauliOp P * Uᴴ = c • pauliOp Q) : conjPauli U P = Q := by
  have hex : ∃ Q : V → Pauli, ∃ c : ℂ, U * pauliOp P * Uᴴ = c • pauliOp Q := ⟨Q, c, h⟩
  unfold conjPauli
  rw [dif_pos hex]
  obtain ⟨c', hc'⟩ := hex.choose_spec
  exact (pauliOp_unique hc (h.symm.trans hc')).symm

/-- the product of the `j` layers after layer `s`, later layers to the left -/
noncomputable def Uprod (C : Circuit V) (s j : ℕ) : Op V :=
  ((List.range j).map fun i => layerKraus (C.layerAt (s + 1 + i)) z0 y0).reverse.prod

theorem Uprod_zero (C : Circuit V) (s : ℕ) : Uprod C s 0 = 1 := by simp [Uprod]

theorem Uprod_succ (C : Circuit V) (s j : ℕ) :
    Uprod C s (j + 1) = layerKraus (C.layerAt (s + 1 + j)) z0 y0 * Uprod C s j := by
  simp [Uprod, List.range_succ, List.map_append, List.reverse_append]

theorem filter_range (s n : ℕ) :
    (List.range (s + 1 + n)).filter (fun t => decide (s < t)) = (List.range n).map (fun i => s + 1 + i) := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, List.range_zero, List.map_nil]
    apply List.filter_eq_nil_iff.mpr
    intro t ht
    rw [List.mem_range] at ht
    simp; omega
  | succ n ih =>
    rw [show s + 1 + (n + 1) = (s + 1 + n) + 1 by ring, List.range_succ, List.filter_append, ih,
      List.range_succ, List.map_append]
    simp; omega

theorem unitaryAfter_eq (C : Circuit V) (s k : ℕ) (hs : s + 1 + k = C.depth) :
    C.unitaryAfter s = Uprod C s k := by
  unfold Circuit.unitaryAfter Uprod
  rw [← hs, filter_range, List.map_map]
  rfl

noncomputable def iterConj (C : Circuit V) (s : ℕ) : ℕ → (V → Pauli) → (V → Pauli)
  | 0, P => P
  | j + 1, P => conjPauli (layerKraus (C.layerAt (s + 1 + j)) z0 y0) (iterConj C s j P)

theorem iterConj_spec (C : Circuit V) (s : ℕ) (P : V → Pauli) (j : ℕ)
    (hlay : ∀ i < j, Circuit.IsPartitionLayer (C.layerAt (s + 1 + i)) ∧
      ∀ g ∈ C.layerAt (s + 1 + i), WFg g) :
    ∃ c : ℂ, c ≠ 0 ∧ Uprod C s j * pauliOp P * (Uprod C s j)ᴴ = c • pauliOp (iterConj C s j P) := by
  induction j with
  | zero => exact ⟨1, one_ne_zero, by simp [Uprod_zero, iterConj]⟩
  | succ j ih =>
    obtain ⟨c, hc, h⟩ := ih (fun i hi => hlay i (by omega))
    obtain ⟨hL, hg⟩ := hlay j (by omega)
    obtain ⟨c', hc', Q, h1, _⟩ := conj_layer _ hL hg (iterConj C s j P)
    have hQ : iterConj C s (j + 1) P = Q := by
      simp only [iterConj]
      exact conjPauli_eq hc' h1
    refine ⟨c * c', mul_ne_zero hc hc', ?_⟩
    rw [hQ, Uprod_succ, Matrix.conjTranspose_mul]
    calc layerKraus (C.layerAt (s + 1 + j)) z0 y0 * Uprod C s j * pauliOp P *
          ((Uprod C s j)ᴴ * (layerKraus (C.layerAt (s + 1 + j)) z0 y0)ᴴ)
        = layerKraus (C.layerAt (s + 1 + j)) z0 y0 * (Uprod C s j * pauliOp P * (Uprod C s j)ᴴ) *
          (layerKraus (C.layerAt (s + 1 + j)) z0 y0)ᴴ := by simp only [Matrix.mul_assoc]
      _ = c • (layerKraus (C.layerAt (s + 1 + j)) z0 y0 * pauliOp (iterConj C s j P) *
          (layerKraus (C.layerAt (s + 1 + j)) z0 y0)ᴴ) := by
          rw [h, Matrix.mul_smul, Matrix.smul_mul]
      _ = (c * c') • pauliOp Q := by rw [h1, smul_smul]

/-! ## Local stochastic Pauli strings -/

def LSS {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → V → Pauli) (q : ℝ) : Prop :=
  Measurable X ∧ ∀ S : Finset V, μ {ω | ∀ v ∈ S, X ω v ≠ Pauli.I} ≤ ENNReal.ofReal (q ^ S.card)

theorem lss_of_fault {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {D : ℕ} (F : Ω → Fault D V)
    (p : ℝ) (hF : IsLocalStochastic μ F p) (t : Fin D) : LSS μ (fun ω => F ω t) p := by
  refine ⟨(measurable_of_countable (fun G : Fault D V => G t)).comp hF.1, fun S => ?_⟩
  have h := hF.2 (S.image (fun v => (t, v)))
  rw [Finset.card_image_of_injective _ (fun a b hab => by simpa using hab)] at h
  refine le_trans (measure_mono ?_) h
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  intro w hw
  rw [Finset.mem_image] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  simp only [Fault.supp, Finset.mem_filter, Finset.mem_univ, true_and]
  exact hω v hv

theorem lss_to_string {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → V → Pauli) (q : ℝ)
    (h : LSS μ X q) : IsLocalStochasticString μ X q := by
  refine ⟨(measurable_of_countable (fun (P : V → Pauli) (_ : Fin 1) => P)).comp h.1, fun W => ?_⟩
  have hinj : Set.InjOn Prod.snd (W : Set (Fin 1 × V)) := by
    intro a _ b _ hab
    exact Prod.ext (Subsingleton.elim _ _) hab
  have h2 := h.2 (W.image Prod.snd)
  rw [Finset.card_image_of_injOn hinj] at h2
  refine le_trans (measure_mono ?_) h2
  intro ω hω
  simp only [Set.mem_setOf_eq] at hω ⊢
  intro v hv
  rw [Finset.mem_image] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  have := hω hw
  simp only [Fault.supp, Finset.mem_filter, Finset.mem_univ, true_and] at this
  exact this

theorem supp_card_le (g : Gate V) (hg : WFg g) : g.support.card ≤ 2 := by
  obtain ⟨hc, _⟩ := hg
  cases g with
  | idle q => simp [Gate.support]
  | u1 q U => simp [Gate.support]
  | u2 q₁ q₂ U => exact Finset.card_le_two
  | prep q => exact absurd hc (by simp [Gate.IsCliffordUnitaryGate])
  | meas q l => exact absurd hc (by simp [Gate.IsCliffordUnitaryGate])
  | ctrl S U => exact absurd hc (by simp [Gate.IsCliffordUnitaryGate])

theorem lss_step {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L : List (Gate V)) (hL : Circuit.IsPartitionLayer L) (hg : ∀ g ∈ L, WFg g)
    (X : Ω → V → Pauli) (q : ℝ) (hq : 0 ≤ q) (h : LSS μ X q) :
    LSS μ (fun ω => conjPauli (layerKraus L z0 y0) (X ω)) (Real.sqrt (2 * q)) := by
  refine ⟨(measurable_of_countable (conjPauli (layerKraus L z0 y0))).comp h.1, fun S => ?_⟩
  have lc : ∀ ω v, conjPauli (layerKraus L z0 y0) (X ω) v ≠ Pauli.I →
      ∃ g ∈ L, v ∈ g.support ∧ ∃ u ∈ g.support, X ω u ≠ Pauli.I := by
    intro ω v hv
    obtain ⟨c, hc, Q, h1, h2⟩ := conj_layer L hL hg (X ω)
    rw [conjPauli_eq hc h1] at hv
    exact h2 v hv
  by_cases hq2 : 1 < 2 * q
  · calc μ _ ≤ 1 := prob_le_one
      _ ≤ ENNReal.ofReal (Real.sqrt (2 * q) ^ S.card) := by
          rw [← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          apply one_le_pow₀
          rw [Real.one_le_sqrt]; exact hq2.le
  push_neg at hq2
  have hdj : ∀ i j : Fin L.length, i ≠ j → Disjoint (L.get i).support (L.get j).support := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact List.pairwise_iff_get.mp hL.1 i j hlt
    · exact (List.pairwise_iff_get.mp hL.1 j i hlt).symm
  set GS : Finset (Fin L.length) :=
    Finset.univ.filter (fun i => ∃ v ∈ S, v ∈ (L.get i).support) with hGS
  set Cs := GS.pi (fun i => (L.get i).support) with hCs
  let T : ((i : Fin L.length) → i ∈ GS → V) → Finset V := fun c =>
    GS.attach.image (fun ii => c ii.1 ii.2)
  have hTcard : ∀ c ∈ Cs, GS.card ≤ (T c).card := by
    intro c hc
    rw [← Finset.card_attach (s := GS)]
    apply le_of_eq
    symm
    apply Finset.card_image_of_injective
    intro ii jj hij
    by_contra hne
    have hne' : ii.1 ≠ jj.1 := fun h => hne (Subtype.ext h)
    have h1 := Finset.mem_pi.mp hc ii.1 ii.2
    have h2 := Finset.mem_pi.mp hc jj.1 jj.2
    simp only at hij
    rw [hij] at h1
    exact Finset.disjoint_left.mp (hdj _ _ hne') h1 h2
  have hEsub : {ω | ∀ v ∈ S, conjPauli (layerKraus L z0 y0) (X ω) v ≠ Pauli.I} ⊆
      ⋃ c ∈ Cs, {ω | ∀ u ∈ T c, X ω u ≠ Pauli.I} := by
    intro ω hω
    have hch : ∀ i (hi : i ∈ GS), ∃ u ∈ (L.get i).support, X ω u ≠ Pauli.I := by
      intro i hi
      simp only [hGS, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨v, hvS, hvi⟩ := hi
      obtain ⟨g, hgL, hvg, u, hug, hu⟩ := lc ω v (hω v hvS)
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hgL
      have hij : j = i := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdj _ _ hne) hvg hvi
      subst hij
      exact ⟨u, hug, hu⟩
    choose c hc1 hc2 using hch
    rw [Set.mem_iUnion₂]
    refine ⟨c, Finset.mem_pi.mpr hc1, ?_⟩
    intro u hu
    simp only [T, Finset.mem_image, Finset.mem_attach, true_and] at hu
    obtain ⟨ii, rfl⟩ := hu
    exact hc2 ii.1 ii.2
  have hterm : ∀ c ∈ Cs, μ {ω | ∀ u ∈ T c, X ω u ≠ Pauli.I} ≤ ENNReal.ofReal (q ^ GS.card) := by
    intro c hc
    calc μ {ω | ∀ u ∈ T c, X ω u ≠ Pauli.I} ≤ ENNReal.ofReal (q ^ (T c).card) := h.2 (T c)
      _ ≤ ENNReal.ofReal (q ^ GS.card) :=
          ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one hq (by linarith) (hTcard c hc))
  have hCscard : (Cs.card : ℝ) ≤ (2 : ℝ) ^ GS.card := by
    rw [hCs, Finset.card_pi]
    push_cast
    calc (∏ i ∈ GS, (((L.get i).support.card : ℕ) : ℝ)) ≤ ∏ _i ∈ GS, (2 : ℝ) :=
          Finset.prod_le_prod (fun i _ => by positivity)
            (fun i _ => by exact_mod_cast supp_card_le _ (hg _ (List.get_mem _ _)))
      _ = (2 : ℝ) ^ GS.card := by rw [Finset.prod_const]
  have hScard : S.card ≤ 2 * GS.card := by
    have hsub : S ⊆ GS.biUnion (fun i => (L.get i).support) := by
      intro v hv
      obtain ⟨g, hgL, hvg⟩ := hL.2 v
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hgL
      rw [Finset.mem_biUnion]
      refine ⟨j, ?_, hvg⟩
      simp only [hGS, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨v, hv, hvg⟩
    calc S.card ≤ (GS.biUnion (fun i => (L.get i).support)).card := Finset.card_le_card hsub
      _ ≤ ∑ i ∈ GS, (L.get i).support.card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ GS, 2 := Finset.sum_le_sum fun i _ => supp_card_le _ (hg _ (List.get_mem _ _))
      _ = 2 * GS.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsq : 0 ≤ Real.sqrt (2 * q) := Real.sqrt_nonneg _
  have hsq1 : Real.sqrt (2 * q) ≤ 1 := by
    rw [Real.sqrt_le_one]; exact hq2
  calc μ {ω | ∀ v ∈ S, conjPauli (layerKraus L z0 y0) (X ω) v ≠ Pauli.I}
      ≤ μ (⋃ c ∈ Cs, {ω | ∀ u ∈ T c, X ω u ≠ Pauli.I}) := measure_mono hEsub
    _ ≤ ∑ c ∈ Cs, μ {ω | ∀ u ∈ T c, X ω u ≠ Pauli.I} := measure_biUnion_finset_le Cs _
    _ ≤ ∑ _c ∈ Cs, ENNReal.ofReal (q ^ GS.card) := Finset.sum_le_sum hterm
    _ = ENNReal.ofReal ((Cs.card : ℝ) * q ^ GS.card) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((2 * q) ^ GS.card) := by
        apply ENNReal.ofReal_le_ofReal
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hCscard (by positivity)
    _ ≤ ENNReal.ofReal (Real.sqrt (2 * q) ^ S.card) := by
        apply ENNReal.ofReal_le_ofReal
        calc (2 * q) ^ GS.card = Real.sqrt (2 * q) ^ (2 * GS.card) := by
              rw [pow_mul, Real.sq_sqrt (by linarith)]
          _ ≤ Real.sqrt (2 * q) ^ S.card := pow_le_pow_of_le_one hsq hsq1 hScard

theorem iter_nonneg (p : ℝ) (hp : 0 ≤ p) (j : ℕ) : 0 ≤ (fun x : ℝ => Real.sqrt (2 * x))^[j] p := by
  induction j with
  | zero => exact hp
  | succ j ih => rw [Function.iterate_succ_apply']; exact Real.sqrt_nonneg _

theorem claim513 {V : Type*} [Fintype V] [DecidableEq V] (C : Circuit V)
    (hC : C.IsUnitaryClifford) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F : Ω → Fault C.depth V)
    (hF : IsLocalStochastic μ F p) (k : ℕ) (hk : k < C.depth) :
    IsLocalStochasticString μ
      (fun ω => conjPauli (C.unitaryAfter (C.depth - 1 - k)) (F ω ⟨C.depth - 1 - k, by omega⟩))
      ((fun x : ℝ => Real.sqrt (2 * x))^[k] p) := by
  have hs : C.depth - 1 - k + 1 + k = C.depth := by omega
  have hlay : ∀ i < k, Circuit.IsPartitionLayer (C.layerAt (C.depth - 1 - k + 1 + i)) ∧
      ∀ g ∈ C.layerAt (C.depth - 1 - k + 1 + i), WFg g := by
    intro i hi
    have ht : C.depth - 1 - k + 1 + i < C.depth := by omega
    obtain ⟨hwf, hcl⟩ := hC
    obtain ⟨h1, h2⟩ := hwf.1 _ ht
    refine ⟨h1, fun g hg => ⟨hcl _ g hg, ?_⟩⟩
    intro q₁ q₂ U hgU
    have := h2 g hg
    subst hgU
    exact this.1
  have key : ∀ ω, conjPauli (C.unitaryAfter (C.depth - 1 - k)) (F ω ⟨C.depth - 1 - k, by omega⟩) =
      iterConj C (C.depth - 1 - k) k (F ω ⟨C.depth - 1 - k, by omega⟩) := by
    intro ω
    rw [unitaryAfter_eq C _ k hs]
    obtain ⟨c, hc, h⟩ := iterConj_spec C (C.depth - 1 - k) (F ω ⟨C.depth - 1 - k, by omega⟩) k hlay
    exact conjPauli_eq hc h
  have hind : ∀ j ≤ k, LSS μ (fun ω => iterConj C (C.depth - 1 - k) j (F ω ⟨C.depth - 1 - k, by omega⟩))
      ((fun x : ℝ => Real.sqrt (2 * x))^[j] p) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact lss_of_fault μ F p hF ⟨C.depth - 1 - k, by omega⟩
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      rw [Function.iterate_succ_apply']
      obtain ⟨hL, hg⟩ := hlay j (by omega)
      exact lss_step μ _ hL hg _ _ (iter_nonneg p hp0 j) h1
  have hfun : (fun ω => conjPauli (C.unitaryAfter (C.depth - 1 - k)) (F ω ⟨C.depth - 1 - k, by omega⟩)) =
      (fun ω => iterConj C (C.depth - 1 - k) k (F ω ⟨C.depth - 1 - k, by omega⟩)) := funext key
  rw [hfun]
  exact lss_to_string μ _ _ (hind k le_rfl)

end CP

namespace L512

open Matrix CP

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Unitarity -/

theorem tensorOp_one : tensorOp (fun _ : V => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext i j
  simp only [tensorOp, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.prod_boole]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg, if_neg h]
    intro hh; apply h; funext v; exact hh v (Finset.mem_univ v)

theorem pmat_unitary (P : Pauli) : P.mat * (P.mat)ᴴ = 1 := by
  obtain ⟨a, b⟩ := P
  fin_cases a <;> fin_cases b <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Pauli.mat, matX, matZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply])

theorem pmat_unitary' (P : Pauli) : (P.mat)ᴴ * P.mat = 1 := by
  obtain ⟨a, b⟩ := P
  fin_cases a <;> fin_cases b <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Pauli.mat, matX, matZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply])

theorem pauliOp_unitary (P : V → Pauli) : pauliOp P * (pauliOp P)ᴴ = 1 := by
  unfold pauliOp
  rw [conjTranspose_tensorOp, tensorOp_mul]
  simp only [pmat_unitary]
  exact tensorOp_one

theorem pauliOp_mem (P : V → Pauli) : pauliOp P ∈ Matrix.unitaryGroup (V → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  exact pauliOp_unitary P

theorem onQubit_mem (q : V) (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    onQubit q U ∈ Matrix.unitaryGroup (V → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hU' : U * Uᴴ = 1 := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU; exact hU
  unfold onQubit
  rw [conjTranspose_tensorOp, tensorOp_mul]
  have : (fun v => Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) q U v *
      (Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) q U v)ᴴ) = fun _ => 1 := by
    funext v
    by_cases hv : v = q
    · subst hv; simp [hU']
    · simp [Function.update_of_ne hv]
  rw [this, tensorOp_one]

theorem TS_one {q₁ q₂ : V} (hq : q₁ ≠ q₂) : TS q₁ q₂ 1 (fun _ => 1) = 1 := by
  rw [← onPair_eq_TS]
  ext i j
  simp only [onPair, Matrix.of_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h]
    have : ∃ v, i v ≠ j v := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    obtain ⟨v, hv⟩ := this
    by_cases h1 : v = q₁
    · subst h1
      rw [if_neg (by intro hh; exact hv (congrArg Prod.fst hh)), zero_mul]
    · by_cases h2 : v = q₂
      · subst h2
        rw [if_neg (by intro hh; exact hv (congrArg Prod.snd hh)), zero_mul]
      · apply mul_eq_zero_of_right
        apply Finset.prod_eq_zero (Finset.mem_univ v)
        simp [h1, h2, hv]

theorem onPair_mem {q₁ q₂ : V} (hq : q₁ ≠ q₂) (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ) :
    onPair q₁ q₂ U ∈ Matrix.unitaryGroup (V → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have hU' : U * Uᴴ = 1 := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU; exact hU
  rw [onPair_eq_TS, TS_conjTranspose, TS_mul hq, hU']
  simp only [Matrix.conjTranspose_one, Matrix.mul_one]
  exact TS_one hq

theorem gate_mem (g : Gate V) (hg : WFg g) :
    Gate.kraus z0 y0 g ∈ Matrix.unitaryGroup (V → Fin 2) ℂ := by
  obtain ⟨hc, hw⟩ := hg
  cases g with
  | idle q => exact Submonoid.one_mem _
  | u1 q U => exact onQubit_mem q U hc.1
  | u2 q₁ q₂ U => exact onPair_mem (hw q₁ q₂ U rfl) U hc.1
  | prep q => exact absurd hc (by simp [Gate.IsCliffordUnitaryGate])
  | meas q l => exact absurd hc (by simp [Gate.IsCliffordUnitaryGate])
  | ctrl S U => exact absurd hc (by simp [Gate.IsCliffordUnitaryGate])

theorem layer_mem (L : List (Gate V)) (hg : ∀ g ∈ L, WFg g) :
    layerKraus L z0 y0 ∈ Matrix.unitaryGroup (V → Fin 2) ℂ := by
  unfold layerKraus
  apply Submonoid.list_prod_mem
  intro M hM
  rw [List.mem_map] at hM
  obtain ⟨g, hgL, rfl⟩ := hM
  exact gate_mem g (hg g hgL)

theorem kraus_indep (g : Gate V) (hg : WFg g) (x : Record) (y : V → Fin 2) :
    Gate.kraus x y g = Gate.kraus z0 y0 g := by
  obtain ⟨hc, hw⟩ := hg
  cases g with
  | idle q => rfl
  | u1 q U => rfl
  | u2 q₁ q₂ U => rfl
  | prep q => exact absurd hc (by simp [Gate.IsCliffordUnitaryGate])
  | meas q l => exact absurd hc (by simp [Gate.IsCliffordUnitaryGate])
  | ctrl S U => exact absurd hc (by simp [Gate.IsCliffordUnitaryGate])

theorem layer_indep (L : List (Gate V)) (hg : ∀ g ∈ L, WFg g) (x : Record) (y : V → Fin 2) :
    layerKraus L x y = layerKraus L z0 y0 := by
  unfold layerKraus
  congr 1
  apply List.map_congr_left
  intro g hgL
  exact kraus_indep g (hg g hgL) x y

def psign (P Q : Pauli) : ℂ := if P.2 = 1 ∧ Q.1 = 1 then -1 else 1

theorem pmat_mul (P Q : Pauli) : P.mat * Q.mat = psign P Q • (P + Q).mat := by
  obtain ⟨a, b⟩ := P
  obtain ⟨c, d⟩ := Q
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [Pauli.mat, psign, matX, matZ, Matrix.mul_apply, Fin.sum_univ_two])

theorem pauliOp_mul (P Q : V → Pauli) :
    pauliOp P * pauliOp Q = (∏ v, psign (P v) (Q v)) • pauliOp (P + Q) := by
  unfold pauliOp
  rw [tensorOp_mul, ← tensorOp_smul]
  congr 1
  funext v
  rw [pmat_mul]; rfl

theorem pauliOp_zero : pauliOp (0 : V → Pauli) = 1 := by
  have : (fun v => ((0 : V → Pauli) v).mat) = fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    funext v; exact pmat_I
  unfold pauliOp; rw [this, tensorOp_one]

/-- unit-modulus constants -/
def UM (c : ℂ) : Prop := star c * c = 1

theorem UM.mul {a b : ℂ} (ha : UM a) (hb : UM b) : UM (a * b) := by
  unfold UM at *
  rw [star_mul', show star a * star b * (a * b) = (star a * a) * (star b * b) by ring, ha, hb,
    mul_one]

theorem UM_one : UM 1 := by simp [UM]

theorem UM_ne_zero {c : ℂ} (h : UM c) : c ≠ 0 := by
  rintro rfl; simp [UM] at h

theorem UM_of_conj {K : Op V} (hK : K ∈ Matrix.unitaryGroup (V → Fin 2) ℂ) {P Q : V → Pauli} {c : ℂ}
    (h : K * pauliOp P * Kᴴ = c • pauliOp Q) : UM c := by
  have hK' : Kᴴ * K = 1 := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hK; exact hK
  have hK'' : K * Kᴴ = 1 := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hK; exact hK
  have e1 : (K * pauliOp P * Kᴴ) * (K * pauliOp P * Kᴴ)ᴴ = 1 := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc K * pauliOp P * Kᴴ * (K * ((pauliOp P)ᴴ * Kᴴ))
        = K * pauliOp P * (Kᴴ * K) * (pauliOp P)ᴴ * Kᴴ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hK', Matrix.mul_one, Matrix.mul_assoc K, pauliOp_unitary, Matrix.mul_one, hK'']
  rw [h, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    pauliOp_unitary] at e1
  have := congrArg (fun M => M (fun _ => 0) (fun _ => 0)) e1
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
  unfold UM
  rw [mul_comm]; exact this

theorem psign_UM (P Q : V → Pauli) : UM (∏ v, psign (P v) (Q v)) := by
  have : ∀ v, UM (psign (P v) (Q v)) := by
    intro v; unfold UM psign; split_ifs <;> simp
  induction (Finset.univ : Finset V) using Finset.induction_on with
  | empty => simp [UM_one]
  | insert a s ha ih => rw [Finset.prod_insert ha]; exact (this a).mul ih

theorem conj_UM {c : ℂ} (hc : UM c) (K ρ : Op V) : conj (c • K) ρ = conj K ρ := by
  unfold conj
  unfold UM at hc
  have hc' : c * star c = 1 := by rw [mul_comm]; exact hc
  simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc, hc',
    one_smul]

def Good (L : List (Gate V)) : Prop := Circuit.IsPartitionLayer L ∧ ∀ g ∈ L, WFg g

theorem conjPauli_add (L : List (Gate V)) (hL : Good L) (P Q : V → Pauli) :
    conjPauli (layerKraus L z0 y0) (P + Q) =
      conjPauli (layerKraus L z0 y0) P + conjPauli (layerKraus L z0 y0) Q := by
  set K := layerKraus L z0 y0
  obtain ⟨cP, hcP, P', hP, _⟩ := conj_layer L hL.1 hL.2 P
  obtain ⟨cQ, hcQ, Q', hQ, _⟩ := conj_layer L hL.1 hL.2 Q
  rw [conjPauli_eq hcP hP, conjPauli_eq hcQ hQ]
  have hK : K ∈ Matrix.unitaryGroup (V → Fin 2) ℂ := layer_mem L hL.2
  have hK' : Kᴴ * K = 1 := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hK; exact hK
  set sg := ∏ v, psign (P v) (Q v)
  have hsg : sg ≠ 0 := UM_ne_zero (psign_UM P Q)
  have e1 : pauliOp (P + Q) = sg⁻¹ • (pauliOp P * pauliOp Q) := by
    rw [pauliOp_mul, smul_smul, inv_mul_cancel₀ hsg, one_smul]
  have e2 : K * pauliOp (P + Q) * Kᴴ =
      (sg⁻¹ * cP * cQ * ∏ v, psign (P' v) (Q' v)) • pauliOp (P' + Q') := by
    rw [e1]
    calc K * (sg⁻¹ • (pauliOp P * pauliOp Q)) * Kᴴ
        = sg⁻¹ • ((K * pauliOp P * Kᴴ) * (K * pauliOp Q * Kᴴ)) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
          congr 1
          calc K * (pauliOp P * pauliOp Q) * Kᴴ
              = K * pauliOp P * (Kᴴ * K) * pauliOp Q * Kᴴ := by
                rw [hK', Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = (K * pauliOp P * Kᴴ) * (K * pauliOp Q * Kᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hP, hQ, Matrix.smul_mul, Matrix.mul_smul, pauliOp_mul]
          simp only [smul_smul]
          congr 1; ring
  have hne : sg⁻¹ * cP * cQ * ∏ v, psign (P' v) (Q' v) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero hsg) hcP) hcQ)
      (UM_ne_zero (psign_UM P' Q'))
  exact conjPauli_eq hne e2

theorem conjPauli_zero (L : List (Gate V)) (hL : Good L) :
    conjPauli (layerKraus L z0 y0) 0 = 0 := by
  have hK : layerKraus L z0 y0 ∈ Matrix.unitaryGroup (V → Fin 2) ℂ := layer_mem L hL.2
  have hK'' : layerKraus L z0 y0 * (layerKraus L z0 y0)ᴴ = 1 := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hK; exact hK
  apply conjPauli_eq one_ne_zero
  rw [pauliOp_zero, Matrix.mul_one, hK'', one_smul]

theorem conjPauli_sum (L : List (Gate V)) (hL : Good L) {ι : Type*} (S : Finset ι)
    (f : ι → V → Pauli) :
    conjPauli (layerKraus L z0 y0) (∑ i ∈ S, f i) = ∑ i ∈ S, conjPauli (layerKraus L z0 y0) (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [conjPauli_zero L hL]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, conjPauli_add L hL, ih]

theorem iterConj_zero_fun (C : Circuit V) (s j : ℕ)
    (hgood : ∀ i < j, Good (C.layerAt (s + 1 + i))) : iterConj C s j 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [iterConj]
    rw [ih (fun i hi => hgood i (by omega))]
    exact conjPauli_zero _ (hgood j (by omega))

/-! ## The noisy Kraus operator of a unitary circuit -/

noncomputable def Kn (C : Circuit V) (f : ℕ → V → Pauli) (n : ℕ) : Op V :=
  ((List.range n).map fun t => pauliOp (f t) * layerKraus (C.layerAt t) z0 y0).reverse.prod

noncomputable def Wn (C : Circuit V) (n : ℕ) : Op V :=
  ((List.range n).map fun t => layerKraus (C.layerAt t) z0 y0).reverse.prod

noncomputable def An (C : Circuit V) (f : ℕ → V → Pauli) (n : ℕ) : V → Pauli :=
  ∑ s ∈ Finset.range n, iterConj C s (n - 1 - s) (f s)

theorem kraus_prefix (C : Circuit V) (hgood : ∀ t < C.depth, Good (C.layerAt t))
    (f : ℕ → V → Pauli) (n : ℕ) (hn : n ≤ C.depth) :
    ∃ c, UM c ∧ Kn C f n = c • (pauliOp (An C f n) * Wn C n) := by
  induction n with
  | zero => exact ⟨1, UM_one, by simp [Kn, Wn, An, pauliOp_zero]⟩
  | succ n ih =>
    obtain ⟨c, hc, h⟩ := ih (by omega)
    have hL := hgood n (by omega)
    set Ln := layerKraus (C.layerAt n) z0 y0
    have hK : Ln ∈ Matrix.unitaryGroup (V → Fin 2) ℂ := layer_mem _ hL.2
    have hK' : Lnᴴ * Ln = 1 := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hK; exact hK
    obtain ⟨c', hc', B, hB, _⟩ := conj_layer _ hL.1 hL.2 (An C f n)
    have hBc : conjPauli Ln (An C f n) = B := conjPauli_eq hc' hB
    have hUM' : UM c' := UM_of_conj hK hB
    have hA : An C f (n + 1) = f n + B := by
      rw [← hBc]
      unfold An
      rw [conjPauli_sum _ hL, Finset.sum_range_succ, add_comm]
      congr 1
      · simp [iterConj]
      · refine Finset.sum_congr rfl fun s hs => ?_
        rw [Finset.mem_range] at hs
        have e : n + 1 - 1 - s = (n - 1 - s) + 1 := by omega
        rw [e]
        simp only [iterConj]
        have e2 : s + 1 + (n - 1 - s) = n := by omega
        rw [e2]
    have hKn : Kn C f (n + 1) = (pauliOp (f n) * Ln) * Kn C f n := by
      simp [Kn, List.range_succ, List.map_append, List.reverse_append, Ln]
    have hWn : Wn C (n + 1) = Ln * Wn C n := by
      simp [Wn, List.range_succ, List.map_append, List.reverse_append, Ln]
    refine ⟨c * c' * ∏ v, psign (f n v) (B v), (hc.mul hUM').mul (psign_UM _ _), ?_⟩
    rw [hKn, h, hA, hWn]
    calc pauliOp (f n) * Ln * (c • (pauliOp (An C f n) * Wn C n))
        = c • (pauliOp (f n) * (Ln * pauliOp (An C f n) * Lnᴴ) * (Ln * Wn C n)) := by
          rw [Matrix.mul_smul]
          congr 1
          calc pauliOp (f n) * Ln * (pauliOp (An C f n) * Wn C n)
              = pauliOp (f n) * Ln * pauliOp (An C f n) * (Lnᴴ * Ln) * Wn C n := by
                rw [hK', Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = _ := by simp only [Matrix.mul_assoc]
      _ = (c * c' * ∏ v, psign (f n v) (B v)) • (pauliOp (f n + B) * (Ln * Wn C n)) := by
          rw [hB, Matrix.mul_smul, Matrix.smul_mul, pauliOp_mul, Matrix.smul_mul, smul_smul,
            smul_smul]

def extF {D : ℕ} (F : Fault D V) : ℕ → V → Pauli :=
  fun s => if h : s < D then F ⟨s, h⟩ else fun _ => Pauli.I

theorem noisyKraus_eq (C : Circuit V) (hgood : ∀ t < C.depth, Good (C.layerAt t))
    (F : Fault C.depth V) (x : Record) (y : Fin C.depth → V → Fin 2) :
    C.noisyKraus F x y = Kn C (extF F) C.depth := by
  unfold Circuit.noisyKraus Kn
  congr 2
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range]
    have hi : i < C.depth := by simpa using h1
    simp only [extF, dif_pos hi]
    congr 1
    exact layer_indep _ (hgood i hi).2 x (y ⟨i, hi⟩)

theorem ls_mono {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {D : ℕ} (F : Ω → Fault D V)
    {q q' : ℝ} (hF : IsLocalStochastic μ F q) (hq : 0 ≤ q) (hqq : q ≤ q') :
    IsLocalStochastic μ F q' :=
  ⟨hF.1, fun W => (hF.2 W).trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hq hqq _))⟩

theorem string_to_last {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {D : ℕ}
    (X : Ω → V → Pauli) (q : ℝ) (hX : IsLocalStochasticString μ X q) :
    IsLocalStochastic μ (fun ω (t : Fin D) v => if t.val + 1 = D then X ω v else Pauli.I) q := by
  have hmX : Measurable X :=
    (measurable_of_countable (fun f : Fin 1 → V → Pauli => f 0)).comp hX.1
  refine ⟨(measurable_of_countable (fun (P : V → Pauli) (t : Fin D) v =>
    if t.val + 1 = D then P v else Pauli.I)).comp hmX, fun W => ?_⟩
  by_cases hall : ∀ w ∈ W, w.1.val + 1 = D
  · have hinj : Set.InjOn (fun w : Fin D × V => ((0 : Fin 1), w.2)) (W : Set (Fin D × V)) := by
      intro a ha b hb hab
      simp only [Prod.mk.injEq, true_and] at hab
      have h1 := hall a ha
      have h2 := hall b hb
      exact Prod.ext (Fin.ext (by omega)) hab
    have h := hX.2 (W.image fun w => ((0 : Fin 1), w.2))
    rw [Finset.card_image_of_injOn hinj] at h
    refine le_trans (measure_mono ?_) h
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    intro u hu
    rw [Finset.mem_image] at hu
    obtain ⟨w, hw, rfl⟩ := hu
    have := hω hw
    simp only [Fault.supp, Finset.mem_filter, Finset.mem_univ, true_and, if_pos (hall w hw)] at this ⊢
    exact this
  · push_neg at hall
    obtain ⟨w, hw, hwl⟩ := hall
    have : {ω | W ⊆ Fault.supp (fun (t : Fin D) (v : V) => if t.val + 1 = D then X ω v else Pauli.I)} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hsub
      have := hsub hw
      simp only [Fault.supp, Finset.mem_filter, Finset.mem_univ, true_and, if_neg hwl] at this
      exact this rfl
    show μ {ω | W ⊆ Fault.supp (fun (t : Fin D) (v : V) => if t.val + 1 = D then X ω v else Pauli.I)} ≤ _
    rw [this, measure_empty]; exact bot_le

theorem iter_bound (p : ℝ) (hp0 : 0 ≤ p) (i : ℕ) :
    (fun x : ℝ => Real.sqrt (2 * x))^[i] p ≤ 2 * p ^ ((2 : ℝ) ^ (-(i : ℝ))) := by
  induction i with
  | zero => simp; linarith
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    calc Real.sqrt (2 * (fun x : ℝ => Real.sqrt (2 * x))^[i] p)
        ≤ Real.sqrt (2 * (2 * p ^ ((2 : ℝ) ^ (-(i : ℝ))))) :=
          Real.sqrt_le_sqrt (by linarith)
      _ = 2 * p ^ ((2 : ℝ) ^ (-((i + 1 : ℕ) : ℝ))) := by
          rw [← mul_assoc, show (2 : ℝ) * 2 = 2 ^ 2 by norm_num,
            Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hp0]
          congr 1
          push_cast
          rw [neg_add, Real.rpow_add (by norm_num), Real.rpow_neg_one]
          ring

end L512

open CP L512 in
/-- Lemma 5.1.2 (arXiv:2604.05870v1, p. 40). -/
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (C : Circuit V)
    (hC : C.IsUnitaryClifford) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (F : Ω → Fault C.depth V)
    (hF : IsLocalStochastic μ F p) :
    ∃ F' : Ω → Fault C.depth V,
      IsLocalStochastic μ F'
        (C.depth * (2 * p ^ ((2 : ℝ) ^ (-((C.depth : ℝ) - 1)))) ^ (1 / (C.depth : ℝ))) ∧
      (∀ ω, ∀ w ∈ (F' ω).supp, w.1.val + 1 = C.depth) ∧
      ∀ ω, C.noisyChannel (F ω) = C.noisyChannel (F' ω) := by
  have hgood : ∀ t < C.depth, Good (C.layerAt t) := by
    intro t ht
    obtain ⟨hwf, hcl⟩ := hC
    obtain ⟨h1, h2⟩ := hwf.1 _ ht
    refine ⟨h1, fun g hg => ⟨hcl _ g hg, ?_⟩⟩
    intro q₁ q₂ U hgU
    have := h2 g hg
    subst hgU
    exact this.1
  rcases Nat.eq_zero_or_pos C.depth with hD0 | hDpos
  · -- no layers
    refine ⟨F, ⟨hF.1, fun W => ?_⟩, fun ω w _ => absurd w.1.isLt (by omega), fun ω => rfl⟩
    have hW : W = ∅ := by
      ext w; exact absurd w.1.isLt (by omega)
    subst hW
    simp [prob_le_one]
  let A : Ω → V → Pauli := fun ω => An C (extF (F ω)) C.depth
  let F' : Ω → Fault C.depth V := fun ω t v => if t.val + 1 = C.depth then A ω v else Pauli.I
  -- the propagated faults
  have hprop : ∀ (P : V → Pauli) (s : ℕ) (hs : s < C.depth),
      conjPauli (C.unitaryAfter s) P = iterConj C s (C.depth - 1 - s) P := by
    intro P s hs
    have e : s + 1 + (C.depth - 1 - s) = C.depth := by omega
    rw [unitaryAfter_eq C s (C.depth - 1 - s) e]
    obtain ⟨c, hc, h⟩ := iterConj_spec C s P (C.depth - 1 - s) (fun i hi => hgood _ (by omega))
    exact conjPauli_eq hc h
  have hA : ∀ ω, A ω = ∑ i : Fin C.depth, conjPauli (C.unitaryAfter (C.depth - 1 - i))
      (F ω ⟨C.depth - 1 - i, by omega⟩) := by
    intro ω
    simp only [A, An]
    rw [Finset.sum_range (fun s => iterConj C s (C.depth - 1 - s) (extF (F ω) s))]
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hr : (Fin.revPerm i).val = C.depth - 1 - i.val := by simp [Fin.val_rev]; omega
    have hri : Fin.revPerm i = ⟨C.depth - 1 - i.val, by omega⟩ := Fin.ext hr
    rw [hri]
    simp only
    rw [hprop _ _ (by omega)]
    simp only [extF, dif_pos (show C.depth - 1 - i.val < C.depth by omega)]
  refine ⟨F', ?_, ?_, ?_⟩
  · -- local stochasticity
    let G : Fin C.depth → Ω → Fault C.depth V := fun i ω t v =>
      if t.val + 1 = C.depth then conjPauli (C.unitaryAfter (C.depth - 1 - i)) (F ω ⟨C.depth - 1 - i, by omega⟩) v
      else Pauli.I
    have hG : ∀ i, IsLocalStochastic μ (G i) ((fun x : ℝ => Real.sqrt (2 * x))^[i] p) := by
      intro i
      exact string_to_last μ _ _ (claim513 C hC μ p hp0 hp1 F hF i i.isLt)
    have h3 := (FTOneShotEnt.lemma_2_4_2 C.depth μ).2.2 C.depth hDpos G
      (fun i => (fun x : ℝ => Real.sqrt (2 * x))^[i] p) (fun i => CP.iter_nonneg p hp0 i) hG
    have hsum : (fun ω t v => ∑ i, G i ω t v) = F' := by
      funext ω t v
      simp only [G, F']
      by_cases ht : t.val + 1 = C.depth
      · simp only [if_pos ht]
        rw [hA ω, Finset.sum_apply]
      · simp only [if_neg ht]
        exact Finset.sum_const_zero
    rw [hsum] at h3
    refine ls_mono μ F' h3 ?_ ?_
    · apply mul_nonneg (by positivity)
      exact le_trans (by positivity) (Finset.le_sup' (fun i : Fin C.depth =>
        ((fun x : ℝ => Real.sqrt (2 * x))^[i] p) ^ (1 / (C.depth : ℝ))) (Finset.mem_univ ⟨0, hDpos⟩))
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sup'_le
      intro i _
      apply Real.rpow_le_rpow (CP.iter_nonneg p hp0 i) _ (by positivity)
      refine le_trans (iter_bound p hp0 i) ?_
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have hi : (i : ℝ) ≤ (C.depth : ℝ) - 1 := by
        have := i.isLt
        have h' : (i : ℕ) + 1 ≤ C.depth := this
        have : ((i : ℕ) : ℝ) + 1 ≤ (C.depth : ℝ) := by exact_mod_cast h'
        linarith
      have hexp : (2 : ℝ) ^ (-((C.depth : ℝ) - 1)) ≤ (2 : ℝ) ^ (-(i : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rcases eq_or_lt_of_le hp0 with h0 | h0
      · subst h0
        rw [Real.zero_rpow (by positivity), Real.zero_rpow (by positivity)]
      · exact Real.rpow_le_rpow_of_exponent_ge h0 hp1 hexp
  · -- support on the last layer
    intro ω w hw
    simp only [Fault.supp, Finset.mem_filter, Finset.mem_univ, true_and, F'] at hw
    by_contra hne
    exact hw (if_neg hne)
  · -- the noisy channels agree
    intro ω
    funext ρ
    unfold Circuit.noisyChannel Circuit.noisyBranch
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    split_ifs with hy
    · rw [noisyKraus_eq C hgood, noisyKraus_eq C hgood]
      obtain ⟨c, hc, h⟩ := kraus_prefix C hgood (extF (F ω)) C.depth le_rfl
      obtain ⟨c', hc', h'⟩ := kraus_prefix C hgood (extF (F' ω)) C.depth le_rfl
      have hA' : An C (extF (F' ω)) C.depth = A ω := by
        unfold An
        rw [Finset.sum_eq_single (C.depth - 1)]
        · have e : C.depth - 1 - (C.depth - 1) = 0 := by omega
          rw [e]
          simp only [iterConj, extF, dif_pos (show C.depth - 1 < C.depth by omega), F']
          funext v
          rw [if_pos (show C.depth - 1 + 1 = C.depth by omega)]
        · intro s hs hne
          rw [Finset.mem_range] at hs
          have : extF (F' ω) s = 0 := by
            simp only [extF, dif_pos hs, F']
            funext v
            rw [if_neg (show ¬ (s + 1 = C.depth) by omega)]
            rfl
          rw [this]
          exact iterConj_zero_fun C s _ (fun i hi => hgood _ (by omega))
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      rw [h, h', hA', conj_UM hc, conj_UM hc']
    · rfl
