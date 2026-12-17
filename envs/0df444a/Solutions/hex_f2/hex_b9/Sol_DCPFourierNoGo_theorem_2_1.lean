-- Prove2me | solution 1 for DCPFourierNoGo.theorem_2_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:44:52.971512+00:00
-- url     : https://prove2.me/submissions/b2ced02f-3e0c-4762-a687-5df450a13e89

import Mathlib
import Definitions.hex_90.hex_77.Def_ShadowTomography_QuantumLB_POVM
import Definitions.hex_cf.hex_fb.Def_DCPFourierNoGo_Advantage
import Definitions.hex_8e.hex_b8.Def_DCPFourierNoGo_RegevState
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Theorems.hex_b8.hex_9e.Thm_DCPFourierNoGo_lemma_3_2
import Theorems.hex_c0.hex_ac.Thm_DCPFourierNoGo_claim_4_1
import Theorems.hex_11.hex_8a.Thm_ScalablePassiveQRAM_Device_trace_norm_toolkit

open DCPFourierNoGo
open ShadowTomography.QuantumLB
open Matrix
open scoped MatrixOrder ComplexOrder

namespace T21

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma phase_mul_self (n : ℕ) (d : ZMod (2 ^ n)) (h : Bool) : phase n d h * phase n d h = 1 := by
  unfold phase
  rw [← pow_add, ← two_mul, pow_mul]
  simp

lemma star_phase (n : ℕ) (d : ZMod (2 ^ n)) (h : Bool) : star (phase n d h) = phase n d h := by
  unfold phase
  simp [star_pow]

lemma norm_phase (n : ℕ) (d : ZMod (2 ^ n)) (h : Bool) : ‖phase n d h‖ = 1 := by
  unfold phase
  simp

/-- Entry formula for the dephasing channel. -/
lemma dephaseBy_apply {E κ : Type} [Fintype E] [DecidableEq E] [Fintype κ] [DecidableEq κ]
    (key : E → κ) (ρ : Matrix E E ℂ) (p q : E) :
    dephaseBy key ρ p q = if key p = key q then ρ p q else 0 := by
  unfold dephaseBy keyProj
  rw [Matrix.sum_apply]
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases h : key p = key q
  · rw [if_pos h, Finset.sum_eq_single (key p)]
    · simp [h]
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero (fun x _ => ?_)
    by_cases hx : key p = x
    · have : ¬ key q = x := fun h' => h (hx.trans h'.symm)
      simp [this]
    · simp [hx]

/-- The closed-form vector `ψ_{y,z}`. -/
noncomputable def psi {n K : ℕ} (H : ι → ZMod (2 ^ n) → Fin K) (d : ZMod (2 ^ n))
    (y : ι → ZMod (2 ^ n)) (z : ZMod (2 ^ (n - 1))) : InSpace ι K n → ℂ :=
  fun p => if p.1 = (digestVec H y, z) ∧ p.2.2 = f0 n y p.2.1 ∧ f1 n y p.2.1 = z then
    phase n d (f0 n y p.2.1) else 0

lemma block_eq {n K : ℕ} (H : ι → ZMod (2 ^ n) → Fin K) (d : ZMod (2 ^ n))
    (y : ι → ZMod (2 ^ n)) (z : ZMod (2 ^ (n - 1))) :
    (∑ b : ι → Bool, ∑ b' : ι → Bool,
      if f1 n y b = z ∧ f1 n y b' = z then
        (phase n d (f0 n y b) * phase n d (f0 n y b')) •
          Matrix.single (((digestVec H y, z), (b, f0 n y b)) : InSpace ι K n)
            ((digestVec H y, z), (b', f0 n y b')) (1 : ℂ)
      else 0) = vecMulVec (psi H d y z) (star (psi H d y z)) := by
  ext p q
  rw [Matrix.sum_apply, Finset.sum_eq_single p.2.1]
  · rw [Matrix.sum_apply, Finset.sum_eq_single q.2.1]
    · rw [vecMulVec_apply]
      unfold psi
      simp only [Pi.star_apply]
      by_cases hp : p.1 = (digestVec H y, z) ∧ p.2.2 = f0 n y p.2.1 ∧ f1 n y p.2.1 = z
      · by_cases hq : q.1 = (digestVec H y, z) ∧ q.2.2 = f0 n y q.2.1 ∧ f1 n y q.2.1 = z
        · rw [if_pos hp, if_pos hq, if_pos ⟨hp.2.2, hq.2.2⟩, star_phase]
          have e1 : (((digestVec H y, z), (p.2.1, f0 n y p.2.1)) : InSpace ι K n) = p := by
            ext <;> simp [hp.1, hp.2.1]
          have e2 : (((digestVec H y, z), (q.2.1, f0 n y q.2.1)) : InSpace ι K n) = q := by
            ext <;> simp [hq.1, hq.2.1]
          rw [Matrix.smul_apply, e1, e2, Matrix.single_apply_same, smul_eq_mul, mul_one]
        · rw [if_neg hq]
          simp only [star_zero, mul_zero]
          split_ifs with h1
          · rw [Matrix.smul_apply, Matrix.single_apply]
            rw [if_neg]
            · simp
            · rintro ⟨-, h2⟩
              apply hq
              refine ⟨?_, ?_, h1.2⟩
              · rw [← h2]
              · rw [← h2]
          · rfl
      · rw [if_neg hp, zero_mul]
        split_ifs with h1
        · rw [Matrix.smul_apply, Matrix.single_apply]
          rw [if_neg]
          · simp
          · rintro ⟨h2, -⟩
            apply hp
            refine ⟨?_, ?_, h1.1⟩
            · rw [← h2]
            · rw [← h2]
        · rfl
    · intro b' _ hb'
      split_ifs with h1
      · rw [Matrix.smul_apply, Matrix.single_apply, if_neg]
        · simp
        · rintro ⟨-, h2⟩
          apply hb'
          rw [← h2]
      · rfl
    · simp
  · intro b _ hb
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero (fun b' _ => ?_)
    split_ifs with h1
    · rw [Matrix.smul_apply, Matrix.single_apply, if_neg]
      · simp
      · rintro ⟨h2, -⟩
        apply hb
        rw [← h2]
    · rfl
  · simp


lemma rho_eq {n K : ℕ} (H : ι → ZMod (2 ^ n) → Fin K) (d : ZMod (2 ^ n)) :
    rho H d = ((2 : ℂ) ^ Fintype.card ι * ((2 : ℂ) ^ n) ^ Fintype.card ι)⁻¹ •
      ∑ y : ι → ZMod (2 ^ n), ∑ z : ZMod (2 ^ (n - 1)),
        vecMulVec (psi H d y z) (star (psi H d y z)) := by
  unfold rho
  congr 1
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => ?_))
  exact block_eq H d y z

/-- Squared Euclidean norm of a vector. -/
noncomputable def nsq {E : Type} [Fintype E] (u : E → ℂ) : ℝ := ∑ p, ‖u p‖ ^ 2

lemma nsq_nonneg {E : Type} [Fintype E] (u : E → ℂ) : 0 ≤ nsq u :=
  Finset.sum_nonneg (fun p _ => by positivity)

/-- Norm of a vector supported on the basis states `((X), (b, g b))`, `P b`, with unimodular
coefficients. -/
lemma nsq_form {n K : ℕ} (X : (ι → Fin K) × ZMod (2 ^ (n - 1))) (g : (ι → Bool) → Bool)
    (P : (ι → Bool) → Prop) [DecidablePred P] (w : (ι → Bool) → ℂ) (hw : ∀ b, ‖w b‖ = 1) :
    nsq (fun p : InSpace ι K n => if p.1 = X ∧ p.2.2 = g p.2.1 ∧ P p.2.1 then w p.2.1 else 0) =
      ((Finset.univ.filter P).card : ℝ) := by
  unfold nsq
  rw [Fintype.sum_prod_type, Finset.sum_eq_single X]
  · rw [Fintype.sum_prod_type]
    rw [← Finset.sum_boole]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.sum_eq_single (g b)]
    · by_cases hP : P b
      · simp [hP, hw]
      · simp [hP]
    · intro h _ hh
      simp [hh]
    · simp
  · intro x _ hx
    refine Finset.sum_eq_zero (fun q _ => ?_)
    simp [hx]
  · simp

lemma star_dot_self' {E : Type} [Fintype E] (u : E → ℂ) :
    star u ⬝ᵥ u = ((∑ p, ‖u p‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]


/-! ### Trace-norm facts (from the published toolkit) -/

lemma tn_add_le {E : Type} [Fintype E] [DecidableEq E] (A B : Matrix E E ℂ) :
    WildeQIT.traceNorm (A + B) ≤ WildeQIT.traceNorm A + WildeQIT.traceNorm B :=
  ScalablePassiveQRAM.Device.trace_norm_toolkit.1 A B

lemma tn_smul {E : Type} [Fintype E] [DecidableEq E] (c : ℂ) (A : Matrix E E ℂ) :
    WildeQIT.traceNorm (c • A) = ‖c‖ * WildeQIT.traceNorm A :=
  ScalablePassiveQRAM.Device.trace_norm_toolkit.2.1 c A

lemma tn_neg {E : Type} [Fintype E] [DecidableEq E] (A : Matrix E E ℂ) :
    WildeQIT.traceNorm (-A) = WildeQIT.traceNorm A := by
  have := tn_smul (-1 : ℂ) A
  simpa using this

lemma tn_zero {E : Type} [Fintype E] [DecidableEq E] :
    WildeQIT.traceNorm (0 : Matrix E E ℂ) = 0 := by
  have := tn_smul (0 : ℂ) (0 : Matrix E E ℂ)
  simpa using this

/-- The dephasing map `ρ ↦ Σ_x Π_x ρ Π_x` as a quantum channel in Kraus form. -/
noncomputable def dephChannel {E κ : Type} [Fintype E] [DecidableEq E] [Fintype κ]
    [DecidableEq κ] (key : E → κ) : WildeQIT.QChannel E E where
  ι := κ
  K := fun x => keyProj key x
  complete := by
    ext p q
    rw [Matrix.sum_apply]
    unfold keyProj
    simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply]
    by_cases hpq : p = q
    · subst hpq
      simp only [if_true]
      rw [Finset.sum_eq_single (key p)]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · simp
    · simp [hpq]

lemma dephChannel_apply {E κ : Type} [Fintype E] [DecidableEq E] [Fintype κ] [DecidableEq κ]
    (key : E → κ) (ρ : Matrix E E ℂ) : (dephChannel key).apply ρ = dephaseBy key ρ := by
  unfold WildeQIT.QChannel.apply dephaseBy dephChannel
  refine Finset.sum_congr rfl (fun x _ => ?_)
  unfold keyProj
  rw [Matrix.diagonal_conjTranspose]
  congr 2
  funext e
  simp only [Pi.star_apply]
  split_ifs <;> simp

/-- Data processing: dephasing does not increase the trace norm. -/
lemma tn_dephase_le {E κ : Type} [Fintype E] [DecidableEq E] [Fintype κ] [DecidableEq κ]
    (key : E → κ) (ρ : Matrix E E ℂ) :
    WildeQIT.traceNorm (dephaseBy key ρ) ≤ WildeQIT.traceNorm ρ := by
  rw [← dephChannel_apply]
  exact ScalablePassiveQRAM.Device.trace_norm_toolkit.2.2.2.2.1 (dephChannel key) ρ


/-! ### `ρ_d` is a density operator -/

lemma coef_eq (n : ℕ) :
    ((2 : ℂ) ^ Fintype.card ι * ((2 : ℂ) ^ n) ^ Fintype.card ι)⁻¹ =
      (((2 : ℝ) ^ Fintype.card ι * ((2 : ℝ) ^ n) ^ Fintype.card ι)⁻¹ : ℝ) := by
  push_cast; rfl

lemma rho_density {n K : ℕ} (H : ι → ZMod (2 ^ n) → Fin K) (d : ZMod (2 ^ n)) :
    WildeQIT.IsDensityOperator (rho H d) := by
  rw [rho_eq, coef_eq]
  constructor
  · apply Matrix.PosSemidef.smul
    · exact Matrix.posSemidef_sum _ (fun y _ =>
        Matrix.posSemidef_sum _ (fun z _ => posSemidef_vecMulVec_self_star _))
    · exact Complex.zero_le_real.mpr (by positivity)
  · rw [Matrix.trace_smul, Matrix.trace_sum]
    simp_rw [Matrix.trace_sum, trace_vecMulVec]
    have hz : ∀ (y : ι → ZMod (2 ^ n)) (z : ZMod (2 ^ (n - 1))),
        psi H d y z ⬝ᵥ star (psi H d y z) =
          (((Finset.univ.filter (fun b : ι → Bool => f1 n y b = z)).card : ℝ) : ℂ) := by
      intro y z
      rw [dotProduct_comm, star_dot_self']
      congr 1
      have := nsq_form (n := n) (K := K) (digestVec H y, z) (f0 n y)
        (fun b : ι → Bool => f1 n y b = z) (fun b => phase n d (f0 n y b))
        (fun b => norm_phase _ _ _)
      unfold nsq at this
      unfold psi
      exact this
    simp_rw [hz]
    have hy : ∀ y : ι → ZMod (2 ^ n), ∑ z : ZMod (2 ^ (n - 1)),
        (((Finset.univ.filter (fun b : ι → Bool => f1 n y b = z)).card : ℝ) : ℂ) =
          ((2 : ℝ) ^ Fintype.card ι : ℝ) := by
      intro y
      have := Finset.card_eq_sum_card_fiberwise (f := f1 n y)
        (s := (Finset.univ : Finset (ι → Bool))) (t := Finset.univ)
        (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool] at this
      have h2 : ((2 ^ Fintype.card ι : ℕ) : ℂ) = ∑ z : ZMod (2 ^ (n - 1)),
          (((Finset.univ.filter (fun b : ι → Bool => f1 n y b = z)).card : ℕ) : ℂ) := by
        rw [this]; push_cast; rfl
      push_cast at h2 ⊢
      exact h2.symm
    simp_rw [hy]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul,
      smul_eq_mul]
    push_cast
    field_simp

/-! ### Dephasing hybrids -/

lemma key_eq_iff {n K : ℕ} (T : Finset ι) (p q : InSpace ι K n) :
    ((fun j : T => p.2.1 j) = (fun j : T => q.2.1 j)) ↔ ∀ j ∈ T, p.2.1 j = q.2.1 j := by
  constructor
  · intro h j hj
    exact congrFun h ⟨j, hj⟩
  · intro h
    funext j
    exact h j j.2

lemma rhoDeph_empty {n K : ℕ} (H : ι → ZMod (2 ^ n) → Fin K) (d : ZMod (2 ^ n)) :
    rhoDeph H d ∅ = rho H d := by
  ext p q
  unfold rhoDeph
  rw [dephaseBy_apply, if_pos]
  exact (key_eq_iff ∅ p q).mpr (fun j hj => absurd hj (Finset.notMem_empty j))

lemma rhoDeph_insert_diff {n K : ℕ} (H : ι → ZMod (2 ^ n) → Fin K) (d : ZMod (2 ^ n))
    (i : ι) (S : Finset ι) :
    rhoDeph H d S - rhoDeph H d (insert i S) =
      dephaseBy (fun e : InSpace ι K n => fun j : S => e.2.1 j) (rho H d - rhoDephOne H d i) := by
  ext p q
  unfold rhoDeph rhoDephOne
  rw [Matrix.sub_apply, dephaseBy_apply, dephaseBy_apply, dephaseBy_apply, Matrix.sub_apply,
    dephaseBy_apply]
  simp only [key_eq_iff, Finset.forall_mem_insert]
  by_cases h1 : ∀ j ∈ S, p.2.1 j = q.2.1 j
  · by_cases h2 : p.2.1 i = q.2.1 i
    · simp [h1, h2]
    · simp [h1, h2]
  · simp [h1]

lemma telescope {n K : ℕ} (hn : 1 ≤ n) (H : ι → ZMod (2 ^ n) → Fin K) (d : ZMod (2 ^ n))
    (S : Finset ι) :
    WildeQIT.traceNorm (rho H d - rhoDeph H d S) ≤ S.card * Real.sqrt ((K : ℝ) / 2 ^ n) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [rhoDeph_empty, sub_self, tn_zero]
    simp
  | insert i S hi ih =>
    have hstep : WildeQIT.traceNorm (rhoDeph H d S - rhoDeph H d (insert i S)) ≤
        Real.sqrt ((K : ℝ) / 2 ^ n) := by
      rw [rhoDeph_insert_diff]
      exact (tn_dephase_le _ _).trans (DCPFourierNoGo.claim_4_1 n K hn H i d)
    calc WildeQIT.traceNorm (rho H d - rhoDeph H d (insert i S))
        = WildeQIT.traceNorm ((rho H d - rhoDeph H d S) +
            (rhoDeph H d S - rhoDeph H d (insert i S))) := by
          congr 1; abel
      _ ≤ WildeQIT.traceNorm (rho H d - rhoDeph H d S) +
            WildeQIT.traceNorm (rhoDeph H d S - rhoDeph H d (insert i S)) := tn_add_le _ _
      _ ≤ S.card * Real.sqrt ((K : ℝ) / 2 ^ n) + Real.sqrt ((K : ℝ) / 2 ^ n) :=
          add_le_add ih hstep
      _ = (insert i S).card * Real.sqrt ((K : ℝ) / 2 ^ n) := by
          rw [Finset.card_insert_of_notMem hi]; push_cast; ring

/-- After all control qubits are dephased, the state no longer depends on the secret. -/
lemma rhoDeph_univ_indep {n K : ℕ} (H : ι → ZMod (2 ^ n) → Fin K) (d d' : ZMod (2 ^ n)) :
    rhoDeph H d Finset.univ = rhoDeph H d' Finset.univ := by
  ext p q
  unfold rhoDeph
  rw [dephaseBy_apply, dephaseBy_apply]
  split_ifs with h
  · have hb : p.2.1 = q.2.1 := by
      funext j
      exact (key_eq_iff Finset.univ p q).mp h j (Finset.mem_univ j)
    rw [rho_eq, rho_eq]
    simp only [Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply]
    congr 1
    refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => ?_))
    unfold psi
    rw [← hb]
    split_ifs <;> simp [star_phase, phase_mul_self]
  · rfl

end T21

/-- **Theorem 2.1** (arXiv:2609.40062v1, p. 4). Let `n ≥ 1`, `N = 2^n`, let the `m` Fourier
samples be indexed by a finite set `ι` (`m = |ι|`), and fix arbitrary digest functions
`H_j : Z_N → [K]`, `j ∈ ι`. Let `d₀, d₁ ∈ Z_N` be secrets with least-significant bit `0` and `1`.
Then every algorithm that is given only the classical information `(H_1(y_1), …, H_m(y_m)), z`
and the post-Step-2 state `|ψ²_{y,z,d}⟩` (the state `ρ_d` of Section 4.1), modelled as an
arbitrary POVM `P` with finite output space `U`, distinguishes `d₀` from `d₁` with
advantage (Definition 3.1) at most `m √(K/N)`. -/
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] (n K : ℕ) (hn : 1 ≤ n)
    (H : ι → ZMod (2 ^ n) → Fin K) (d₀ d₁ : ZMod (2 ^ n))
    (hd₀ : d₀.val % 2 = 0) (hd₁ : d₁.val % 2 = 1)
    {U : Type} [Fintype U] (P : POVM U (InSpace ι K n)) :
    advantage P (rho H d₀) (rho H d₁) ≤
      (Fintype.card ι : ℝ) * Real.sqrt ((K : ℝ) / 2 ^ n) := by
  classical
  set s := Real.sqrt ((K : ℝ) / 2 ^ n) with hs
  have h32 := DCPFourierNoGo.lemma_3_2 (rho H d₀) (rho H d₁) (T21.rho_density H d₀)
    (T21.rho_density H d₁) P
  have htel : ∀ d, WildeQIT.traceNorm (rho H d - rhoDeph H d Finset.univ) ≤
      (Fintype.card ι : ℝ) * s := by
    intro d
    have := T21.telescope hn H d Finset.univ
    rwa [Finset.card_univ] at this
  have heq := T21.rhoDeph_univ_indep H d₀ d₁
  have htri : WildeQIT.traceNorm (rho H d₀ - rho H d₁) ≤ 2 * ((Fintype.card ι : ℝ) * s) := by
    have hsplit : rho H d₀ - rho H d₁ = (rho H d₀ - rhoDeph H d₀ Finset.univ) +
        -(rho H d₁ - rhoDeph H d₁ Finset.univ) := by
      rw [heq]; abel
    rw [hsplit]
    calc WildeQIT.traceNorm ((rho H d₀ - rhoDeph H d₀ Finset.univ) +
          -(rho H d₁ - rhoDeph H d₁ Finset.univ))
        ≤ WildeQIT.traceNorm (rho H d₀ - rhoDeph H d₀ Finset.univ) +
            WildeQIT.traceNorm (-(rho H d₁ - rhoDeph H d₁ Finset.univ)) := T21.tn_add_le _ _
      _ = WildeQIT.traceNorm (rho H d₀ - rhoDeph H d₀ Finset.univ) +
            WildeQIT.traceNorm (rho H d₁ - rhoDeph H d₁ Finset.univ) := by rw [T21.tn_neg]
      _ ≤ (Fintype.card ι : ℝ) * s + (Fintype.card ι : ℝ) * s := add_le_add (htel d₀) (htel d₁)
      _ = 2 * ((Fintype.card ι : ℝ) * s) := by ring
  calc advantage P (rho H d₀) (rho H d₁)
      ≤ (1 / 2 : ℝ) * WildeQIT.traceNorm (rho H d₀ - rho H d₁) := h32
    _ ≤ (1 / 2 : ℝ) * (2 * ((Fintype.card ι : ℝ) * s)) :=
        mul_le_mul_of_nonneg_left htri (by norm_num)
    _ = (Fintype.card ι : ℝ) * s := by ring
