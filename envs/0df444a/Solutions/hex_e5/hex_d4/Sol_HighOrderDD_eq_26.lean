-- Prove2me | solution 1 for HighOrderDD.eq_26
-- status  : ACCEPTED   (prove)
-- author  : @M3
-- created : 2026-12-12T15:34:04.551271+00:00
-- url     : https://prove2.me/submissions/c2281245-d9a5-4863-9f1f-6cbd81c7dd20

import Mathlib
import Definitions.hex_90.hex_38.Def_HighOrderDD_SystemBath
import Definitions.hex_a3.hex_56.Def_HighOrderDD_Switching
import Definitions.hex_28.hex_eb.Def_HighOrderDD_Consensus
set_option autoImplicit false
section
open Matrix QThermalClassical QThermalClassical.Supplement HighOrderDD
namespace DDT
noncomputable section
variable {n : ℕ}
abbrev W (n : ℕ) := PauliWord (Fin n)
abbrev A (n : ℕ) := Op (Fin n)
lemma tmul (M N : Fin n → Matrix Bool Bool ℂ) :
    tensorOp M * tensorOp N = tensorOp (fun i => M i * N i) := by
  ext a b
  simp only [tensorOp, mul_apply, of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => Bool)
    (fun i j => M i (a i) j * N i j (b i))).symm

lemma sq (s : W n) : pauliOp s * pauliOp s = 1 := by
  have h (i : Fin 4) : pauli1 i * pauli1 i = 1 := by
    fin_cases i <;> ext a b <;> cases a <;> cases b <;>
      norm_num [pauli1, Fin.ext_iff, QAlgorithms.pauliX, QAlgorithms.pauliY,
        QAlgorithms.pauliZ, mul_apply, Fintype.sum_bool, one_apply, diagonal_apply, Complex.I_mul_I]
  unfold pauliOp
  rw [tmul]
  simp_rw [h]
  ext a b
  simp [tensorOp, one_apply, Fintype.prod_ite_zero, funext_iff]

lemma orth (s t : W n) (hne : t ≠ s) : trace (pauliOp s * pauliOp t) = 0 := by
  have h (a b : Fin 4) (hab : b ≠ a) : trace (pauli1 a * pauli1 b) = 0 := by
    fin_cases a <;> fin_cases b <;>
      norm_num [trace, diag_apply, pauli1, Fin.ext_iff, QAlgorithms.pauliX, QAlgorithms.pauliY,
        QAlgorithms.pauliZ, mul_apply, Fintype.sum_bool, one_apply, diagonal_apply, Complex.I_mul_I] at *
  unfold pauliOp
  rw [tmul]
  change (∑ x : Fin n → Bool, ∏ i, (pauli1 (s i) * pauli1 (t i)) (x i) (x i)) = 0
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => Bool)
    (fun i j => (pauli1 (s i) * pauli1 (t i)) j j)]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  exact Finset.prod_eq_zero (Finset.mem_univ i) (h _ _ hi)

lemma fourth (g : A n) (hg : g ∈ pauliGroup (Fin n)) : g ^ 4 = 1 := by
  obtain ⟨j,s,rfl⟩ := hg
  rw [smul_pow, pow_right_comm, Complex.I_pow_four, one_pow, one_smul,
    show 4 = 2 * 2 by decide, pow_mul, pow_two (pauliOp s), sq, one_pow]

def z (a b : Fin 4) : ℝ := if a = 0 ∨ b = 0 ∨ a = b then (1 : ℝ) else -1
lemma small (a b : Fin 4) : (pauli1 a)ᴴ * pauli1 b * pauli1 a = z a b • pauli1 b := by
    fin_cases a <;> fin_cases b <;> ext i k <;> cases i <;> cases k <;>
      norm_num [z, pauli1, Fin.ext_iff, QAlgorithms.pauliX, QAlgorithms.pauliY,
        QAlgorithms.pauliZ, Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply, Matrix.diagonal_apply, Complex.I_mul_I]

lemma pm (g : A n) (hg : g ∈ pauliGroup (Fin n)) (s : W n) :
    gᴴ * pauliOp s * g = pauliOp s ∨ gᴴ * pauliOp s * g = -pauliOp s := by
  obtain ⟨j,t,rfl⟩ := hg
  have phase : star (Complex.I ^ (j : ℕ)) * Complex.I ^ (j : ℕ) = 1 := by
    rw [star_pow, ← mul_pow]
    simp [Complex.I_mul_I]
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, phase, one_smul]
  have adj : (pauliOp t)ᴴ = tensorOp (fun i => (pauli1 (t i))ᴴ) := by
    ext a b
    simp [pauliOp, tensorOp]
  have zz : (∏ i, z (t i) (s i)) = 1 ∨ (∏ i, z (t i) (s i)) = -1 := by
    apply sq_eq_one_iff.mp
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_one fun i _ => by unfold z; split <;> norm_num
  rw [adj]
  unfold pauliOp
  rw [tmul, tmul]
  simp_rw [small]
  have e : tensorOp (fun i => z (t i) (s i) • pauli1 (s i)) =
      (∏ i, z (t i) (s i)) • pauliOp s := by
    ext a b
    simp [tensorOp, pauliOp, Complex.real_smul, Finset.prod_mul_distrib]
  rw [e]
  rcases zz with a|a <;> simp [a, pauliOp]
end
end DDT
end

section
open Matrix QThermalClassical QThermalClassical.Supplement HighOrderDD
namespace DDT
noncomputable section
variable {n : ℕ} {HB : Type*} [NormedAddCommGroup HB] [NormedSpace ℂ HB]
lemma mulSB (a b : A n) (X Y : HB →L[ℂ] HB) :
    tensorSB a X * tensorSB b Y = tensorSB (a*b) (X*Y) := by
  ext i j : 1
  simp [tensorSB, Matrix.mul_apply, Finset.sum_smul, smul_smul, mul_comm]

lemma traceSB (a : A n) (X : HB →L[ℂ] HB) :
    trace (tensorSB a X) = trace a • X := by
  simp [trace, tensorSB, Finset.sum_smul]

lemma select (s t : W n) (X : HB →L[ℂ] HB) (g : A n) (hg : g ∈ pauliGroup (Fin n)) :
    trace (sysOp (pauliOp s) * (sysOp gᴴ * tensorSB (pauliOp t) X * sysOp g)) =
    if t = s then (conjSign g (pauliOp s) : ℂ) • ((Fintype.card (Fin n → Bool) : ℂ) • X)
    else 0 := by
  simp only [sysOp, mulSB, one_mul, mul_one, traceSB]
  unfold conjSign
  by_cases e : gᴴ * pauliOp t * g = pauliOp t
  · rw [e]
    by_cases u : t = s
    · subst t
      simp [e, sq]
    · simp [u, orth s t u]
  · rw [(pm g hg t).resolve_left e, mul_neg, trace_neg]
    by_cases u : t = s
    · subst t
      simp [e, sq]
    · simp [u, orth s t u]

abbrev val {G : Subgroup (A n)ˣ} (g : G) : A n := ((g : (A n)ˣ) : A n)
lemma zeroSum (B : W n → (HB →L[ℂ] HB)) (G : Subgroup (A n)ˣ) [Fintype G]
    (hg : ∀ g : G, val g ∈ pauliGroup (Fin n)) (ht : twirl G (interaction B) = 0)
    (s : W n) (hs : Appears B s) : ∑ g : G, conjSign (val g) (pauliOp s) = 0 := by
  classical
  have hcard : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  unfold twirl at ht
  rw [finsum_eq_sum_of_fintype] at ht
  have h := (smul_eq_zero.mp ht).resolve_left (inv_ne_zero hcard)
  have e := congrArg (fun X : SBOp n HB => trace (sysOp (pauliOp s) * X)) h
  simp only [interaction, Finset.mul_sum, Finset.sum_mul, trace_sum, mul_zero, trace_zero] at e
  have pick (g : G) :
      (∑ t ∈ Finset.univ.filter (fun t : W n => t ≠ 0),
        trace (sysOp (pauliOp s) * (sysOp (val g)ᴴ * tensorSB (pauliOp t) (B t) * sysOp (val g)))) =
      (conjSign (val g) (pauliOp s) : ℂ) • ((Fintype.card (Fin n → Bool) : ℂ) • B s) := by
    simp_rw [fun t => select s t (B t) (val g) (hg g)]
    simp [hs.1]
  simp only [val] at pick
  simp_rw [pick] at e
  rw [← Finset.sum_smul] at e
  have nz : (Fintype.card (Fin n → Bool) : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := Fin n → Bool)).ne'
  have z := (smul_eq_zero.mp e).resolve_right (smul_ne_zero nz hs.2)
  exact_mod_cast z
end
end DDT
end
open Matrix QThermalClassical QThermalClassical.Supplement HighOrderDD MeasureTheory DDT

theorem solution {n : ℕ} {HB : Type*} [NormedAddCommGroup HB] [InnerProductSpace ℂ HB]
    [CompleteSpace HB] (H0 : SBOp n HB) (B : PauliWord (Fin n) → (HB →L[ℂ] HB))
    (_hB : ∀ s, IsSelfAdjoint (B s)) (G : Subgroup (Op (Fin n))ˣ)
    (hG : IsDecouplingGroup H0 (interaction B) G) (K : ℕ) (ε : ℝ) (_hε : 0 < ε) (A : G → Set ℝ)
    (hA : IsConsensusSplitting ε (fun (j : Fin K) (τ : ℝ) => τ ^ (j : ℕ)) A)
    (y : PauliWord (Fin n) → ℝ → ℝ)
    (hy : ∀ s, ∀ g : G, ∀ τ ∈ A g,
      y s τ = conjSign (((g : G) : (Op (Fin n))ˣ) : Op (Fin n)) (pauliOp s)) :
    ∀ s : PauliWord (Fin n), Appears B s → ∀ m < K, |moment (y s) m| ≤ ε / (m + 1) := by
  classical
  let _ : Finite G := hG.1
  let _ : Fintype G := Fintype.ofFinite G
  intro s hs m hm
  let w := fun g : G => conjSign (DDT.val g) (pauliOp s)
  have hw : ∑ g, w g = 0 := zeroSum B G (fun g => hG.2.1 g.val g.property) hG.2.2.2 s hs
  obtain ⟨ma,da,ua,ba⟩ := hA
  let p := fun t : ℝ => t^m
  let v := ∫ t in (0:ℝ)..1, p t
  let u := fun g => ∫ t in A g, p t
  have sub (g : G) : A g ⊆ Set.Icc 0 1 := ua ▸ Set.subset_iUnion A g
  have eq (g : G) : Set.EqOn (fun t => y s t * t^m) (fun t => w g * p t) (A g) :=
    fun t ht => congrArg (· * t^m) (hy s g t ht)
  have hi (g : G) : IntegrableOn (fun t => y s t * t^m) (A g) := by
    apply IntegrableOn.congr_fun _ (eq g).symm (ma g)
    exact (show Continuous (fun t => w g * p t) by unfold p; fun_prop).integrableOn_Icc.mono_set (sub g)
  have e : moment (y s) m = ∑ g, w g * (u g - v / Nat.card G) := by
    rw [moment,intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
      ← ua,integral_iUnion_fintype ma da hi]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,hw,zero_mul,sub_zero]
    apply Finset.sum_congr rfl
    intro g _
    rw [setIntegral_congr_fun (ma g) (eq g),integral_const_mul]
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _g : G, ε * v / Nat.card G := by
      apply Finset.sum_le_sum
      intro g _
      have one : |w g| = 1 := by unfold w conjSign; split <;> simp
      rw [abs_mul,one,one_mul]
      exact ba ⟨m,hm⟩ g
    _ = _ := by
      have ev : v = 1 / ((m:ℝ)+1) := by simp [v,p,integral_pow]
      have nz : (Nat.card G : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,ev]
      field_simp
