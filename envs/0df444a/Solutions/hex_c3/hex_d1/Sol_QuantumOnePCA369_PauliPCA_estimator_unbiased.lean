-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.estimator_unbiased
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:49:14.424923+00:00
-- url     : https://prove2.me/submissions/31272e88-e425-4282-baaf-85ef5ceb7c2b

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Definitions.hex_00.hex_fb.Def_QuantumOnePCA369_PauliPCA_ProjectedPauli
import Definitions.hex_f2.hex_a7.Def_QuantumOnePCA369_PauliPCA_Protocol
import Definitions.hex_20.hex_0b.Def_QuantumOnePCA369_PauliPCA_SubspaceTomography
import Theorems.hex_03.hex_97.Thm_QuantumOnePCA369_PauliPCA_projected_pauli_correct
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open scoped Matrix ComplexOrder
namespace QuantumOnePCA369.PauliPCA
namespace EST
noncomputable def sitePauli (a b : ZMod 2) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  (if a = 1 ∧ b = 1 then Complex.I else 1) • pauliXZ a b
lemma I_pow_mod (k : ℕ) : Complex.I ^ (k % 4) = Complex.I ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, mul_one]
lemma iPow_add (a b : ZMod 4) : iPow (a + b) = iPow a * iPow b := by
  unfold iPow
  rw [ZMod.val_add, I_pow_mod, pow_add]
lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide
lemma iPow_zero : iPow 0 = 1 := by simp [iPow]
lemma iPow_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 4) :
    iPow (∑ i ∈ s, f i) = ∏ i ∈ s, iPow (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iPow_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, iPow_add, ih]
lemma iPow_bit (a b : ZMod 2) :
    iPow ((a.val * b.val : ZMod 4)) = if a = 1 ∧ b = 1 then Complex.I else 1 := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · rw [iPow, show (((0 : ZMod 2).val : ZMod 4) * ((0 : ZMod 2).val : ZMod 4)).val = 0 from by decide]
    simp
  · rw [iPow, show (((0 : ZMod 2).val : ZMod 4) * ((1 : ZMod 2).val : ZMod 4)).val = 0 from by decide]
    simp
  · rw [iPow, show (((1 : ZMod 2).val : ZMod 4) * ((0 : ZMod 2).val : ZMod 4)).val = 0 from by decide]
    simp
  · rw [iPow, show (((1 : ZMod 2).val : ZMod 4) * ((1 : ZMod 2).val : ZMod 4)).val = 1 from by decide]
    simp
lemma zval1 : (1 : ZMod 2).val = 1 := rfl
lemma ztwo : (2 : ZMod 2) = 0 := rfl
lemma zoneone : (1 : ZMod 2) + 1 = 0 := rfl
lemma zone_ne : (1 : ZMod 2) ≠ 0 := by decide
lemma zzero_ne : (0 : ZMod 2) ≠ 1 := by decide
lemma sum_zmod2 {β : Type*} [AddCommMonoid β] (f : ZMod 2 → β) : ∑ x : ZMod 2, f x = f 0 + f 1 :=
  Fin.sum_univ_two f
lemma tensorQ_smul {n : ℕ} (c : Fin n → ℂ) (M : Fin n → Matrix (ZMod 2) (ZMod 2) ℂ) :
    tensorQ (fun j => c j • M j) = (∏ j, c j) • tensorQ M := by
  ext a b; simp [tensorQ, Finset.prod_mul_distrib]
lemma pauli_eq_tensor {m : ℕ} (x z : Bits m) :
    pauli x z = tensorQ (fun t => sitePauli (x t) (z t)) := by
  unfold pauli sitePauli dot4
  rw [tensorQ_smul, iPow_sum]
  simp only [iPow_bit]
lemma site_complete (d c a b : ZMod 2) :
    ∑ q : ZMod 2 × ZMod 2, sitePauli q.1 q.2 d c * sitePauli q.1 q.2 a b =
      if c = a ∧ d = b then 2 else 0 := by
  rw [Fintype.sum_prod_type, sum_zmod2, sum_zmod2, sum_zmod2]
  rcases zmod2_cases d with rfl | rfl <;> rcases zmod2_cases c with rfl | rfl <;>
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [sitePauli, pauliXZ, pauliX, pauliZ, sgn, Matrix.mul_apply, zval1, ztwo, zoneone,
      zone_ne, zzero_ne] <;> norm_num [Complex.ext_iff]
lemma prod_site_eq {m : ℕ} (c d a b : Bits m) :
    (∏ t, (if c t = a t ∧ d t = b t then (2 : ℂ) else 0)) =
      if c = a ∧ d = b then (2 : ℂ) ^ m else 0 := by
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; simp
  · apply Finset.prod_eq_zero_iff.mpr
    by_contra hc; push Not at hc
    apply h
    refine ⟨funext fun t => ?_, funext fun t => ?_⟩
    · have := hc t (Finset.mem_univ _); split_ifs at this with h' <;> simp_all
    · have := hc t (Finset.mem_univ _); split_ifs at this with h' <;> simp_all
lemma sum_xz_eq {m : ℕ} (F : Bits m → Bits m → ℂ) :
    ∑ x, ∑ z, F x z = ∑ f : Fin m → ZMod 2 × ZMod 2, F (fun t => (f t).1) (fun t => (f t).2) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => ZMod 2)
    (fun _ => ZMod 2)).symm _ _ (fun _ => rfl))
theorem pauli_complete {m : ℕ} (B : Matrix (Bits m) (Bits m) ℂ) :
    ∑ x, ∑ z, (B * pauli x z).trace • pauli x z = ((2 : ℂ) ^ m) • B := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pauli_eq_tensor, Matrix.trace,
    Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
  have key : ∀ c d : Bits m, ∑ x : Bits m, ∑ z : Bits m,
      B c d * tensorQ (fun t => sitePauli (x t) (z t)) d c *
        tensorQ (fun t => sitePauli (x t) (z t)) a b =
      B c d * (if c = a ∧ d = b then (2 : ℂ) ^ m else 0) := by
    intro c d
    rw [sum_xz_eq]
    simp only [tensorQ, mul_assoc, ← Finset.mul_sum]
    congr 1
    rw [← prod_site_eq]
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun t (q : ZMod 2 × ZMod 2) =>
      sitePauli q.1 q.2 (d t) (c t) * sitePauli q.1 q.2 (a t) (b t))]
    simp only [site_complete]
  calc _ = ∑ p : Bits m × Bits m, ∑ q : Bits m × Bits m,
        B q.1 q.2 * tensorQ (fun t => sitePauli (p.1 t) (p.2 t)) q.2 q.1 *
          tensorQ (fun t => sitePauli (p.1 t) (p.2 t)) a b := by
          simp only [Fintype.sum_prod_type]
    _ = ∑ q : Bits m × Bits m, ∑ p : Bits m × Bits m,
        B q.1 q.2 * tensorQ (fun t => sitePauli (p.1 t) (p.2 t)) q.2 q.1 *
          tensorQ (fun t => sitePauli (p.1 t) (p.2 t)) a b := Finset.sum_comm
    _ = ∑ q : Bits m × Bits m, B q.1 q.2 * (if q.1 = a ∧ q.2 = b then (2 : ℂ) ^ m else 0) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← key, Fintype.sum_prod_type]
    _ = 2 ^ m * B a b := by
          rw [Fintype.sum_eq_single (a, b)]
          · simp [mul_comm]
          · intro q hq
            have : ¬ (q.1 = a ∧ q.2 = b) := fun h => hq (Prod.ext h.1 h.2)
            simp [this]
lemma tensorQ_conjTranspose {n : ℕ} (M : Fin n → Matrix (ZMod 2) (ZMod 2) ℂ) :
    (tensorQ M)ᴴ = tensorQ (fun j => (M j)ᴴ) := by
  ext a b
  simp [tensorQ, Matrix.conjTranspose_apply, star_prod]
lemma obs_herm (b : PauliBasis) : b.obsᴴ = b.obs := by
  cases b <;> ext u v <;>
    rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
    simp [PauliBasis.obs, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply, sgn, zval1,
      zoneone, zone_ne, zzero_ne]
lemma sgn_star (y : ZMod 2) : star (sgn y) = sgn y := by
  rcases zmod2_cases y with rfl | rfl <;> simp [sgn, zval1]
lemma proj_herm (b : PauliBasis) (y : ZMod 2) : (b.proj y)ᴴ = b.proj y := by
  unfold PauliBasis.proj
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    obs_herm, Matrix.conjTranspose_one, sgn_star]
  simp
lemma born_cast {n : ℕ} {ρ : Matrix (Bits n) (Bits n) ℂ} (hρ : ρ.IsHermitian)
    (θ : PauliSetting n) (y : Bits n) :
    ((bornProb ρ θ y : ℝ) : ℂ) = (ρ * tensorQ (fun j => (θ j).proj (y j))).trace := by
  unfold bornProb
  apply Complex.conj_eq_iff_re.mp
  change star _ = _
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, tensorQ_conjTranspose, hρ.eq]
  simp only [proj_herm]
  exact Matrix.trace_mul_comm _ _
lemma tensor_sum {n : ℕ} (θ : PauliSetting n) (h : Fin n → ZMod 2 → ℂ) :
    ∑ y : Bits n, (∏ i, h i (y i)) • tensorQ (fun i => (θ i).proj (y i)) =
      tensorQ (fun i => ∑ β, h i β • (θ i).proj β) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tensorQ]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.prod_mul_distrib]
lemma zproj_apply (s u v : ZMod 2) :
    PauliBasis.Z.proj s u v = if u = s ∧ v = s then 1 else 0 := by
  rcases zmod2_cases s with rfl | rfl <;> rcases zmod2_cases u with rfl | rfl <;>
    rcases zmod2_cases v with rfl | rfl <;>
    simp [PauliBasis.proj, PauliBasis.obs, pauliZ, sgn, zval1, zone_ne, zzero_ne] <;> norm_num
lemma site_sum (a b : ZMod 2) :
    ∑ β, (if a = 0 ∧ b = 0 then 1 else sgn β) • (siteBasis a b).proj β = sitePauli a b := by
  rw [sum_zmod2]
  ext u v
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
    simp [siteBasis, PauliBasis.proj, PauliBasis.obs, sitePauli, pauliXZ, pauliX, pauliY, pauliZ,
      sgn, zval1, zoneone, zone_ne, zzero_ne, Matrix.mul_apply, sum_zmod2] <;> ring_nf <;>
    simp [Complex.ext_iff] <;> norm_num
lemma prefixBits_eq {ℓ m : ℕ} (y : Bits (ℓ + m)) :
    prefixBits ℓ y = fun i => y (Fin.castAdd m i) := by
  funext i; simp only [prefixBits, dif_pos (show i.val < ℓ + m by omega)]; rfl
lemma suffixBits_eq {ℓ m : ℕ} (y : Bits (ℓ + m)) :
    suffixBits ℓ m y = fun t => y (Fin.natAdd ℓ t) := by
  funext t; simp only [suffixBits, dif_pos (show ℓ + t.val < ℓ + m by omega)]; rfl
lemma joinBits_eq {ℓ m : ℕ} (s : Bits ℓ) (y : Bits m) :
    joinBits (ℓ + m) s y = Fin.append s y := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun t => ?_) i
  · simp [joinBits, Fin.append_left]
  · simp only [joinBits, Fin.append_right, Fin.val_natAdd]
    rw [dif_neg (by omega), dif_pos (by omega)]
    congr 1; ext; simp
noncomputable def hW {ℓ m : ℕ} (s : Bits ℓ) (x z : Bits m) : Fin (ℓ + m) → ZMod 2 → ℂ :=
  Fin.addCases (fun i β => if β = s i then 1 else 0)
    (fun t β => if x t = 0 ∧ z t = 0 then 1 else sgn β)
lemma g_eq {ℓ m : ℕ} (s : Bits ℓ) (x z : Bits m) (y : Bits (ℓ + m)) :
    (if prefixBits ℓ y = s then (1 : ℂ) else 0) * pauliOutcome ℓ m x z y =
      ∏ i, hW s x z i (y i) := by
  rw [Fin.prod_univ_add]
  simp only [hW, Fin.addCases_left, Fin.addCases_right, pauliOutcome, suffixBits_eq,
    prefixBits_eq]
  congr 1
  rw [Fintype.prod_boole]
  simp only [funext_iff]
  congr 1
lemma setting_left {ℓ m : ℕ} (x z : Bits m) (i : Fin ℓ) :
    alg3Setting (ℓ + m) ℓ m x z (Fin.castAdd m i) = PauliBasis.Z := by
  simp [alg3Setting]
lemma setting_right {ℓ m : ℕ} (x z : Bits m) (t : Fin m) :
    alg3Setting (ℓ + m) ℓ m x z (Fin.natAdd ℓ t) = siteBasis (x t) (z t) := by
  simp only [alg3Setting, Fin.val_natAdd]
  rw [if_neg (by omega), dif_pos (by omega)]
  congr <;> omega
theorem born_alg3 {ℓ m : ℕ} {ρ : Matrix (Bits (ℓ + m)) (Bits (ℓ + m)) ℂ} (hρ : ρ.IsHermitian)
    (s : Bits ℓ) (x z : Bits m) :
    ∑ y, ((bornProb ρ (alg3Setting (ℓ + m) ℓ m x z) y : ℝ) : ℂ) *
        ((if prefixBits ℓ y = s then (1 : ℂ) else 0) * pauliOutcome ℓ m x z y) =
      (prefixBlock ℓ m ρ s * pauli x z).trace := by
  simp only [born_cast hρ, g_eq]
  have h1 : ∀ y : Bits (ℓ + m), (ρ * tensorQ (fun j => (alg3Setting (ℓ + m) ℓ m x z j).proj (y j))).trace *
      ∏ i, hW s x z i (y i) =
      (ρ * ((∏ i, hW s x z i (y i)) • tensorQ (fun j => (alg3Setting (ℓ + m) ℓ m x z j).proj (y j)))).trace := by
    intro y; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm]
  simp only [h1]
  rw [← Matrix.trace_sum, ← Matrix.mul_sum, tensor_sum, pauli_eq_tensor]
  have hsum : ∀ F : Bits (ℓ + m) → ℂ, ∑ a, F a = ∑ p : Bits ℓ, ∑ q : Bits m, F (Fin.append p q) := by
    intro F
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv (Fin.appendEquiv ℓ m) _ _ (fun _ => rfl)).symm
  have hent : ∀ (p p' : Bits ℓ) (q q' : Bits m),
      tensorQ (fun i => ∑ β, hW s x z i β • (alg3Setting (ℓ + m) ℓ m x z i).proj β)
        (Fin.append p' q') (Fin.append p q) =
      (if p' = s ∧ p = s then 1 else 0) * tensorQ (fun t => sitePauli (x t) (z t)) q' q := by
    intro p p' q q'
    unfold tensorQ
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right, setting_left, setting_right, hW,
      Fin.addCases_left, Fin.addCases_right, site_sum]
    simp only [ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, zproj_apply]
    congr 1
    rw [Fintype.prod_boole]
    simp only [funext_iff, ← forall_and]
    congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, prefixBlock, joinBits_eq]
  rw [hsum]
  simp only [hsum, hent]
  rw [Fintype.sum_eq_single s]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [Fintype.sum_eq_single s]
    · simp
    · intro p' hp'; simp [hp']
  · intro p hp; simp [hp]
lemma tensorQ_one {n : ℕ} : tensorQ (fun _ : Fin n => (1 : Matrix (ZMod 2) (ZMod 2) ℂ)) = 1 := by
  ext a b
  simp only [tensorQ, Matrix.one_apply]
  rw [Fintype.prod_boole]
  simp only [funext_iff]
  congr 1
lemma proj_sum (b : PauliBasis) : ∑ β, b.proj β = 1 := by
  rw [sum_zmod2]
  simp only [PauliBasis.proj, sgn, ZMod.val_zero, zval1, pow_zero, pow_one, one_smul, neg_smul]
  rw [← smul_add]
  ext u v; simp [Matrix.add_apply, Matrix.smul_apply]; ring
theorem born_sum_one {n : ℕ} {ρ : Matrix (Bits n) (Bits n) ℂ} (hρ : IsDensity ρ)
    (θ : PauliSetting n) : ∑ y, ((bornProb ρ θ y : ℝ) : ℂ) = 1 := by
  simp only [born_cast hρ.1.isHermitian]
  rw [← Matrix.trace_sum, ← Matrix.mul_sum]
  have := tensor_sum θ (fun _ _ => 1)
  simp only [Finset.prod_const_one, one_smul] at this
  rw [this]
  simp only [proj_sum, tensorQ_one, Matrix.mul_one, hρ.2]
theorem marg_scalar {C B : Type*} [Fintype C] [DecidableEq C] [Fintype B]
    (w : C → B → ℂ) (hw : ∀ c, ∑ b, w c b = 1) (c₀ : C) (g : B → ℂ) :
    ∑ y : C → B, (∏ c, w c (y c)) * g (y c₀) = ∑ b, w c₀ b * g b := by
  have h1 : ∀ y : C → B, (∏ c, w c (y c)) * g (y c₀) =
      ∏ c, (w c (y c) * if c = c₀ then g (y c) else 1) := by
    intro y; rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']; simp
  simp only [h1]
  rw [← Fintype.prod_sum (fun c b => w c b * if c = c₀ then g b else 1)]
  have h2 : ∀ c, ∑ b, (w c b * if c = c₀ then g b else 1) =
      if c = c₀ then ∑ b, w c₀ b * g b else 1 := by
    intro c; split_ifs with h
    · subst h; rfl
    · simp [hw]
  simp only [h2, Finset.prod_ite_eq', Finset.mem_univ, if_true]
theorem marg {C B V : Type*} [Fintype C] [DecidableEq C] [Fintype B] [DecidableEq B]
    [AddCommMonoid V] [Module ℂ V]
    (w : C → B → ℂ) (hw : ∀ c, ∑ b, w c b = 1) (c₀ : C) (g : B → V) :
    ∑ y : C → B, (∏ c, w c (y c)) • g (y c₀) = ∑ b, w c₀ b • g b := by
  have h1 : ∀ y : C → B, g (y c₀) = ∑ b, (if y c₀ = b then (1 : ℂ) else 0) • g b := by
    intro y; simp [ite_smul, Finset.sum_ite_eq]
  simp only [h1, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_smul, marg_scalar w hw c₀ (fun b' => if b' = b then (1 : ℂ) else 0)]
  simp
lemma sum_shift {m : ℕ} {V : Type*} [AddCommMonoid V] (v : Bits m) (H : Bits m → V) :
    ∑ c, H (v + c) = ∑ z, H z :=
  Fintype.sum_equiv (Equiv.addLeft v) _ _ (fun _ => rfl)
theorem unbiased_core {ℓ m k₀ R : ℕ} (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ)
    (ρ : Matrix (Bits (ℓ + m)) (Bits (ℓ + m)) ℂ) (hρ : IsDensity ρ) (r : Fin R) (j s : Bits ℓ) :
    ∑ rnd : Fin R → SymF2 m × Bits m, ∑ out : Fin R × Bits m × Bits ℓ → Bits (ℓ + m),
      ((((Fintype.card (Fin R → SymF2 m × Bits m) : ℝ)⁻¹ *
          ∏ c, bornProb ρ (alg3Setting (ℓ + m) ℓ m c.2.1
            ((rnd c.1).1.1.mulVec c.2.1 + (rnd c.1).2)) (out c) : ℝ) : ℂ) •
        ∑ x : Bits m,
            ((if prefixBits ℓ (out (r, x, j)) = s then (1 : ℂ) else 0) *
                pauliOutcome ℓ m x ((rnd r).1.1.mulVec x + (rnd r).2) (out (r, x, j))) •
              ((U s).conjTranspose * pauli x ((rnd r).1.1.mulVec x + (rnd r).2) * U s)) =
      (U s).conjTranspose * prefixBlock ℓ m ρ s * U s := by
  classical
  set S := SymF2 m × Bits m
  have step1 : ∀ rnd : Fin R → S,
      ∑ out : Fin R × Bits m × Bits ℓ → Bits (ℓ + m),
        ((((Fintype.card (Fin R → S) : ℝ)⁻¹ *
          ∏ c, bornProb ρ (alg3Setting (ℓ + m) ℓ m c.2.1
            ((rnd c.1).1.1.mulVec c.2.1 + (rnd c.1).2)) (out c) : ℝ) : ℂ) •
        ∑ x : Bits m,
            ((if prefixBits ℓ (out (r, x, j)) = s then (1 : ℂ) else 0) *
                pauliOutcome ℓ m x ((rnd r).1.1.mulVec x + (rnd r).2) (out (r, x, j))) •
              ((U s).conjTranspose * pauli x ((rnd r).1.1.mulVec x + (rnd r).2) * U s)) =
      ((Fintype.card (Fin R → S) : ℂ)⁻¹) • ∑ x : Bits m,
        (prefixBlock ℓ m ρ s * pauli x ((rnd r).1.1.mulVec x + (rnd r).2)).trace •
          ((U s).conjTranspose * pauli x ((rnd r).1.1.mulVec x + (rnd r).2) * U s) := by
    intro rnd
    rw [Finset.smul_sum]
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_prod, mul_assoc]
    rw [← Finset.mul_sum]
    congr 1
    have hm := marg_scalar (C := Fin R × Bits m × Bits ℓ) (B := Bits (ℓ + m))
      (fun c b => ((bornProb ρ (alg3Setting (ℓ + m) ℓ m c.2.1
            ((rnd c.1).1.1.mulVec c.2.1 + (rnd c.1).2)) b : ℝ) : ℂ))
      (fun c => born_sum_one hρ _) (r, x, j)
      (fun b => (if prefixBits ℓ b = s then (1 : ℂ) else 0) *
        pauliOutcome ℓ m x ((rnd r).1.1.mulVec x + (rnd r).2) b)
    beta_reduce at hm
    refine hm.trans ?_
    exact born_alg3 hρ.1.isHermitian s x _
  rw [Finset.sum_congr rfl fun rnd _ => step1 rnd]
  set G : S → Matrix (Fin k₀) (Fin k₀) ℂ := fun b => ∑ x : Bits m,
        (prefixBlock ℓ m ρ s * pauli x (b.1.1.mulVec x + b.2)).trace •
          ((U s).conjTranspose * pauli x (b.1.1.mulVec x + b.2) * U s) with hG
  have hS : (Fintype.card S : ℂ) ≠ 0 := by
    have : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨(⟨0, by simp [Matrix.IsSymm]⟩, 0)⟩
    exact_mod_cast this.ne'
  have hcard : ∀ rnd : Fin R → S, ((Fintype.card (Fin R → S) : ℂ)⁻¹) • G (rnd r) =
      (∏ c : Fin R, (fun (_ : Fin R) (_ : S) => (Fintype.card S : ℂ)⁻¹) c (rnd c)) • G (rnd r) := by
    intro rnd
    congr 1
    simp only [Fintype.card_fun, Fintype.card_fin, Finset.prod_const, Finset.card_univ,
      Nat.cast_pow, inv_pow]
  rw [Finset.sum_congr rfl fun rnd _ => hcard rnd]
  rw [marg (fun (_ : Fin R) (_ : S) => (Fintype.card S : ℂ)⁻¹) (fun _ => by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp) r G]
  rw [← Finset.smul_sum, Fintype.sum_prod_type]
  have hA : ∀ A : SymF2 m, ∑ c : Bits m, G (A, c) =
      (U s).conjTranspose * (((2 : ℂ) ^ m) • prefixBlock ℓ m ρ s) * U s := by
    intro A
    simp only [hG]
    rw [Finset.sum_comm]
    rw [← pauli_complete]
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact sum_shift (A.1.mulVec x) (fun z => (prefixBlock ℓ m ρ s * pauli x z).trace •
      ((U s).conjTranspose * pauli x z * U s))
  simp only [hA, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have : (Fintype.card S : ℂ)⁻¹ * ((Fintype.card (SymF2 m) : ℂ) * 2 ^ m) = 1 := by
    rw [inv_mul_eq_one₀ hS]
    simp [S, Fintype.card_prod, Fintype.card_fun]
  rw [← mul_assoc] at this
  rw [this, one_smul]
end EST
end QuantumOnePCA369.PauliPCA
open QuantumOnePCA369.PauliPCA in
theorem solution (ch : SpectralChooser) (n ℓ m k₀ k M : ℕ) (p δ : ℝ)
    (U : Bits ℓ → Matrix (Bits m) (Fin k₀) ℂ) (ρ : Matrix (Bits n) (Bits n) ℂ)
    (hn : ℓ + m = n) (hρ : IsDensity ρ) (r : Fin (alg3R ℓ k M p)) (j s : Bits ℓ) :
    (alg3Protocol ch n ℓ m k₀ k M p δ U).expect ρ
        (fun (rnd : Fin (alg3R ℓ k M p) → SymF2 m × Bits m)
            (out : Fin (alg3R ℓ k M p) × Bits m × Bits ℓ → Bits n) =>
          ∑ x : Bits m,
            ((if prefixBits ℓ (out (r, x, j)) = s then (1 : ℂ) else 0) *
                pauliOutcome ℓ m x ((rnd r).1.1.mulVec x + (rnd r).2) (out (r, x, j))) •
              (alg2 ℓ m k₀ (alg3R ℓ k M p) (fun r' => (rnd r').1) (fun r' => (rnd r').2) U).val
                r s x) =
      (U s).conjTranspose * prefixBlock ℓ m ρ s * U s := by
  subst hn
  simp only [PauliProtocol.expect, PauliProtocol.weight, projected_pauli_correct]
  exact EST.unbiased_core U ρ hρ r j s
