-- Prove2me | solution 1 for CliffordCert.Optimal.universal_clifford_compression
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:59:17.73219+00:00
-- url     : https://prove2.me/submissions/a049b063-e7bd-4c00-a9b9-b9e64fc48cb6

import Theorems.hex_1b.hex_19.Thm_CliffordCert_Optimal_UB_good_cover_exists
import Theorems.hex_25.hex_63.Thm_CliffordCert_Optimal_clifford_realization
import Theorems.hex_1e.hex_ee.Thm_CliffordCert_Optimal_pauli_coordinates
import Theorems.hex_1b.hex_19.Thm_CliffordCert_Optimal_UB_good_cover_exists
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix ComplexOrder
open CliffordCert.Optimal
attribute [local instance] Classical.propDecidable Classical.decEq
namespace UCAux
variable {n q : ℕ} (hqn : q ≤ n)
def firstB (x : Bits n) : Bits q := fun j => x ⟨j.val, by omega⟩
def lastB (x : Bits n) : Bits (n - q) := fun j => x ⟨q + j.val, by omega⟩
lemma firstB_join (u : Bits q) (y : Bits (n - q)) : firstB hqn (joinBits hqn u y) = u := by
  funext j; simp [firstB, joinBits, j.isLt]
lemma lastB_join (u : Bits q) (y : Bits (n - q)) : lastB hqn (joinBits hqn u y) = y := by
  funext j; simp only [lastB, joinBits]
  rw [dif_neg (by omega)]; congr 1; ext; simp
lemma join_first_last (x : Bits n) : joinBits hqn (firstB hqn x) (lastB hqn x) = x := by
  funext j; simp only [joinBits, firstB, lastB]
  split_ifs with h
  · rfl
  · congr 1; ext; simp; omega
def joinEquiv : Bits q × Bits (n - q) ≃ Bits n where
  toFun p := joinBits hqn p.1 p.2
  invFun x := (firstB hqn x, lastB hqn x)
  left_inv p := by simp [firstB_join, lastB_join]
  right_inv x := join_first_last hqn x
lemma join_inj {u v : Bits q} {y y' : Bits (n - q)} :
    joinBits hqn u y = joinBits hqn v y' ↔ u = v ∧ y = y' := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [← firstB_join hqn u y, h, firstB_join]
    · rw [← lastB_join hqn u y, h, lastB_join]
  · rintro ⟨rfl, rfl⟩; rfl
def ptr (Y : Mat (Bits n)) : Mat (Bits q) :=
  fun u v => ∑ y : Bits (n - q), Y (joinBits hqn u y) (joinBits hqn v y)
lemma sum_join {M : Type} [AddCommMonoid M] (f : Bits n → M) :
    ∑ x, f x = ∑ u : Bits q, ∑ y : Bits (n - q), f (joinBits hqn u y) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (joinEquiv hqn) _ _ (fun p => rfl)).symm
lemma compression_eq (C X : Mat (Bits n)) :
    compression hqn C X = ptr hqn (C * X * Cᴴ) := by
  ext u v
  change (∑ a, ∑ b, (∑ y, C (joinBits hqn u y) a * star (C (joinBits hqn v y) b)) * X a b) = _
  simp only [ptr, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  calc _ = ∑ a, ∑ y, ∑ b, C (joinBits hqn u y) a * star (C (joinBits hqn v y) b) * X a b :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ y, ∑ a, ∑ b, C (joinBits hqn u y) a * star (C (joinBits hqn v y) b) * X a b :=
        Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ring))
lemma rl_join (A : Mat (Bits q)) (u v : Bits q) (y y' : Bits (n - q)) :
    retainedLift hqn A (joinBits hqn u y) (joinBits hqn v y') = A u v * if y = y' then 1 else 0 := by
  change A (firstB hqn (joinBits hqn u y)) (firstB hqn (joinBits hqn v y')) *
    (if lastB hqn (joinBits hqn u y) = lastB hqn (joinBits hqn v y') then 1 else 0) = _
  rw [firstB_join, firstB_join, lastB_join, lastB_join]
lemma ptr_retainedLift (A : Mat (Bits q)) :
    ptr hqn (retainedLift hqn A) = ((2 : ℂ) ^ (n - q)) • A := by
  ext u v
  simp only [ptr, rl_join, if_true, mul_one, Matrix.smul_apply, smul_eq_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring
lemma trace_ptr_mul (Y : Mat (Bits n)) (A : Mat (Bits q)) :
    Matrix.trace (ptr hqn Y * A) = Matrix.trace (Y * retainedLift hqn A) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ptr]
  rw [sum_join hqn]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  have key : ∀ y : Bits (n - q), ∑ j : Bits n, Y (joinBits hqn u y) j *
      retainedLift hqn A j (joinBits hqn u y)
      = ∑ v : Bits q, Y (joinBits hqn u y) (joinBits hqn v y) * A v u := by
    intro y
    rw [sum_join hqn]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.sum_eq_single y]
    · rw [rl_join, if_pos rfl, mul_one]
    · intro y' _ hy'
      rw [rl_join, if_neg hy', mul_zero, mul_zero]
    · simp
  rw [Finset.sum_congr rfl (fun y _ => key y), Finset.sum_comm]
  exact Finset.sum_congr rfl (fun v _ => by rw [Finset.sum_mul])
lemma ptr_conjTranspose (Y : Mat (Bits n)) : (ptr hqn Y)ᴴ = ptr hqn Yᴴ := by
  ext u v; simp [ptr, Matrix.conjTranspose_apply, star_sum]
lemma compression_tp (C : Mat (Bits n)) (hC : Cᴴ * C = 1) (X : Mat (Bits n)) :
    Matrix.trace (compression hqn C X) = Matrix.trace X := by
  rw [compression_eq]
  have : Matrix.trace (ptr hqn (C * X * Cᴴ)) = Matrix.trace (C * X * Cᴴ) := by
    simp only [Matrix.trace, Matrix.diag, ptr]
    rw [sum_join hqn (fun x => (C * X * Cᴴ) x x)]
  rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hC, Matrix.one_mul]
lemma compression_cp (C : Mat (Bits n)) :
    QAlgorithms.Entanglement.IsCompletelyPositive (compression hqn C) := by
  intro r X hX
  let M : Bits (n - q) → Matrix (Fin r × Bits q) (Fin r × Bits n) ℂ :=
    fun y => Matrix.of fun p p' => if p.1 = p'.1 then C (joinBits hqn p.2 y) p'.2 else 0
  have hEq : QAlgorithms.idTensorSuperop (⇑(compression hqn C)) X =
      ∑ y, M y * X * (M y)ᴴ := by
    ext ⟨p1, u⟩ ⟨p2, v⟩
    rw [Matrix.sum_apply]
    simp only [QAlgorithms.idTensorSuperop, Matrix.of_apply, compression_eq, ptr]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, M, Matrix.of_apply,
      Fintype.sum_prod_type, ite_mul, zero_mul, apply_ite star, star_zero, mul_ite, mul_zero,
      Finset.sum_mul]
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp [Finset.sum_ite_irrel, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mul_sum, Finset.sum_mul]
  rw [hEq]
  exact Matrix.posSemidef_sum _ (fun y _ => hX.mul_mul_conjTranspose_same (M y))
lemma compression_channel (C : Mat (Bits n)) (hC : Cᴴ * C = 1) :
    WildeQIT.EntBreaking.IsQuantumChannel (compression hqn C) :=
  ⟨compression_cp hqn C, compression_tp hqn C hC⟩
lemma compression_mm (C : Mat (Bits n)) (hC : C * Cᴴ = 1) :
    compression hqn C (maximallyMixed n) = maximallyMixed q := by
  rw [compression_eq]
  unfold maximallyMixed
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hC]
  ext u v
  simp only [ptr, Matrix.smul_apply, Matrix.one_apply, join_inj, smul_eq_mul]
  rw [← Finset.mul_sum]
  by_cases h : u = v
  · subst h
    simp only [true_and, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    have : (2 : ℂ) ^ n = 2 ^ q * 2 ^ (n - q) := by rw [← pow_add]; congr 1; omega
    rw [this, mul_inv]; push_cast
    field_simp
  · simp [h]
lemma trace_mul_zero_all {m : ℕ} (hm : 1 ≤ m) (X : Mat (Bits m))
    (h : ∀ w : Label m, Matrix.trace (X * pauli w) = 0) : X = 0 := by
  have hH : ∀ H : Mat (Bits m), H.IsHermitian → Matrix.trace (X * H) = 0 := by
    intro H hH
    obtain ⟨t, ht, -⟩ := (pauli_coordinates m hm).2.2.2.2.1 H hH
    rw [ht, Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_eq_zero (fun w _ => ?_)
    rw [Matrix.mul_smul, Matrix.trace_smul, h w, smul_zero]
  have hA : ∀ A : Mat (Bits m), Matrix.trace (X * A) = 0 := by
    intro A
    have e : A = ((1 / 2 : ℂ) • (A + Aᴴ)) + Complex.I • ((-Complex.I / 2) • (A - Aᴴ)) := by
      ext a b
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring_nf; rw [Complex.I_sq]; ring
    have h1 : ((1 / 2 : ℂ) • (A + Aᴴ)).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
        add_comm]
      congr 1; simp
    have h2 : ((-Complex.I / 2) • (A - Aᴴ)).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
      ext a b
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      simp [Complex.conj_I]; ring
    rw [e, Matrix.mul_add, Matrix.trace_add, hH _ h1, Matrix.mul_smul, Matrix.trace_smul,
      hH _ h2, smul_zero, add_zero]
  ext a b
  have := hA (Matrix.single b a 1)
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply] at this
  rw [Finset.sum_eq_single a (fun i _ hi => Finset.sum_eq_zero (fun j _ => by
      rw [if_neg (fun h => hi h.2.symm), mul_zero])) (by simp), Finset.sum_eq_single b
      (fun j _ hj => by rw [if_neg (fun h => hj h.1.symm), mul_zero]) (by simp),
      if_pos ⟨rfl, rfl⟩, mul_one] at this
  simpa using this
section Real
variable (hq : 1 ≤ q) (hn : 1 ≤ n)
variable (C : Mat (Bits n)) (hC1 : Cᴴ * C = 1) (S : Submodule F₂ (Label n))
  (hret : ∀ v ∈ S, ActsOnlyOnRetained hqn (C * pauli v * Cᴴ))
  (hsurj : ∀ w : Label q, ∃ v ∈ S, ∃ sign : ℝ, (sign = 1 ∨ sign = -1) ∧
        C * pauli v * Cᴴ = (sign : ℂ) • retainedLift hqn (pauli w))
include hC1
lemma trace_conj (A B : Mat (Bits n)) :
    Matrix.trace (C * A * Cᴴ * (C * B * Cᴴ)) = Matrix.trace (A * B) := by
  have : C * A * Cᴴ * (C * B * Cᴴ) = C * (A * B) * Cᴴ := by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Cᴴ C, hC1, Matrix.one_mul]
  rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hC1, Matrix.one_mul]
include hq hn hsurj in
lemma phi_nonret (v : Label n) (hv : v ∉ S) : compression hqn C (pauli v) = 0 := by
  apply trace_mul_zero_all hq
  intro w
  obtain ⟨v', hv', s, hs, hE⟩ := hsurj w
  have hrl : retainedLift hqn (pauli w) = (s : ℂ) • (C * pauli v' * Cᴴ) := by
    rw [hE, smul_smul]
    rcases hs with rfl | rfl <;> norm_num
  rw [compression_eq, trace_ptr_mul, hrl, Matrix.mul_smul, Matrix.trace_smul, trace_conj C hC1,
    (pauli_coordinates n hn).2.2.1 v v', if_neg (by rintro rfl; exact hv hv'), smul_zero]
include hret in
lemma phi_ret_trace (v v' : Label n) (hv : v ∈ S) (hv' : v' ∈ S) :
    Matrix.trace (compression hqn C (pauli v) * compression hqn C (pauli v')) =
      (2 : ℂ) ^ (n - q) * Matrix.trace (pauli v * pauli v') := by
  obtain ⟨R, hR⟩ := hret v hv
  obtain ⟨R', hR'⟩ := hret v' hv'
  have h1 : Matrix.trace (retainedLift hqn R * retainedLift hqn R') =
      (2 : ℂ) ^ (n - q) * Matrix.trace (R * R') := by
    rw [← trace_ptr_mul, ptr_retainedLift, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have h2 := trace_conj C hC1 (pauli v) (pauli v')
  rw [hR, hR', h1] at h2
  rw [compression_eq, compression_eq, hR, hR', ptr_retainedLift, ptr_retainedLift,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul, ← h2]
include hq hn hret hsurj in
lemma G_formula (v v' : Label n) :
    Matrix.trace (compression hqn C (pauli v) * compression hqn C (pauli v')) =
      if v ∈ S ∧ v = v' then (2 : ℂ) ^ (n - q) * (2 : ℂ) ^ n else 0 := by
  by_cases hv : v ∈ S
  · by_cases hv' : v' ∈ S
    · rw [phi_ret_trace hqn C hC1 S hret v v' hv hv', (pauli_coordinates n hn).2.2.1 v v']
      by_cases e : v = v'
      · subst e; simp [hv]
      · simp [e]
    · rw [phi_nonret hqn hq hn C hC1 S hsurj v' hv', Matrix.mul_zero, Matrix.trace_zero, if_neg]
      rintro ⟨-, rfl⟩; exact hv' hv
  · rw [phi_nonret hqn hq hn C hC1 S hsurj v hv, Matrix.zero_mul, Matrix.trace_zero, if_neg]
    rintro ⟨h, -⟩; exact hv h
include hq hn hret hsurj in
lemma hsSq_phi (T : Mat (Bits n)) (hTh : T.IsHermitian) (t : Label n → ℝ)
    (hT : T = ∑ v : Label n with v ≠ 0,
          ((t v / Real.sqrt ((2 : ℝ)^n) : ℝ) : ℂ) • pauli v) :
    hsSq (compression hqn C T) =
      (2 : ℝ) ^ (n - q) * ∑ v : Label n with v ≠ 0, (if v ∈ S then t v ^ 2 else 0) := by
  have hherm : (compression hqn C T)ᴴ = compression hqn C T := by
    rw [compression_eq, ptr_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hTh.eq, Matrix.mul_assoc]
  unfold hsSq
  rw [hherm]
  have hexp : compression hqn C T = ∑ v : Label n with v ≠ 0,
      ((t v / Real.sqrt ((2 : ℝ)^n) : ℝ) : ℂ) • compression hqn C (pauli v) := by
    rw [hT, map_sum]; simp only [map_smul]
  rw [hexp, Finset.sum_mul, Matrix.trace_sum]
  simp only [Finset.mul_sum, Matrix.trace_sum, smul_mul_smul_comm, Matrix.trace_smul,
    G_formula hqn hq hn C hC1 S hret hsurj, smul_eq_mul]
  have hsq : (Real.sqrt ((2 : ℝ) ^ n)) ^ 2 = (2 : ℝ) ^ n := Real.sq_sqrt (by positivity)
  have hpos : 0 < Real.sqrt ((2 : ℝ) ^ n) := Real.sqrt_pos.mpr (by positivity)
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [Finset.sum_eq_single v]
  · by_cases hvS : v ∈ S
    · simp only [hvS, true_and, if_true]
      have : ((t v / Real.sqrt ((2 : ℝ)^n) : ℝ) : ℂ) * ((t v / Real.sqrt ((2 : ℝ)^n) : ℝ) : ℂ) *
          ((2 : ℂ) ^ (n - q) * (2 : ℂ) ^ n) = (((2 : ℝ) ^ (n - q) * t v ^ 2 : ℝ) : ℂ) := by
        push_cast
        have hc : ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) ^ 2 = (2 : ℂ) ^ n := by
          rw [← Complex.ofReal_pow, hsq]; push_cast; rfl
        have hne : ((Real.sqrt ((2 : ℝ) ^ n) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
        field_simp
        rw [hc]
      rw [this, Complex.ofReal_re]
    · simp [hvS]
  · intro v' _ hne; rw [if_neg (fun h => hne h.2.symm), mul_zero]
  · intro h; exact absurd hv h
end Real
end UCAux
open UCAux
section Cover
variable {n : ℕ} (e : Binary (2 * n) ≃ₗ[F₂] Label n)
lemma comm_add_left (u u' w : Label n) : commutation (u + u') w = commutation u w + commutation u' w := by
  simp only [commutation, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)
lemma comm_add_right (u w w' : Label n) : commutation u (w + w') = commutation u w + commutation u w' := by
  simp only [commutation, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => by ring)
lemma comm_smul_left (c : F₂) (u w : Label n) : commutation (c • u) w = c * commutation u w := by
  simp only [commutation, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)
lemma comm_smul_right (c : F₂) (u w : Label n) : commutation u (c • w) = c * commutation u w := by
  simp only [commutation, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)
def formB : Form (2 * n) :=
  LinearMap.mk₂ F₂ (fun x y => commutation (e x) (e y))
    (fun x x' y => by rw [map_add, comm_add_left])
    (fun c x y => by rw [map_smul, comm_smul_left, smul_eq_mul])
    (fun x y y' => by rw [map_add, comm_add_right])
    (fun c x y => by rw [map_smul, comm_smul_right, smul_eq_mul])
lemma formB_apply (x y : Binary (2 * n)) : formB e x y = commutation (e x) (e y) := rfl
lemma comm_self (u : Label n) : commutation u u = 0 := by
  unfold commutation
  refine Finset.sum_eq_zero (fun j _ => ?_)
  have h2 : (2 : F₂) = 0 := rfl
  calc u.1 j * u.2 j + u.2 j * u.1 j = 2 * (u.1 j * u.2 j) := by ring
    _ = 0 := by rw [h2, zero_mul]
lemma comm_single_z (u : Label n) (j : Fin n) :
    commutation u ((0, Pi.single j 1) : Label n) = u.1 j := by
  simp [commutation, Pi.single_apply]
lemma comm_single_x (u : Label n) (j : Fin n) :
    commutation u ((Pi.single j 1, 0) : Label n) = u.2 j := by
  simp [commutation, Pi.single_apply]
lemma formB_symplectic : IsSymplectic (formB e) := by
  refine ⟨fun v => by rw [formB_apply, comm_self], fun v hv => ?_⟩
  have : e v = 0 := by
    ext j
    · have := hv (e.symm ((0, Pi.single j 1) : Label n))
      rw [formB_apply, LinearEquiv.apply_symm_apply, comm_single_z] at this
      simpa using this
    · have := hv (e.symm ((Pi.single j 1, 0) : Label n))
      rw [formB_apply, LinearEquiv.apply_symm_apply, comm_single_x] at this
      simpa using this
  simpa using this
end Cover
lemma label_cover {n q : ℕ} (hq : 1 ≤ q) (hqn : q ≤ n) :
    ∃ S : List (Submodule F₂ (Label n)), (∀ v, ∃ W ∈ S, v ∈ W) ∧
      (∀ W ∈ S, LabelNondegenerate W ∧ Module.finrank F₂ W = 2 * q) ∧
      S.length ≤ 6 * 2 ^ (2 * n - 2 * q) := by
  have hfr : Module.finrank F₂ (Binary (2 * n)) = Module.finrank F₂ (Label n) := by
    simp [Module.finrank_prod, Module.finrank_fin_fun]; ring
  let e : Binary (2 * n) ≃ₗ[F₂] Label n := LinearEquiv.ofFinrankEq _ _ hfr
  obtain ⟨W, ⟨⟨hcov, hdim⟩, hnd⟩, hlen⟩ := UB.good_cover_exists (formB e) (formB_symplectic e)
    (2 * q) (even_two_mul q) (by omega) (by omega)
  refine ⟨W.map (Submodule.map (e : Binary (2 * n) →ₗ[F₂] Label n)), ?_, ?_, ?_⟩
  · intro v
    obtain ⟨S, hS, hv⟩ := hcov (e.symm v) Submodule.mem_top
    exact ⟨_, List.mem_map_of_mem hS, ⟨e.symm v, hv, by simp⟩⟩
  · intro W' hW'
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hW'
    refine ⟨?_, ?_⟩
    · intro v hv hperp
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hv
      have hrad : x ∈ radical (formB e) S := by
        refine Submodule.mem_inf.mpr ⟨hx, ?_⟩
        show ∀ w ∈ S, formB e x w = 0
        intro w hw
        rw [formB_apply]
        exact hperp (e w) (Submodule.mem_map_of_mem hw)
      have := hnd S hS
      unfold Nondegenerate at this
      rw [this] at hrad
      have hx0 : x = 0 := (Submodule.mem_bot F₂).mp hrad
      simp [hx0]
    · rw [LinearEquiv.finrank_map_eq]; exact hdim S hS
  · simpa using hlen
theorem solution (n q : ℕ) (hq : 1 ≤ q) (hqn : q ≤ n) :
    ∃ C : EncoderFamily n q,
    0 < C.length ∧ (C.length : ℝ) ≤ 6 * (2 : ℝ)^(2*n) / (2 : ℝ)^(2*q) ∧
    (∀ i, WildeQIT.EntBreaking.IsQuantumChannel (compression hqn (C.unitary i))) ∧
    (∀ T : Mat (Bits n), T.IsHermitian → Matrix.trace T = 0 →
      ((2 : ℝ)^n / (2 : ℝ)^q) * hsSq T ≤
        ∑ i, hsSq (compression hqn (C.unitary i) T)) ∧
    (∀ T : Mat (Bits n), T.IsHermitian → Matrix.trace T = 0 →
      ((2 : ℝ)^q / (6 * (2 : ℝ)^n)) * hsSq T ≤
        (∑ i, hsSq (compression hqn (C.unitary i) T)) / C.length) ∧
    ∀ i, compression hqn (C.unitary i) (maximallyMixed n) = maximallyMixed q := by
  have hn : 1 ≤ n := le_trans hq hqn
  obtain ⟨S, hcov, hS, hlen⟩ := label_cover hq hqn
  have hreal : ∀ i : Fin S.length, ∃ C : Mat (Bits n), IsClifford C ∧
      (∀ v : Label n, ActsOnlyOnRetained hqn (C * pauli v * Cᴴ) ↔ v ∈ S.get i) ∧
      (∀ v ∈ S.get i, ∃ w : Label q, ∃ sign : ℝ, (sign = 1 ∨ sign = -1) ∧
        C * pauli v * Cᴴ = (sign : ℂ) • retainedLift hqn (pauli w)) ∧
      (∀ w : Label q, ∃ v ∈ S.get i, ∃ sign : ℝ, (sign = 1 ∨ sign = -1) ∧
        C * pauli v * Cᴴ = (sign : ℂ) • retainedLift hqn (pauli w)) := fun i =>
    clifford_realization hq hqn (S.get i) (hS _ (List.get_mem S i)).1 (hS _ (List.get_mem S i)).2
  choose C hCl hret _ hsurj using hreal
  have hU : ∀ i, (C i)ᴴ * C i = 1 ∧ C i * (C i)ᴴ = 1 := by
    intro i
    obtain ⟨U, hU, -⟩ := hCl i
    rw [← hU]
    exact ⟨by rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp U.2,
      by rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp U.2⟩
  have h4 : ∀ T : Mat (Bits n), T.IsHermitian → Matrix.trace T = 0 →
      ((2 : ℝ)^n / (2 : ℝ)^q) * hsSq T ≤ ∑ i, hsSq (compression hqn (C i) T) := by
    intro T hT htr
    obtain ⟨t, ⟨-, hTe, hhs⟩, -⟩ := (pauli_coordinates n hn).2.2.2.2.2 T hT htr
    have hK : (2 : ℝ) ^ n / (2 : ℝ) ^ q = (2 : ℝ) ^ (n - q) := (pow_sub₀ _ (by norm_num) hqn).symm
    rw [hK, hhs]
    simp only [fun i => UCAux.hsSq_phi hqn hq hn (C i) (hU i).1 (S.get i)
      (fun v hv => (hret i v).mpr hv) (hsurj i) T hT t hTe]
    rw [← Finset.mul_sum, Finset.sum_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro v _
    obtain ⟨W, hW, hvW⟩ := hcov v
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hW
    calc t v ^ 2 = (if v ∈ S.get i then t v ^ 2 else 0) := by rw [if_pos hvW]
      _ ≤ ∑ j, (if v ∈ S.get j then t v ^ 2 else 0) :=
        Finset.single_le_sum (f := fun j => if v ∈ S.get j then t v ^ 2 else 0)
          (fun j _ => by split_ifs <;> positivity) (Finset.mem_univ i)
  have hLpos : 0 < S.length := by
    obtain ⟨W, hW, -⟩ := hcov 0
    exact List.length_pos_of_mem hW
  have hLle : ((S.length : ℕ) : ℝ) ≤ 6 * (2 : ℝ)^(2*n) / (2 : ℝ)^(2*q) := by
    have h1 : ((S.length : ℕ) : ℝ) ≤ ((6 * 2 ^ (2 * n - 2 * q) : ℕ) : ℝ) := by exact_mod_cast hlen
    have h2 : (2 : ℝ) ^ (2 * n - 2 * q) = (2 : ℝ) ^ (2 * n) / (2 : ℝ) ^ (2 * q) :=
      pow_sub₀ _ (by norm_num) (by omega)
    push_cast at h1
    rw [h2] at h1
    simpa [mul_div_assoc] using h1
  refine ⟨⟨S.length, C, hCl⟩, hLpos, hLle, ?_, h4, ?_, ?_⟩
  · intro i; exact UCAux.compression_channel hqn (C i) (hU i).1
  · intro T hT htr
    have hX := h4 T hT htr
    have hs : 0 ≤ hsSq T := by
      obtain ⟨t, ⟨-, -, hhs⟩, -⟩ := (pauli_coordinates n hn).2.2.2.2.2 T hT htr
      rw [hhs]; positivity
    change (2 : ℝ) ^ q / (6 * (2 : ℝ) ^ n) * hsSq T ≤
      (∑ i, hsSq (compression hqn (C i) T)) / (S.length : ℝ)
    set X := ∑ i, hsSq (compression hqn (C i) T)
    have hL : (0 : ℝ) < S.length := by exact_mod_cast hLpos
    have ha : (0 : ℝ) < 2 ^ n := by positivity
    have hb : (0 : ℝ) < 2 ^ q := by positivity
    have e1 : (2 : ℝ) ^ (2 * n) = (2 ^ n) ^ 2 := by rw [pow_mul']
    have e2 : (2 : ℝ) ^ (2 * q) = (2 ^ q) ^ 2 := by rw [pow_mul']
    rw [e1, e2] at hLle
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hL]
    rw [le_div_iff₀ (by positivity)] at hLle
    rw [div_mul_eq_mul_div, div_le_iff₀ hb] at hX
    nlinarith [mul_le_mul_of_nonneg_left hLle (by positivity : (0 : ℝ) ≤ hsSq T)]
  · intro i; exact UCAux.compression_mm hqn (C i) (hU i).2
