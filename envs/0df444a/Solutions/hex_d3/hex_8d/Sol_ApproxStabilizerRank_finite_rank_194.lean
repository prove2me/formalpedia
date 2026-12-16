-- Prove2me | solution 1 for ApproxStabilizerRank.finite_rank_194
-- status  : ACCEPTED   (prove)
-- author  : @wdaochen
-- created : 2026-12-16T00:02:00.151981+00:00
-- url     : https://prove2.me/submissions/2240754e-6adc-4e16-8ab4-299aca6ba481

import Definitions.hex_93.hex_34.Def_StabilizerRank
import Theorems.hex_46.hex_2b.Thm_StabExtentRank_theorem_3_5
import Theorems.hex_b6.hex_0e.Thm_StabExtentRank_lemma_2_13
import Theorems.hex_4d.hex_dc.Thm_StabExtentRank_lemma_3_3
import Theorems.hex_c3.hex_8f.Thm_StabExtentRank_lemma_3_4

open StabilizerRank
open scoped BigOperators Matrix ComplexConjugate
noncomputable section
namespace MagicBounds
variable {n : ℕ}

abbrev Op (n : ℕ) := Matrix (Bits n) (Bits n) ℂ
lemma prod_eq_ite {ι α : Type} [Fintype ι] [DecidableEq α] (x y : ι → α) (f : ι → ℂ) :
    (∏ i, if x i = y i then f i else 0) = if x = y then ∏ i, f i else 0 := by
  by_cases h : x = y
  · simp [h]
  rw [if_neg h]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
def bitP (a b x y : Bool) : ℂ :=
  if x = xor a y then (if b && y then -1 else 1) else 0

lemma pauli_prod (a b x y : Bits n) :
    pauliMatrix a b x y = ∏ i, bitP (a i) (b i) (x i) (y i) := by
  unfold bitP
  rw [prod_eq_ite x (fun i => xor (a i) (y i)) (fun i => if b i && y i then -1 else 1)]
  simp only [pauliMatrix, Matrix.of_apply, ← Finset.prod_filter, Finset.prod_const]
def ω : ℂ := Complex.exp (Complex.I * (Real.pi : ℂ) / 4)

lemma ω_sq : ω ^ 2 = Complex.I := by
  unfold ω
  rw [sq, ← Complex.exp_add]
  convert Complex.exp_pi_div_two_mul_I using 2
  ring

lemma norm_ω : ‖ω‖ = 1 := by
  simp [ω, Complex.norm_exp, Complex.div_ofReal_re]

def bitT (x : Bool) : ℂ := (if x then ω else 1) / (Real.sqrt 2 : ℂ)

def T (n : ℕ) : QState n := fun x => ∏ i, bitT (x i)

abbrev Letter := Bool × Bool
abbrev Code (n : ℕ) := Fin n → Letter

def P (a : Code n) : Op n := pauliMatrix (fun i => (a i).1) (fun i => (a i).2)
def pe (s : QState n) (a : Code n) : ℂ := star s ⬝ᵥ (P a *ᵥ s)
def mass (s : QState n) : ℝ := ∑ x, ‖s x‖ ^ 2

lemma cliff_back {U : Op n} (hu : IsCliffordUnitary U) (a : Code n) :
    star U * P a * U ∈ pauliGroupSet n := by
  have hf : (pauliGroupSet n).Finite := by
    apply (Set.finite_range (fun t : Fin 4 × Bits n × Bits n =>
      Complex.I ^ t.1.val • pauliMatrix t.2.1 t.2.2)).subset
    rintro _ ⟨d, b, c, rfl⟩
    exact ⟨(d,b,c), rfl⟩
  let f : Op n → Op n := fun Q => U * Q * star U
  have he (Q : Op n) : star U * f Q * U = Q := by
    unfold f
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff'.mp hu.1,
      Matrix.one_mul, Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff'.mp hu.1, Matrix.mul_one]
  have hb : Set.BijOn f (pauliGroupSet n) (pauliGroupSet n) := by
    apply (hf.injOn_iff_bijOn_of_mapsTo (fun Q hQ => hu.2 Q hQ)).mp
    intro Q _ R _ h
    exact (he Q).symm.trans ((congrArg (fun X => star U * X * U) h).trans (he R))
  have ha : P a ∈ pauliGroupSet n :=
    ⟨0, fun i => (a i).1, fun i => (a i).2, by simp [P]⟩
  obtain ⟨Q, hQ, h⟩ := hb.surjOn ha
  rwa [← h, he]

lemma zero_dot (M : Op n) :
    star (zeroState n) ⬝ᵥ M *ᵥ zeroState n = M (fun _ => false) (fun _ => false) := by
  simp [dotProduct, Matrix.mulVec, zeroState, ite_mul, mul_ite, apply_ite star]

lemma pe_stab {s : QState n} (hs : IsStabilizerState s) (a : Code n) :
    ‖pe s a‖ = ‖pe s a‖ ^ 2 := by
  obtain ⟨U, hu, rfl⟩ := hs
  obtain ⟨c, b, z, he⟩ := cliff_back hu a
  have hid : pe (U *ᵥ zeroState n) a =
      star (zeroState n) ⬝ᵥ (star U * P a * U) *ᵥ zeroState n := by
    rw [pe, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.star_eq_conjTranspose]
  rw [hid, he, zero_dot, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_pow, Complex.norm_I,
    one_pow, one_mul, pauliMatrix, Matrix.of_apply]
  split <;> simp

lemma mass_stab {s : QState n} (hs : IsStabilizerState s) : mass s = 1 := by
  obtain ⟨U, hu, rfl⟩ := hs
  have he : star (U *ᵥ zeroState n) ⬝ᵥ (U *ᵥ zeroState n) = (1 : ℂ) := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hu.1, zero_dot]
    simp
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one, ← he, mass, Complex.ofReal_sum]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro x _
  rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

def bw (t : ℝ) (a : Letter) : ℝ := if a = (false,false) then 1 else t
def wt (t : ℝ) (a : Code n) : ℝ := ∏ i, bw t (a i)
def p : ℝ := √2 / 2

lemma hp : 0 ≤ p := by unfold p; positivity
lemma hp1 : p ≤ 1 := by unfold p; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

lemma pe_expand (s : QState n) (a : Code n) :
    pe s a = ∑ x, ∑ y, star (s x) * s y * ∏ i, bitP (a i).1 (a i).2 (x i) (y i) := by
  simp only [pe, dotProduct, Matrix.mulVec, Pi.star_apply, P, pauli_prod, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma pe_pair (s : QState n) (a : Code n) :
    pe s a = ∑ f : Fin n → Bool × Bool,
      star (s (fun i => (f i).1)) * s (fun i => (f i).2) *
        ∏ i, bitP (a i).1 (a i).2 (f i).1 (f i).2 := by
  let e : (Bits n × Bits n) ≃ (Fin n → Bool × Bool) :=
    ⟨fun x i => (x.1 i, x.2 i), fun f => (fun i => (f i).1, fun i => (f i).2),
      fun x => rfl, fun f => rfl⟩
  rw [← Equiv.sum_comp e]
  rw [Fintype.sum_prod_type, pe_expand]
  rfl


lemma omega_conj : star ω = -Complex.I * ω := by
  have h : ω * star ω = 1 := by
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_ω]
  apply mul_left_cancel₀ (a := ω) (norm_ne_zero_iff.mp (by rw [norm_ω]; norm_num))
  rw [h, mul_left_comm, ← sq, ω_sq]
  simp

lemma pe_bit (a : Letter) :
    ‖∑ xy : Letter, star (bitT xy.1) * bitT xy.2 * bitP a.1 a.2 xy.1 xy.2‖ ≤ bw p a := by
  have hr : (↑(√2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hr' : (↑(√2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show (√2 : ℝ) ≠ 0 by positivity)
  have hu : conj ω * ω = 1 := by rw [mul_comm]; simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_ω]
  have hd (a b : ℂ) : conj (a / ↑(Real.sqrt 2)) * (b / ↑(Real.sqrt 2)) = (conj a * b) / 2 := by
    rw [map_div₀, Complex.conj_ofReal, div_mul_div_comm, ← sq, hr]
  have hp' (u : ℂ) (h : u = 1 - Complex.I ∨ u = -(1 + Complex.I)) : ‖u * ω / 2‖ ≤ p := by
    rw [norm_div, norm_mul, norm_ω, mul_one, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, p]
    apply le_of_eq
    congr 1
    rw [← Real.sqrt_sq (norm_nonneg u), Complex.sq_norm, Complex.normSq_apply]
    rcases h with rfl | rfl <;> norm_num
  rcases a with ⟨a, b⟩
  cases a <;> cases b <;>
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, bitT, Bool.false_eq_true, if_false,
      if_true, Complex.star_def, hd, bitP, hu] <;> norm_num [bw, hp]
  · rw [← Complex.star_def, omega_conj]
    convert hp' (1 - Complex.I) (Or.inl rfl) using 2
    ring
  · rw [← Complex.star_def, omega_conj]
    convert hp' (-(1 + Complex.I)) (Or.inr rfl) using 2
    ring

lemma pe_T (a : Code n) : ‖pe (T n) a‖ ≤ wt p a := by
  have h : pe (T n) a = ∏ i, ∑ xy : Letter,
      star (bitT xy.1) * bitT xy.2 * bitP (a i).1 (a i).2 xy.1 xy.2 := by
    rw [pe_pair, Fintype.prod_sum]
    simp only [T, star_prod, Finset.prod_mul_distrib]
  rw [h, norm_prod]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => pe_bit (a i))


-- Contract a pair of Pauli coefficients. The real kernel on pairs of indices
-- is the tensor product of positive combinations of identity and swap.
def Kbit (t : ℝ) (x y z w : Bool) : ℝ :=
  (if x = y ∧ z = w then 1 - t else 0) + (if x = z ∧ y = w then 2 * t else 0)

lemma Kbit_id (t : ℝ) (x y z w : Bool) :
    (Kbit t x y z w : ℂ) =
      ∑ a : Letter, (bw t a : ℂ) * bitP a.1 a.2 x y * star (bitP a.1 a.2 z w) := by
  cases x <;> cases y <;> cases z <;> cases w <;>
    norm_num [Kbit, Fintype.sum_prod_type, Fintype.sum_bool, bw, bitP] <;> ring

def K (t : ℝ) (x y z w : Bits n) : ℝ := ∏ i, Kbit t (x i) (y i) (z i) (w i)

lemma K_id (t : ℝ) (x y z w : Bits n) :
    (K t x y z w : ℂ) =
      ∑ a : Code n, (wt t a : ℂ) * P a x y * star (P a z w) := by
  simp only [K, Complex.ofReal_prod, Kbit_id, Fintype.prod_sum, Finset.prod_mul_distrib,
    wt, P, pauli_prod, star_prod]

lemma K_nonneg (x y z w : Bits n) : 0 ≤ K p x y z w := by
  apply Finset.prod_nonneg
  intro i _
  unfold Kbit
  have hx := hp
  have hy := sub_nonneg.mpr hp1
  split_ifs <;> positivity

lemma K_symm (t : ℝ) (x y z w : Bits n) : K t x y z w = K t y x w z := by
  simp only [K, Kbit, eq_comm, and_comm]

lemma K_row (t : ℝ) (x w : Bits n) :
    ∑ y : Bits n, ∑ z : Bits n, K t x y z w = (1 + t) ^ n := by
  have h (a b : Bool) : (∑ c : Bool, ∑ d : Bool, Kbit t a c d b) = 1 + t := by
    cases a <;> cases b <;> simp [Kbit, Fintype.sum_bool] <;> ring
  have h' (y : Bits n) : ∑ z : Bits n, K t x y z w =
      ∏ i, ∑ d : Bool, Kbit t (x i) (y i) d (w i) := by
    rw [Fintype.prod_sum]; rfl
  simp only [h']
  rw [← Fintype.prod_sum (fun i c => ∑ d : Bool, Kbit t (x i) c d (w i))]
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma K_one (x y z w : Bits n) :
    K 1 x y z w = if x = z ∧ y = w then 2 ^ n else 0 := by
  unfold K
  have h : (∀ i, x i = z i ∧ y i = w i) ↔ (x = z ∧ y = w) := by
    simp [funext_iff, forall_and]
  simp [Kbit, Finset.prod_ite_zero, h]

def form (t : ℝ) (s u : QState n) : ℂ :=
  ∑ a : Code n, (wt t a : ℂ) * star (pe u a) * pe s a

lemma pe_xy (s : QState n) (a : Code n) :
    pe s a = ∑ x, ∑ y, star (s x) * s y * P a x y := by
  simp only [pe_expand, P, pauli_prod]

lemma form_eq (t : ℝ) (s u : QState n) :
    form t s u =
    ∑ x, ∑ y, ∑ z, ∑ w, (K t x y z w : ℂ) * (star (s x) * s y * u z * star (u w)) := by
  simp only [form, pe_xy, star_sum, star_mul, star_star, Finset.mul_sum, Finset.sum_mul, K_id]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  ring


def amp (u : QState n) := ∑ x, star (T n x) * u x

lemma form_one (s : QState n) :
    form 1 (T n) s = (2 : ℂ)^n * (‖amp s‖ ^ 2 : ℝ) := by
  rw [form_eq, Complex.sq_norm, ← Complex.mul_conj]
  have h (x y : Bits n) :
      ∑ z, ∑ w, (K 1 x y z w : ℂ) * (star (T n x) * T n y * s z * star (s w)) =
      (2 : ℂ) ^ n * (star (T n x) * T n y * s x * star (s y)) := by
    simp [K_one, ite_and, apply_ite Complex.ofReal, ite_mul]
  simp only [h, amp, map_sum, map_mul, ← Complex.star_def, star_star, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

lemma sum_row (s : QState n) :
    (∑ x, ∑ y, ∑ z, ∑ w, K p x y z w * (‖s x‖ ^ 2 * ‖s w‖ ^ 2)) =
    (1 + p) ^ n * (mass s * mass s) := by
  unfold mass
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, z]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm, ← K_row (n := n) p x w]
  simp only [Finset.sum_mul]
  congr 1
  ext
  congr 1
  ext
  ring

lemma sum_col (s : QState n) :
    (∑ x, ∑ y, ∑ z, ∑ w, K p x y z w * (‖s y‖ ^ 2 * ‖s z‖ ^ 2)) =
    (1 + p) ^ n * (mass s * mass s) := by
  rw [← sum_row, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => by rw [K_symm]

lemma form_le (s : QState n) :
    ‖form p s s‖ ≤ (1 + p) ^ n * (mass s * mass s) := by
  have hterm (x y z w : Bits n) :
      ‖(K p x y z w : ℂ) * (star (s x) * s y * s z * star (s w))‖ ≤
        (K p x y z w * (‖s x‖ ^ 2 * ‖s w‖ ^ 2) +
         K p x y z w * (‖s y‖ ^ 2 * ‖s z‖ ^ 2)) / 2 := by
    have h := K_nonneg x y z w
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h, norm_star]
    rw [← mul_add, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ h
    nlinarith only [sq_nonneg (‖s x‖ * ‖s w‖ - ‖s y‖ * ‖s z‖)]
  rw [form_eq]
  apply le_trans (b := ∑ x, ∑ y, ∑ z, ∑ w,
        (K p x y z w * (‖s x‖ ^ 2 * ‖s w‖ ^ 2) +
         K p x y z w * (‖s y‖ ^ 2 * ‖s z‖ ^ 2)) / 2)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => hterm x y z w)
  · simp only [← Finset.sum_div, Finset.sum_add_distrib, sum_row, sum_col]
    exact le_of_eq (by ring)


def f : ℝ := (1 + p) / 2

lemma f_pos : 0 < f := by unfold f p; positivity

lemma fid_stab {s : QState n} (hs : IsStabilizerState s) : ‖amp s‖ ^ 2 ≤ f ^ n := by
  have hz (a : Code n) : 0 ≤ wt p a := by
    apply Finset.prod_nonneg
    intro i _
    unfold bw
    split
    · norm_num
    · exact hp
  have he : form p s s = ((∑ a, wt p a * ‖pe s a‖ ^ 2 : ℝ) : ℂ) := by
    rw [form, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Complex.ofReal_mul, Complex.sq_norm, ← Complex.mul_conj, mul_assoc,
      mul_comm (star (pe s a)), Complex.star_def]
  have ht : ‖form 1 (T n) s‖ ≤ ‖form p s s‖ := by
    rw [he, Complex.norm_real, Real.norm_eq_abs]
    apply le_trans _ (le_abs_self _)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    have h1 : wt 1 a = 1 := by simp [wt, bw]
    rw [norm_mul, norm_mul, h1, Complex.ofReal_one, norm_one, norm_star, one_mul,
      ← pe_stab hs a, mul_comm ‖pe s a‖]
    exact mul_le_mul_of_nonneg_right (pe_T a) (norm_nonneg _)
  have hb := ht.trans (form_le s)
  rw [form_one, mass_stab hs, one_mul, mul_one, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num] at hb
  rw [f, div_pow, le_div_iff₀ (by positivity), mul_comm]
  exact hb

open StabExtentRank in
lemma fid_T (n : ℕ) : stabFid (T n) ≤ f ^ n := by
  apply csSup_le
  · have h : IsStabilizerState (zeroState n) := by
      refine ⟨1, ⟨one_mem _, ?_⟩, by simp⟩
      intro P hP
      simpa using hP
    exact ⟨_, zeroState n, h, rfl⟩
  rintro r ⟨s, hs, rfl⟩
  have h : inner s (T n) = star (amp s) := by
    simp only [StabExtentRank.inner, amp, star_sum, star_mul, star_star]
    rfl
  rw [h, norm_star]
  exact fid_stab hs

lemma mass_nonneg (v : QState n) : 0 ≤ mass v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma bitT_norm (x : Bool) : ‖bitT x‖ ^ 2 = (2 : ℝ)⁻¹ := by
  cases x <;> simp [bitT, norm_div, norm_ω, div_pow, Real.sq_sqrt, inv_pow]

lemma T_norm (x : Bits n) : ‖T n x‖ ^ 2 = (Fintype.card (Bits n) : ℝ)⁻¹ := by
  simp [T, norm_prod, ← Finset.prod_pow, bitT_norm, Fintype.card_fun, Bits, inv_pow]

lemma T_mass (n : ℕ) : mass (T n) = 1 := by
  have hd : (Fintype.card (Bits n) : ℝ) ≠ 0 := by positivity
  simp [mass, T_norm, hd]

lemma mass_err (v : QState n) :
    mass (fun x => v x - T n x) = mass v + 1 - 2 * (amp v).re := by
  have id (x : Bits n) : ‖v x - T n x‖ ^ 2 =
      ‖v x‖ ^ 2 + ‖T n x‖ ^ 2 - 2 * (star (T n x) * v x).re := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.star_def,
      Complex.sq_norm, Complex.sq_norm, mul_comm (v x)]
  rw [← T_mass n]
  simp only [mass, id, amp, Complex.re_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.mul_sum]


open StabExtentRank
lemma amp_lower (u : QState n) (δ : ℝ) (hp : 0 < 1 - δ ^ 2)
    (he : mass (fun x => u x - T n x) ≤ δ ^ 2) :
    0 < mass u ∧ amp u ≠ 0 ∧ (1 - δ ^ 2) * mass u ≤ ‖amp u‖ ^ 2 := by
  rw [mass_err] at he
  have hv := mass_nonneg u
  have ha : amp u ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at he
    linarith
  refine ⟨?_, ha, ?_⟩
  · by_contra! h
    apply ha
    apply Finset.sum_eq_zero
    intro x hx
    have h0 : ‖u x‖ ^ 2 ≤ 0 :=
      (Finset.single_le_sum (f := fun y => ‖u y‖ ^ 2) (fun _ _ => sq_nonneg _) hx).trans h
    have h1 : u x = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (u x)])
    simp [h1]
  · rw [Complex.sq_norm, Complex.normSq_apply]
    have hz := mul_le_mul_of_nonneg_right he hp.le
    nlinarith only [hz, sq_nonneg ((amp u).re - (1 - δ ^ 2)), sq_nonneg (amp u).im]

lemma extent_amp (u : QState n) :
    ‖amp u‖ ^ 2 ≤ f ^ n * extent u := by
  have he : ‖amp u‖ ≤ √(stabFid (T n)) * lamS u := (lemma_2_13 n).1 (T n) u
  refine (pow_le_pow_left₀ (norm_nonneg _) he 2).trans ?_
  rw [mul_pow, extent]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  calc
    _ ≤ (√(f ^ n)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (fid_T _)) _
    _ = _ := Real.sq_sqrt (pow_nonneg f_pos.le _)

lemma attained (u : QState n) (h : amp u ≠ 0) :
    ∃ (c : Fin (stabRank u) → ℂ) (s : Fin (stabRank u) → QState n),
      (∀ i, IsStabilizerState (s i)) ∧ u = ∑ i, c i • s i := by
  have he : lamS u ≠ 0 := by
    intro hz
    have ha := extent_amp u
    rw [extent, hz, zero_pow (by decide : 2 ≠ 0), mul_zero] at ha
    exact (not_lt_of_ge ha) (pow_pos (norm_pos_iff.mpr h) _)
  let L := {r : ℝ | ∃ (m : ℕ) (c : Fin m → ℂ) (s : Fin m → QState n),
    (∀ j, IsStabilizerState (s j)) ∧ u = ∑ j, c j • s j ∧ r = ∑ j, ‖c j‖}
  have hn : L.Nonempty := by
    by_contra hem
    apply he
    change sInf L = 0
    rw [Set.not_nonempty_iff_eq_empty.mp hem, Real.sInf_empty]
  obtain ⟨_, m, c, s, hs, hv, _⟩ := hn
  have hn' : {r : ℕ | ∃ (c : Fin r → ℂ) (s : Fin r → QState n),
      (∀ j, IsStabilizerState (s j)) ∧ ∀ x, u x = ∑ j, c j * s j x}.Nonempty :=
    ⟨m, c, s, hs, fun x => by simp [hv, Finset.sum_apply]⟩
  obtain ⟨a, b, hb, heq⟩ := Nat.sInf_mem hn'
  exact ⟨a, b, hb, funext fun x => by rw [heq x]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; rfl⟩

lemma rank_pos (u : QState n) (h : amp u ≠ 0) : 0 < stabRank u := by
  obtain ⟨a, b, _, hab⟩ := attained u h
  by_contra! hz
  have he : IsEmpty (Fin (stabRank u)) := by rw [Nat.eq_zero_of_le_zero hz]; infer_instance
  apply h
  simp [amp, hab]


-- Each step is allowed to choose its own cluster size, so the cost does
-- not have to use the largest cluster size throughout the recursion.
def Cap (k b : ℕ) : Prop :=
  ∀ {m t : ℕ}, t ≤ k → ∀ (c : Fin t → ℂ) (s : Fin t → QState m),
    (∀ j, IsStabilizerState (s j)) →
    extent (∑ j, c j • s j) ≤ b * normSq (∑ j, c j • s j)

lemma base_cap {k : ℕ} (hk : 1 ≤ k) : Cap k (2 ^ k - 1) := by
  intro m t ht c s hs
  let v : QState m := ∑ j, c j • s j
  have hv : stabRank v ≤ t :=
    Nat.sInf_le (s := {r : ℕ | ∃ (c : Fin r → ℂ) (s : Fin r → QState m),
      (∀ j, IsStabilizerState (s j)) ∧ ∀ x, v x = ∑ j, c j * s j x})
      ⟨c, s, hs, fun x => by simp [v, Finset.sum_apply]⟩
  rw [Nat.cast_sub (one_le_pow₀ (by decide : (1 : ℕ) ≤ 2) (n := k)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  exact (theorem_3_5 m k v (hv.trans ht)).2 hk

lemma Cap.step {k b : ℕ} (h : Cap k b) (r : ℕ) (hr : 2 ≤ r) :
    Cap (k + r) ((2 * (k + r)) ^ (4 * r) + 2 * b) := by
  intro m t ht c s hs
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat]
  rcases lemma_3_3 (k + r) r (by omega) hr (by omega) t ht c s hs _ rfl with hc | hb
  · obtain ⟨C, hC, hd, hct⟩ := hc
    apply lemma_3_4 _ (b : ℝ) (Nat.cast_nonneg b) r t c s hs _ rfl C hC hd hct
    exact fun l hl => h (m := m) (t := l) (by omega)
  · exact hb.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (mass_nonneg _))

def iter (k b r : ℕ) : ℕ → ℕ
  | 0 => b
  | j+1 => (2 * (k + r * (j+1))) ^ (4*r) + 2 * iter k b r j

lemma Cap.extend {k b : ℕ} (h : Cap k b) (r j : ℕ) (hr : 2 ≤ r)
    {K B : ℕ} (he : k + r*j = K) (hb : iter k b r j ≤ B) : Cap K B := by
  have hiter (l : ℕ) : Cap (k + r*l) (iter k b r l) := by
    induction l with
    | zero => simpa [iter]
    | succ l ih =>
      rw [iter, Nat.mul_succ, ← Nat.add_assoc]
      exact ih.step r hr
  subst K
  intro m t ht c s hs
  exact (hiter j ht c s hs).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) (mass_nonneg _))

lemma Cap.apply_to {k b : ℕ} (h : Cap k b) {u : QState n}
    (ha : amp u ≠ 0) (hr : stabRank u ≤ k) : extent u ≤ b * mass u := by
  obtain ⟨c, s, hs, he⟩ := attained u ha
  exact he ▸ h hr c s hs


-- A certificate for the finite range. Each number on the right bounds
-- the previous recurrence after j steps using clusters of size r.
set_option maxRecDepth 4096

lemma cap1 : Cap 1 (2 ^ 1 - 1) := base_cap (by decide)

lemma cap44 : Cap 44 (2 ^ 44 - 1) := base_cap (by decide)

lemma cap54 : Cap 54 (2 ^ 54 - 1) := base_cap (by decide)

lemma cap140 : Cap 140 (779760 * 2 ^ 79) :=
  cap54.extend 2 43 (by decide) (by decide) (by decide +kernel)

lemma cap142 : Cap 142 (779760 * 2 ^ 80) :=
  cap54.extend 2 44 (by decide) (by decide) (by decide +kernel)

lemma cap286 : Cap 286 (589949 * 2 ^ 129) :=
  cap142.extend 3 48 (by decide) (by decide) (by decide +kernel)

lemma cap287 : Cap 287 (730441 * 2 ^ 129) :=
  cap140.extend 3 49 (by decide) (by decide) (by decide +kernel)

lemma cap494 : Cap 494 (906770 * 2 ^ 181) :=
  cap286.extend 4 52 (by decide) (by decide) (by decide +kernel)

lemma cap495 : Cap 495 (532407 * 2 ^ 182) :=
  cap287.extend 4 52 (by decide) (by decide) (by decide +kernel)

lemma cap498 : Cap 498 (906770 * 2 ^ 182) :=
  cap286.extend 4 53 (by decide) (by decide) (by decide +kernel)

lemma cap769 : Cap 769 (653573 * 2 ^ 237) :=
  cap494.extend 5 55 (by decide) (by decide) (by decide +kernel)

lemma cap770 : Cap 770 (740649 * 2 ^ 237) :=
  cap495.extend 5 55 (by decide) (by decide) (by decide +kernel)

lemma cap773 : Cap 773 (570532 * 2 ^ 238) :=
  cap498.extend 5 55 (by decide) (by decide) (by decide +kernel)

lemma cap1115 : Cap 1115 (688904 * 2 ^ 295) :=
  cap773.extend 6 57 (by decide) (by decide) (by decide +kernel)

lemma cap1117 : Cap 1117 (863090 * 2 ^ 295) :=
  cap769.extend 6 58 (by decide) (by decide) (by decide +kernel)

lemma cap1118 : Cap 1118 (956677 * 2 ^ 295) :=
  cap770.extend 6 58 (by decide) (by decide) (by decide +kernel)

lemma cap1528 : Cap 1528 (819355 * 2 ^ 354) :=
  cap1115.extend 7 59 (by decide) (by decide) (by decide +kernel)

lemma cap1530 : Cap 1530 (1000151 * 2 ^ 354) :=
  cap1117.extend 7 59 (by decide) (by decide) (by decide +kernel)

lemma cap1531 : Cap 1531 (548581 * 2 ^ 355) :=
  cap1118.extend 7 59 (by decide) (by decide) (by decide +kernel)

lemma cap2008 : Cap 2008 (950799 * 2 ^ 414) :=
  cap1528.extend 8 60 (by decide) (by decide) (by decide +kernel)

lemma cap2010 : Cap 2010 (568571 * 2 ^ 415) :=
  cap1530.extend 8 60 (by decide) (by decide) (by decide +kernel)

lemma cap2011 : Cap 2011 (618506 * 2 ^ 415) :=
  cap1531.extend 8 60 (by decide) (by decide) (by decide +kernel)

lemma cap2470 : Cap 2470 (714991 * 2 ^ 466) :=
  cap2011.extend 9 51 (by decide) (by decide) (by decide +kernel)

lemma cap2566 : Cap 2566 (566889 * 2 ^ 477) :=
  cap2008.extend 9 62 (by decide) (by decide) (by decide +kernel)

lemma cap2568 : Cap 2568 (663362 * 2 ^ 477) :=
  cap2010.extend 9 62 (by decide) (by decide) (by decide +kernel)

lemma cap2569 : Cap 2569 (714991 * 2 ^ 477) :=
  cap2011.extend 9 62 (by decide) (by decide) (by decide +kernel)

lemma cap2609 : Cap 2609 (800856 * 2 ^ 481) :=
  cap2569.extend 10 4 (by decide) (by decide) (by decide +kernel)

lemma cap2629 : Cap 2629 (808260 * 2 ^ 483) :=
  cap2569.extend 10 6 (by decide) (by decide) (by decide +kernel)

lemma cap2636 : Cap 2636 (657449 * 2 ^ 484) :=
  cap2566.extend 10 7 (by decide) (by decide) (by decide +kernel)

lemma cap2638 : Cap 2638 (756764 * 2 ^ 484) :=
  cap2568.extend 10 7 (by decide) (by decide) (by decide +kernel)

lemma cap2639 : Cap 2639 (809846 * 2 ^ 484) :=
  cap2569.extend 10 7 (by decide) (by decide) (by decide +kernel)

lemma Cap.use_range {k b d : ℕ} (h : Cap k b) {u : QState n}
    (ha : amp u ≠ 0) (hk : stabRank u ≤ k) (hd : d ≤ stabRank u)
    (hbd : b ^ 16 ≤ d ^ 709) :
    extent u ^ 16 ≤ (stabRank u : ℝ) ^ 709 * mass u ^ 16 := by
  have hh : b ^ 16 ≤ (stabRank u) ^ 709 :=
    hbd.trans (Nat.pow_le_pow_left hd 709)
  refine (pow_le_pow_left₀ (sq_nonneg (lamS u)) (h.apply_to ha hk) 16).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (pow_nonneg (mass_nonneg u) _)

lemma cap_range {u : QState n} (ha : amp u ≠ 0) (hk : stabRank u ≤ 2639) :
    extent u ^ 16 ≤ (stabRank u : ℝ) ^ 709 * mass u ^ 16 := by
  have hr := rank_pos u ha
  by_cases h1 : stabRank u ≤ 1
  · exact cap1.use_range ha h1 (show 1 ≤ stabRank u by omega) (by decide +kernel)
  by_cases h44 : stabRank u ≤ 44
  · exact cap44.use_range ha h44 (show 2 ≤ stabRank u by omega) (by decide +kernel)
  by_cases h287 : stabRank u ≤ 287
  · exact cap287.use_range ha h287 (show 45 ≤ stabRank u by omega) (by decide +kernel)
  by_cases h1118 : stabRank u ≤ 1118
  · exact cap1118.use_range ha h1118 (show 288 ≤ stabRank u by omega) (by decide +kernel)
  by_cases h2011 : stabRank u ≤ 2011
  · exact cap2011.use_range ha h2011 (show 1119 ≤ stabRank u by omega) (by decide +kernel)
  by_cases h2470 : stabRank u ≤ 2470
  · exact cap2470.use_range ha h2470 (show 2012 ≤ stabRank u by omega) (by decide +kernel)
  by_cases h2569 : stabRank u ≤ 2569
  · exact cap2569.use_range ha h2569 (show 2471 ≤ stabRank u by omega) (by decide +kernel)
  by_cases h2609 : stabRank u ≤ 2609
  · exact cap2609.use_range ha h2609 (show 2570 ≤ stabRank u by omega) (by decide +kernel)
  by_cases h2629 : stabRank u ≤ 2629
  · exact cap2629.use_range ha h2629 (show 2610 ≤ stabRank u by omega) (by decide +kernel)
  by_cases h2636 : stabRank u ≤ 2636
  · exact cap2636.use_range ha h2636 (show 2630 ≤ stabRank u by omega) (by decide +kernel)
  by_cases h2638 : stabRank u ≤ 2638
  · exact cap2638.use_range ha h2638 (show 2637 ≤ stabRank u by omega) (by decide +kernel)
  exact cap2639.use_range ha hk (show 2639 ≤ stabRank u by omega) (by decide +kernel)

def A (n : ℕ) : ℝ := 2 ^ ((n : ℝ) / 194)

lemma A_pow (n : ℕ) : A n ^ 194 = (2 : ℝ) ^ n := by
  rw [A, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num [div_mul_cancel₀]

lemma A_pos (n : ℕ) : 0 < A n := by unfold A; positivity

lemma A_small (hn : n ≤ 2205) : A n ≤ 2640 := by
  apply (pow_le_pow_iff_left₀ (A_pos _).le (by norm_num) (show 194 ≠ 0 by decide)).mp
  rw [A_pow]
  exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hn).trans
    (show (2 : ℕ) ^ 2205 ≤ 2640 ^ 194 by decide +kernel)

lemma f_bound : f ^ 194 * 2 ^ 44 ≤ (804 : ℝ) / 1000 := by
  have hf : f ≤ (85356 : ℝ) / 100000 := by
    unfold f p
    nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ f_pos.le hf 194)
      (by positivity : (0 : ℝ) ≤ 2 ^ 44)).trans ?_
  rw [div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (show (85356 : ℕ)^194 * 2^44 * 1000 ≤ 804 * 100000^194 by decide +kernel)

lemma f_rate : (f ^ 194) ^ 16 * 2 ^ 709 ≤ (1 : ℝ) := by
  have ht := pow_le_pow_left₀ (mul_nonneg (pow_nonneg f_pos.le _) (by positivity)) f_bound 16
  rw [mul_pow, ← pow_mul (2 : ℝ)] at ht
  rw [show 709 = 44 * 16 + 5 by decide, pow_add, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right ht (by norm_num : (0 : ℝ) ≤ 2^5)).trans ?_
  norm_num

lemma rate (n : ℕ) : (f ^ n) ^ 16 * (A n) ^ 709 ≤ 1 := by
  have hp := f_pos
  have ha := A_pos n
  apply (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (show 194 ≠ 0 by decide)).mp
  rw [mul_pow, one_pow, ← pow_mul _ 709, mul_comm 709, pow_mul, A_pow]
  have h : ((f ^ n) ^ 16) ^ 194 = ((f ^ 194) ^ 16) ^ n := by
    simp only [← pow_mul]
    congr 1
    ring
  rw [h, ← pow_mul _ n 709, mul_comm n 709, pow_mul, ← mul_pow]
  exact pow_le_one₀ (by positivity) f_rate

lemma via_extent (u : QState n) (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1)
    (hu : 0 < mass u) (he : q * mass u ≤ ‖amp u‖ ^ 2)
    (hc : extent u ^ 16 ≤ (stabRank u : ℝ) ^ 709 * mass u ^ 16) :
    q * A n ≤ (stabRank u : ℝ) := by
  have hf := f_pos
  have ha := A_pos n
  have h1 := pow_le_pow_left₀ (mul_nonneg hq.le hu.le) (he.trans (extent_amp u)) 16
  rw [mul_pow, mul_pow] at h1
  have h2 : q ^ 16 ≤ (f ^ n) ^ 16 * (stabRank u : ℝ) ^ 709 := by
    apply (mul_le_mul_iff_left₀ (pow_pos hu 16)).mp
    rw [mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left hc (by positivity))
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 709 ≠ 0 by decide)).mp
  rw [mul_pow]
  calc
    _ ≤ ((f ^ n) ^ 16 * (stabRank u : ℝ) ^ 709) * (A n) ^ 709 :=
      mul_le_mul_of_nonneg_right
        ((pow_le_pow_of_le_one hq.le hq' (show 16 ≤ 709 by decide)).trans h2) (by positivity)
    _ = ((f ^ n) ^ 16 * (A n) ^ 709) * (stabRank u : ℝ) ^ 709 := mul_right_comm _ _ _
    _ ≤ (stabRank u : ℝ) ^ 709 := mul_le_of_le_one_left (pow_nonneg (Nat.cast_nonneg _) _) (rate n)


end MagicBounds

open MagicBounds StabExtentRank

theorem solution (n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (h₁ : δ < 1)
    (ψ : QState n)
    (hψ : (∑ x : Bits n, ‖ψ x -
        (∏ j : Fin n, ((if x j then Complex.exp (Complex.I * (Real.pi : ℂ) / 4)
                         else (1 : ℂ)) / (Real.sqrt 2 : ℂ)))‖ ^ 2) ≤ δ ^ 2) :
    let r := stabRank ψ
    let f := ((1 : ℝ) + Real.sqrt 2 / 2) / 2
    (1 - δ ^ 2 ≤ f ^ n * ((2 : ℝ) ^ r - 1)) ∧
    (∀ j : ℕ, 2 ≤ j → j ≤ r →
      1 - δ ^ 2 ≤ f ^ n * ((2 * (r : ℝ)) ^ (4 * j) * ((2 : ℝ) ^ (r / j + 1) - 1))) ∧
    ((n ≤ 2205 ∨ r ≤ 2639 ∨ extent ψ ^ 16 ≤ (r : ℝ) ^ 709 * normSq ψ ^ 16) →
      (1 - δ ^ 2) * (2 : ℝ) ^ ((n : ℝ) / 194) ≤ (r : ℝ)) := by
  have hp' : 0 < 1 - δ ^ 2 := by nlinarith
  have hle : 1 - δ ^ 2 ≤ 1 := sub_le_self _ (sq_nonneg _)
  obtain ⟨hu, ha, he⟩ := amp_lower ψ δ hp' hψ
  have hr := rank_pos ψ ha
  have hi := theorem_3_5 n (stabRank ψ) ψ le_rfl
  have aux (b : ℝ) (hb : extent ψ ≤ b * normSq ψ) : 1 - δ ^ 2 ≤ MagicBounds.f ^ n * b := by
    apply (mul_le_mul_iff_left₀ hu).mp
    rw [mul_assoc]
    exact (he.trans (extent_amp ψ)).trans (mul_le_mul_of_nonneg_left hb
      (pow_nonneg f_pos.le n))
  refine ⟨aux _ (hi.2 hr), fun j hj hjr => aux _ (hi.1 (hj.trans hjr) j hj hjr), ?_⟩
  intro h
  by_cases hk : stabRank ψ ≤ 2639
  · exact via_extent ψ _ hp' hle hu he (cap_range ha hk)
  rcases h with hn | hk' | hc
  · have hr' : (2640 : ℝ) ≤ stabRank ψ := by exact_mod_cast (show 2640 ≤ stabRank ψ by omega)
    exact (mul_le_of_le_one_left (A_pos n).le hle).trans ((A_small hn).trans hr')
  · exact (hk hk').elim
  · exact via_extent ψ _ hp' hle hu he hc

end
