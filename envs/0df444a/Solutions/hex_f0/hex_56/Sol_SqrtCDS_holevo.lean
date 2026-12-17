-- Prove2me | solution 1 for SqrtCDS.holevo
-- status  : ACCEPTED   (prove)
-- author  : @Kevin Bogner
-- created : 2026-12-17T06:48:59.879029+00:00
-- url     : https://prove2.me/submissions/2bd27fb8-9424-4a90-ba8e-5ce8a3de649b

import Definitions.hex_a3.hex_62.Def_SqrtCDS_Model
import Definitions.hex_8c.hex_71.Def_SqrtCDS_Recovery
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
import Theorems.hex_c9.hex_09.Thm_QuantumCDS_local_bound

-- Quantum/LossBasic.lean

section

namespace QuantumCDS

open Matrix

open scoped ComplexOrder

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

namespace Loss

def D (s : I → ℝ) : Matrix I I ℂ := diagonal (fun i => (s i : ℂ))

lemma D_mul (s t : I → ℝ) : D s * D t = D (fun i => s i * t i) := by
  simp [D, diagonal_mul_diagonal]

omit [Fintype I] in
lemma D_add (s t : I → ℝ) : D s + D t = D (fun i => s i + t i) := by
  simp [D, diagonal_add]

omit [Fintype I] in
lemma D_star (s : I → ℝ) : (D s)ᴴ = D s := by
  ext i j
  by_cases h : i = j <;> simp [D, h, Ne.symm]

end Loss
end
end QuantumCDS
end


-- Quantum/Spectrum.lean

section

namespace QuantumCDS

open Matrix Finset

open scoped ComplexOrder

variable {L R : Type} [Fintype L] [Fintype R]

theorem density_psd (w : Source L R) : w.density.PosSemidef := by
  let v : Fin w.count → L × R → ℂ := fun i z => (w.state i).amp z.1 z.2
  have he : w.density = ∑ i, w.p i • vecMulVec (v i) (star (v i)) := by
    ext x y
    simp only [Source.density, Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
      Complex.real_smul, mul_assoc, v]
  rw [he]
  exact posSemidef_sum _ fun i _ =>
    (posSemidef_vecMulVec_self_star _).smul (w.nonneg i)

theorem density_trace (w : Source L R) : w.density.trace = 1 := by
  unfold Matrix.trace
  simp only [diag_apply, Source.density]
  rw [sum_comm]
  calc
    _ = ∑ i, (w.p i : ℂ) := by
      refine sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type]
      simp only [mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        ← mul_sum, ← Complex.ofReal_sum, (w.state i).normalized, Complex.ofReal_one, mul_one]
    _ = 1 := by rw [← Complex.ofReal_sum, w.total, Complex.ofReal_one]

theorem left_psd (w : Source L R) : (left w).PosSemidef := by
  have he : left w = ∑ r : R, w.density.submatrix (fun i => (i,r)) (fun i => (i,r)) := by
    ext i j
    rw [Matrix.sum_apply]
    rfl
  rw [he]
  exact posSemidef_sum _ fun _ _ => (density_psd w).submatrix _

theorem right_psd (w : Source L R) : (right w).PosSemidef := by
  have he : right w = ∑ l : L, w.density.submatrix (fun i => (l,i)) (fun i => (l,i)) := by
    ext i j
    rw [Matrix.sum_apply]
    rfl
  rw [he]
  exact posSemidef_sum _ fun _ _ => (density_psd w).submatrix _

theorem left_trace (w : Source L R) : (left w).trace = 1 := by
  have h := density_trace w
  unfold Matrix.trace at h
  rw [Fintype.sum_prod_type] at h
  exact h

theorem right_trace (w : Source L R) : (right w).trace = 1 := by
  have h := density_trace w
  unfold Matrix.trace at h
  rw [Fintype.sum_prod_type_right] at h
  exact h

variable {I : Type} [Fintype I] [DecidableEq I] {ρ : Matrix I I ℂ}

theorem spectrum_sum (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∑ i, hp.isHermitian.eigenvalues i = 1 := by
  rw [hp.isHermitian.trace_eq_sum_eigenvalues] at ht
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_one, Complex.ofReal_sum]
  exact ht

end QuantumCDS
end


-- Quantum/Basis.lean

section

namespace QuantumCDS

namespace Compression

noncomputable section

open Finset Matrix

open scoped ComplexOrder

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}

def pair (a : Iso L A) (b : Iso R B) (v : L → R → ℂ) (i : A) (j : B) : ℂ :=
  ∑ l, a.amp i l * ∑ r, b.amp j r * v l r

theorem pair_swap (a : Iso L A) (b : Iso R B) (v : L → R → ℂ) (i : A) (j : B) :
    pair a b v i j = pair b a (fun r l => v l r) j i := by
  simp only [pair, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem pair_row (a : Iso L A) (b : Iso R B) (v : L → R → ℂ) (i : A) :
    (∑ j, ‖pair a b v i j‖ ^ 2) = ∑ r, ‖∑ l, a.amp i l * v l r‖ ^ 2 := by
  simp_rw [pair_swap a b]
  exact b.preserves (fun r => ∑ l, a.amp i l * v l r)

theorem pair_preserves (a : Iso L A) (b : Iso R B) (v : L → R → ℂ) :
    (∑ i, ∑ j, ‖pair a b v i j‖ ^ 2) = ∑ l, ∑ r, ‖v l r‖ ^ 2 := by
  simp_rw [pair_row]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun r _ => a.preserves (fun l => v l r)

end
end Compression
end QuantumCDS
end


-- Quantum/Inputs.lean

section

namespace QuantumCDS

open Finset

noncomputable section

variable {n : ℕ}

def total (b : Bool) (f : Word n → Word n → ℝ) :=
  ∑ x, ∑ y, if ip x y = b then f x y else 0

def side (n : ℕ) : ℝ := 2^n

theorem side_pos (n : ℕ) : 0 < side n := by unfold side; positivity

theorem side_sq (n : ℕ) : side n ^ 2 = 4^n := by
  rw [side, ← pow_mul, mul_comm, pow_mul]
  norm_num

private def flipAt (i : Fin n) (y : Word n) : Word n :=
  fun j => if i = j then !(y j) else y j

private theorem flip_twice (i : Fin n) (y : Word n) : flipAt i (flipAt i y) = y := by
  funext j
  by_cases h : i = j <;> simp [flipAt,h]

private theorem flip_false (x y : Word n) (i : Fin n) (hx : x i = true) (hy : y i = false) :
    ip x (flipAt i y) = !(ip x y) := by
  have he : (univ.filter fun j => x j && flipAt i y j) =
      insert i (univ.filter fun j => x j && y j) := by
    ext j
    by_cases h : i = j
    · subst j; simp [flipAt,hx,hy]
    · simp [flipAt,h,Ne.symm h]
  have hi : i ∉ (univ.filter fun j => x j && y j) := by simp [hy]
  unfold ip
  rw [he, card_insert_of_notMem hi]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

private theorem flip_ip (x y : Word n) (i : Fin n) (hx : x i = true) :
    ip x (flipAt i y) = !(ip x y) := by
  cases h : y i with
  | false => exact flip_false x y i hx h
  | true =>
    have he := flip_false x (flipAt i y) i hx (by simp [flipAt,h])
    rw [flip_twice] at he
    rw [he, Bool.not_not]

private theorem row_total (x : Word n) (c : ℝ) :
    (∑ y, if ip x y = false then c else 0) - (∑ y, if ip x y = true then c else 0) =
      if x = (fun _ => false) then side n * c else 0 := by
  by_cases h : x = (fun _ => false)
  · subst x
    simp [ip, side, Word]
  simp only [h, ↓reduceIte, sub_eq_zero]
  obtain ⟨i,hi⟩ : ∃ i, x i = true := by
    by_contra! h'
    exact h (funext fun i => Bool.eq_false_iff.mpr (h' i))
  let σ : Equiv.Perm (Word n) := ⟨flipAt i,flipAt i,flip_twice i,flip_twice i⟩
  rw [← Equiv.sum_comp σ (fun y => if ip x y = false then c else 0)]
  refine sum_congr rfl fun y _ => ?_
  change (if ip x (flipAt i y) = false then c else 0) = _
  rw [flip_ip _ _ _ hi]
  simp

theorem total_left (f : Word n → ℝ) :
    total false (fun x _ => f x) - total true (fun x _ => f x) =
      side n * f (fun _ => false) := by
  unfold total
  rw [← sum_sub_distrib]
  simp_rw [row_total]
  simp

theorem bias_eq (f : Word n → Word n → ℝ) :
    bias f = (total false f - total true f) / 4^n := by
  unfold bias mean total
  rw [← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun y _ => by cases hxy : ip x y <;> simp [hxy]

end
end QuantumCDS
end


-- Quantum/Reduction.lean

section

namespace QuantumCDS

open Finset

noncomputable section

variable {L R X Y U V : Type} [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V] {n : ℕ}

theorem mean_mono {f g : Word n → Word n → ℝ} (h : ∀ x y, f x y ≤ g x y) :
    mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => sum_le_sum fun y _ => h x y)
    (by positivity)

@[simp] theorem mean_const (n : ℕ) (c : ℝ) :
    mean (fun (_ _ : Word n) => c) = c := by
  unfold mean
  simp only [sum_const, card_univ, nsmul_eq_mul, Word, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_eq_iff (by positivity), show (4:ℝ) = 2*2 by norm_num, mul_pow]
  ring

theorem side_threshold {ε : ℝ} (he : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 ≤ n ∧ 1 / side n ≤ ε := by
  obtain ⟨m, hm⟩ := exists_nat_ge (1/ε)
  refine ⟨max 1 m, fun n hn => ⟨le_of_max_le_left hn, ?_⟩⟩
  have hs : (n : ℝ) ≤ side n := by
    unfold side
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  rw [div_le_iff₀ (side_pos n), mul_comm]
  exact (div_le_iff₀ he).mp (hm.trans ((Nat.cast_le.mpr (le_of_max_le_right hn)).trans hs))

end
end QuantumCDS
end


-- Quantum/Dimension.lean

section

namespace QuantumCDS

open Finset Compression

open scoped ComplexOrder

noncomputable section

theorem bias_lipschitz {n : ℕ} {f g : Word n → Word n → ℝ} {t : ℝ}
    (h : ∀ x y, |f x y - g x y| ≤ t) : |bias f - bias g| ≤ t := by
  have cmp (a b : Word n → Word n → ℝ) (hab : ∀ x y, |a x y - b x y| ≤ t) :
      bias a - bias b ≤ t := by
    let d := fun x y => (if ip x y then -a x y else a x y) -
      (if ip x y then -b x y else b x y)
    have he : bias a - bias b = mean d := by
      unfold bias mean d
      rw [← sub_div, ← sum_sub_distrib]
      simp only [sum_sub_distrib]
    rw [he, ← mean_const n t]
    apply mean_mono
    intro x y
    have hh := abs_sub_le_iff.mp (hab x y)
    unfold d
    split <;> linarith only [hh.1, hh.2]
  exact abs_sub_le_iff.mpr ⟨cmp f g h, cmp g f (fun x y => by
    rw [abs_sub_comm]; exact h x y)⟩

end
end QuantumCDS
end


-- Quantum/Output.lean

section

namespace QuantumCDS

noncomputable section

open Finset

variable {L R A B X Y U V : Type} [Fintype L] [Fintype R] [Fintype A] [Fintype B]
  [Fintype X] [Fintype Y] [Fintype U] [Fintype V] {n : ℕ}

open Matrix

open scoped ComplexOrder

namespace Output

def gram (z : A → ℂ) : Matrix A A ℂ := vecMulVec z (star z)

end Output
end
end QuantumCDS
end


-- Quantum/ChoiBasic.lean

section

namespace QuantumCDS.Choi

noncomputable section

open Matrix Finset

open scoped ComplexOrder MatrixOrder

abbrev Op (K : Type) := Matrix (Q × K) (Q × K) ℂ

variable {K : Type}

def block (Z : Op K) (s t : Q) : Matrix K K ℂ := Z.submatrix (s, ·) (t, ·)

def marginal (Z : Op K) : Matrix K K ℂ := block Z 0 0 + block Z 1 1

def includeAt (s : Q) (Z : Matrix K K ℂ) : Op K :=
  fun i j => if i.1 = s ∧ j.1 = s then Z i.2 j.2 else 0

theorem marginal_apply (Z : Op K) (i j : K) :
    marginal Z i j = ∑ s, Z (s,i) (s,j) := by
  rw [Fin.sum_univ_two]
  rfl

theorem marginal_add (Z Y : Op K) : marginal (Z + Y) = marginal Z + marginal Y := by
  ext i j
  simp only [marginal_apply, Matrix.add_apply, sum_add_distrib]

theorem marginal_includeAt (s : Q) (Z : Matrix K K ℂ) : marginal (includeAt s Z) = Z := by
  ext i j
  simp [marginal_apply, includeAt]

variable [Fintype K]

theorem factor {Z : Matrix K K ℂ} (h : 0 ≤ Z) : ∃ T : Matrix K K ℂ, Tᴴ * T = Z := by
  classical
  refine ⟨CFC.sqrt Z, ?_⟩
  rw [(CFC.sqrt_nonneg Z).posSemidef.isHermitian.eq, CFC.sqrt_mul_sqrt_self Z h]

theorem trace_nonneg {Z Y : Matrix K K ℂ} (hz : 0 ≤ Z) (hy : 0 ≤ Y) :
    0 ≤ (Z * Y).trace.re := by
  obtain ⟨T, rfl⟩ := factor hz
  rw [trace_mul_cycle, trace_mul_cycle]
  exact (Complex.le_def.mp (hy.posSemidef.mul_mul_conjTranspose_same T).trace_nonneg).1

theorem includeAt_nonneg (s : Q) {Z : Matrix K K ℂ} (hz : 0 ≤ Z) :
    0 ≤ includeAt s Z := by
  classical
  let T : Matrix (Q × K) K ℂ := of fun i j => if i.1 = s ∧ i.2 = j then 1 else 0
  have he : includeAt s Z = T * Z * Tᴴ := by
    ext i j
    by_cases hi : i.1 = s <;> by_cases hj : j.1 = s <;>
      simp [includeAt, Matrix.mul_apply, T, Matrix.conjTranspose_apply, hi, hj]
  rw [he]
  exact (hz.posSemidef.mul_mul_conjTranspose_same T).nonneg

end
end Choi
end QuantumCDS
end


-- Quantum/Choi.lean

section

namespace QuantumCDS.Choi

noncomputable section

open Matrix Finset

open scoped ComplexOrder MatrixOrder

variable {K E : Type} [Fintype K] [Fintype E]

private theorem sum_sq (v : K → ℂ) :
    ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ v := by
  simp only [dotProduct, Complex.ofReal_sum, Pi.star_apply, Complex.star_def,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]

private theorem sum_sq_mul (A : Matrix E K ℂ) (v : K → ℂ) :
    ((∑ i, ‖∑ j, A i j * v j‖ ^ 2 : ℝ) : ℂ) = star v ⬝ᵥ (Aᴴ * A) *ᵥ v := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  exact sum_sq (A *ᵥ v)

private def unstack (H : Matrix E (Q × K) ℂ) : Matrix (Q × E) K ℂ :=
  of fun i u => H i.2 (i.1,u)

omit [Fintype K] in
private theorem gram_unstack (H : Matrix E (Q × K) ℂ) :
    (unstack H)ᴴ * unstack H = marginal (Hᴴ * H) := by
  ext i j
  simp only [marginal_apply, Matrix.mul_apply, Fintype.sum_prod_type, unstack, of_apply,
    conjTranspose_apply]

def rows (d : Decoder K) : Matrix d.Env (Q × K) ℂ := of fun j i => d.op.amp (i.1,j) i.2

def choi (d : Decoder K) : Op K := (rows d)ᴴ * rows d

theorem choi_nonneg (d : Decoder K) : 0 ≤ choi d :=
  (posSemidef_conjTranspose_mul_self _).nonneg

variable [DecidableEq K]

theorem gram_iff (A : Matrix E K ℂ) :
    (∀ v : K → ℂ, ∑ i, ‖∑ j, A i j * v j‖ ^ 2 = ∑ j, ‖v j‖ ^ 2) ↔ Aᴴ * A = 1 := by
  constructor
  · intro h
    have he (v : K → ℂ) : star v ⬝ᵥ (Aᴴ * A) *ᵥ v = star v ⬝ᵥ v := by
      rw [← sum_sq_mul, h v, sum_sq]
    have hp := (posSemidef_conjTranspose_mul_self A).isHermitian
    have hi := (PosSemidef.one (n := K) (R := ℂ)).isHermitian
    refine le_antisymm (posSemidef_iff_dotProduct_mulVec.mpr ⟨hi.sub hp, ?_⟩)
      (posSemidef_iff_dotProduct_mulVec.mpr ⟨hp.sub hi, ?_⟩)
    all_goals
      intro v
      rw [sub_mulVec, dotProduct_sub, one_mulVec, he, sub_self]
  · intro h v
    apply Complex.ofReal_injective
    rw [sum_sq_mul, h, one_mulVec, sum_sq]

theorem choi_marginal (d : Decoder K) : marginal (choi d) = 1 := by
  rw [choi, ← gram_unstack]
  exact (gram_iff _).mp d.op.preserves

theorem of_marginal {W : Op K} (hw : 0 ≤ W) (hm : marginal W = 1) :
    ∃ d : Decoder K, choi d = W := by
  obtain ⟨H, rfl⟩ := factor hw
  have hh := (gram_unstack H).trans hm
  let d : Decoder K := ⟨Q × K, ⟨unstack H, (gram_iff _).mpr hh⟩⟩
  exact ⟨d,rfl⟩

end
end Choi
end QuantumCDS
end


-- Quantum/ChoiPair.lean

section

namespace QuantumCDS.Choi

noncomputable section

open Matrix

open scoped MatrixOrder ComplexOrder

variable {K : Type} [Fintype K]

def pair (X Y : Matrix K K ℂ) : ℝ := (X*Y).trace.re

theorem pair_comm (X Y : Matrix K K ℂ) : pair X Y = pair Y X :=
  congrArg Complex.re (trace_mul_comm X Y)

theorem pair_add (X Y Z : Matrix K K ℂ) : pair (X+Y) Z = pair X Z + pair Y Z := by
  rw [pair, add_mul, trace_add, Complex.add_re]; rfl

theorem pair_sub (X Y Z : Matrix K K ℂ) : pair (X-Y) Z = pair X Z - pair Y Z := by
  rw [pair, sub_mul, trace_sub, Complex.sub_re]; rfl

theorem pair_sub' (X Y Z : Matrix K K ℂ) : pair X (Y-Z) = pair X Y - pair X Z := by
  rw [pair, mul_sub, trace_sub, Complex.sub_re]; rfl

theorem pair_smul (r : ℝ) (X Y : Matrix K K ℂ) : pair (r • X) Y = r * pair X Y := by
  simp [pair, Matrix.smul_mul, trace_smul]

theorem pair_nonneg {X Y : Matrix K K ℂ} (hx : 0 ≤ X) (hy : 0 ≤ Y) : 0 ≤ pair X Y :=
  trace_nonneg hx hy

theorem pair_mono {X Y Z : Matrix K K ℂ} (hx : 0 ≤ X) (h : Y ≤ Z) :
    pair X Y ≤ pair X Z := by
  have hh := pair_nonneg hx (sub_nonneg.mpr h)
  rwa [pair_sub',sub_nonneg] at hh

variable [DecidableEq K]

theorem pair_one (X : Matrix K K ℂ) : pair X 1 = X.trace.re := by simp [pair]

end
end Choi
end QuantumCDS
end


-- Quantum/Uniform.lean

section

namespace QuantumCDS.Uniform

noncomputable section

open Matrix Choi Filter Finset MeasureTheory Set Topology

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A B I J : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]

def avg (f : ℝ → ℝ) (T : ℝ) := ∫ u in (T+1)⁻¹..(T+1), f u

end
end Uniform
end QuantumCDS
end


-- Quantum/Resolvent.lean

section

namespace QuantumCDS.Uniform

noncomputable section

open Matrix Choi Filter Finset MeasureTheory Set Topology

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K A B I J : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype I] [Fintype J]

abbrev Mat (K : Type) := Matrix K K ℂ

def rfun (u x : ℝ) : ℝ := (Real.sqrt (max x 0 + u))⁻¹

variable [DecidableEq K]

def rad (P : Mat K) (u : ℝ) := cfc (rfun u) P

theorem rad_eq {P : Mat K} (h : P.IsHermitian) (u : ℝ) :
    rad P u = h.eigenvectorUnitary.val *
      diagonal (fun i => (rfun u (h.eigenvalues i) : ℂ)) * h.eigenvectorUnitary.valᴴ := by
  rw [rad, h.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

end
end Uniform
end QuantumCDS
end


-- Quantum/Average.lean

section

namespace QuantumCDS.Uniform

noncomputable section

open Matrix Choi Filter Finset MeasureTheory Set Topology

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K A B I J : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype I] [Fintype J]

open Real

abbrev Good (f : ℝ → ℝ) := ContinuousOn f (Set.Ioi 0)

variable {T : ℝ} {f g : ℝ → ℝ}

theorem cutoff_order (hT : 0 ≤ T) : (T+1)⁻¹ ≤ T+1 := by
  have h : 1 ≤ T + 1 := by linarith
  exact (inv_le_one_of_one_le₀ h).trans h

theorem cutoff_positive (hT : 0 ≤ T) : Set.uIcc (T+1)⁻¹ (T+1) ⊆ Set.Ioi (0:ℝ) := by
  rw [Set.uIcc_of_le (cutoff_order hT)]
  exact fun _ h => lt_of_lt_of_le (by positivity) h.1

theorem cutoff_integrable (hT : 0 ≤ T) (hf : Good f) :
    IntervalIntegrable f volume (T+1)⁻¹ (T+1) :=
  (hf.mono (cutoff_positive hT)).intervalIntegrable

theorem avg_eq (hT : 0 ≤ T) (h : ∀ u, 0 < u → f u = g u) : avg f T = avg g T :=
  intervalIntegral.integral_congr (fun u hu => h u (cutoff_positive hT hu))

theorem avg_add (hT : 0 ≤ T) (hf : Good f) (hg : Good g) :
    avg (fun u => f u + g u) T = avg f T + avg g T :=
  intervalIntegral.integral_add (cutoff_integrable hT hf) (cutoff_integrable hT hg)

theorem avg_sub (hT : 0 ≤ T) (hf : Good f) (hg : Good g) :
    avg (fun u => f u - g u) T = avg f T - avg g T :=
  intervalIntegral.integral_sub (cutoff_integrable hT hf) (cutoff_integrable hT hg)

theorem avg_mul (a : ℝ) (f : ℝ → ℝ) (T : ℝ) :
    avg (fun u => a * f u) T = a * avg f T := intervalIntegral.integral_const_mul _ _

omit [Fintype I] in
theorem avg_sum {f : I → ℝ → ℝ} (s : Finset I) (hT : 0 ≤ T) (hf : ∀ i, Good (f i)) :
    avg (fun u => ∑ i ∈ s, f i u) T = ∑ i ∈ s, avg (f i) T :=
  intervalIntegral.integral_finsetSum (fun i _ => cutoff_integrable hT (hf i))

theorem cutoff_up : Tendsto (fun T : ℝ => T+1) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_id

theorem cutoff_down : Tendsto (fun T : ℝ => (T+1)⁻¹) atTop (𝓝 0) := cutoff_up.inv_tendsto_atTop

variable {a : ℝ}

theorem shift_log_good (ha : 0 ≤ a) : Good (fun u => log (a + u)) :=
  (continuousOn_const.add continuousOn_id).log fun _ h => (add_pos_of_nonneg_of_pos ha h).ne'

private theorem log_correction (ha : 0 ≤ a) :
    Tendsto (fun u => (a + u) * log (a + u) - (a + u) * log u) atTop (𝓝 a) := by
  have ht : Tendsto (fun u : ℝ => a + a*(a/u)) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add
      ((tendsto_const_nhds (x := a)).mul ((tendsto_const_nhds (x := a)).div_atTop (show Tendsto (fun u : ℝ => u) atTop atTop from tendsto_id)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    have hh := log_le_sub_one_of_pos (show 0 < u / (a+u) by positivity)
    rw [log_div hu.ne' (by positivity)] at hh
    have he := mul_le_mul_of_nonneg_left hh (show 0 ≤ a+u by positivity)
    rw [mul_sub (a+u) (u/(a+u)), mul_div_cancel₀ _ (by positivity : a+u ≠ 0)] at he
    linarith
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    have hh := log_le_sub_one_of_pos (show 0 < (a+u)/u by positivity)
    rw [log_div (by positivity) hu.ne', add_div, div_self hu.ne', add_sub_cancel_right] at hh
    have he := mul_le_mul_of_nonneg_left hh (show 0 ≤ a+u by positivity)
    rw [add_mul a u (a/u), mul_div_cancel₀ _ hu.ne'] at he
    linarith

theorem avg_log_limit (ha : 0 ≤ a) :
    Tendsto (fun T => avg (fun u => log (a+u)) T -
      ((T+1)*log (T+1) - (T+1)) - a * (1+log (T+1))) atTop (𝓝 (-(a*log a))) := by
  have h := (log_correction ha).comp cutoff_up
  have hd : Tendsto (fun T : ℝ => a+(T+1)⁻¹) atTop (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add cutoff_down
  have hh := (h.sub (continuous_mul_log.continuousAt.tendsto.comp hd)).sub
    ((tendsto_const_nhds (x := a)).sub cutoff_down)
  simp only [Function.comp_def, sub_zero, show a - a*log a - a = -(a * log a) by ring] at hh
  refine hh.congr' (Eventually.of_forall fun T => ?_)
  simp only [avg]
  rw [intervalIntegral.integral_comp_add_left, integral_log]
  ring

end
end Uniform
end QuantumCDS
end


-- Quantum/Radial.lean

section

namespace QuantumCDS.Uniform

noncomputable section

open Matrix Choi Filter Finset MeasureTheory Set Topology

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K A B I J : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype I] [Fintype J]

open Loss

variable [DecidableEq K] {P : Mat K}

def diagOf (h : P.IsHermitian) (f : K → ℝ) :=
  h.eigenvectorUnitary.val * D f * h.eigenvectorUnitary.valᴴ

theorem diag_self (h : P.IsHermitian) : diagOf h h.eigenvalues = P := by
  exact h.spectral_theorem.symm

theorem diag_one (h : P.IsHermitian) : diagOf h (fun _ => 1) = 1 := by
  have he : D (fun _ : K => 1) = 1 := by ext i j; simp [D, Matrix.one_apply, diagonal_apply]
  rw [diagOf, he, mul_one]
  exact h.eigenvectorUnitary.property.2

theorem diag_star (h : P.IsHermitian) (f : K → ℝ) : (diagOf h f)ᴴ = diagOf h f := by
  rw [diagOf, conjTranspose_mul, conjTranspose_mul, D_star, conjTranspose_conjTranspose, mul_assoc]

theorem diag_mul (h : P.IsHermitian) (f g : K → ℝ) :
    diagOf h f * diagOf h g = diagOf h (fun i => f i * g i) := by
  let V := h.eigenvectorUnitary.val
  have hv : Vᴴ * V = 1 := h.eigenvectorUnitary.property.1
  unfold diagOf
  rw [← D_mul, ← mul_assoc, ← mul_assoc, mul_assoc (V * D f) Vᴴ, hv, mul_one,
    mul_assoc V (D f)]

theorem diag_add (h : P.IsHermitian) (f g : K → ℝ) :
    diagOf h f + diagOf h g = diagOf h (fun i => f i + g i) := by
  rw [diagOf, diagOf, diagOf, ← D_add, Matrix.mul_add, Matrix.add_mul]

theorem diag_smul (h : P.IsHermitian) (r : ℝ) (f : K → ℝ) :
    r • diagOf h f = diagOf h (fun i => r * f i) := by
  have he : D (fun i => r * f i) = r • D f := by
    ext i j
    by_cases hij : i = j <;> simp [D, hij, Complex.real_smul]
  rw [diagOf, diagOf, he, Matrix.mul_smul, Matrix.smul_mul]

theorem diag_trace (h : P.IsHermitian) (f : K → ℝ) :
    (diagOf h f).trace = ((∑ i, f i : ℝ) : ℂ) := by
  have hv : h.eigenvectorUnitary.valᴴ * h.eigenvectorUnitary.val = 1 :=
    h.eigenvectorUnitary.property.1
  rw [diagOf, trace_mul_comm, ← Matrix.mul_assoc, hv, one_mul, D, trace_diagonal,
    Complex.ofReal_sum]

theorem diag_det (h : P.IsHermitian) (f : K → ℝ) :
    (diagOf h f).det = ((∏ i, f i : ℝ) : ℂ) := by
  have hv : h.eigenvectorUnitary.val * h.eigenvectorUnitary.valᴴ = 1 :=
    h.eigenvectorUnitary.property.2
  rw [diagOf, det_mul, det_mul, mul_right_comm, ← det_mul, hv, det_one, one_mul, D, det_diagonal,
    Complex.ofReal_prod]

theorem diag_nn (h : P.IsHermitian) (f : K → ℝ) (hf : ∀ i, 0 ≤ f i) : 0 ≤ diagOf h f :=
  ((Matrix.PosSemidef.diagonal (d := fun i => (f i : ℂ)) (fun i =>
    by exact ⟨hf i, rfl⟩)).mul_mul_conjTranspose_same _).nonneg

theorem trace_sum_eigs (h : P.IsHermitian) :
    P.trace.re = ∑ i, h.eigenvalues i := by
  conv_lhs => rw [← diag_self h, diag_trace, Complex.ofReal_re]

theorem rad_star (h : P.IsHermitian) (u : ℝ) : (rad P u)ᴴ = rad P u := by
  rw [rad_eq h]
  exact diag_star h (fun i => rfun u (h.eigenvalues i))

theorem diag_rad (h : P.IsHermitian) (u : ℝ) :
    rad P u = diagOf h (fun i => rfun u (h.eigenvalues i)) := rad_eq h _

theorem diag_shift (h : P.IsHermitian) (u : ℝ) :
    P + u • (1 : Mat K) = diagOf h (fun i => h.eigenvalues i + u) := by
  conv_lhs => rw [← diag_self h, ← diag_one h, diag_smul, diag_add]
  simp only [mul_one]

theorem rad_shift (h : 0 ≤ P) {u : ℝ} (hu : 0 < u) :
    rad P u * (P + u • (1 : Mat K)) * rad P u = 1 := by
  let e := h.posSemidef.isHermitian
  rw [diag_rad e, diag_shift e, diag_mul, diag_mul, ← diag_one e]
  congr 1
  funext i
  have hi : 0 ≤ e.eigenvalues i := h.posSemidef.eigenvalues_nonneg i
  rw [rfun, max_eq_left hi, mul_right_comm, ← sq, inv_pow, Real.sq_sqrt (by positivity),
    inv_mul_cancel₀ (by positivity)]

end
end Uniform
end QuantumCDS
end


-- Quantum/LogDet.lean

section

namespace QuantumCDS.Uniform

noncomputable section

open Matrix Choi Filter Finset MeasureTheory Set Topology

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {K A B I J : Type} [Fintype K] [Fintype A] [Fintype B] [Fintype I] [Fintype J]

variable [DecidableEq K] {P B' : Mat K}

def logDet (M : Mat K) : ℝ := Real.log ‖M.det‖

def shifted (P : Mat K) (u : ℝ) : ℝ := logDet (P + u • (1 : Mat K))

theorem logDet_diag (h : P.IsHermitian) (f : K → ℝ) (hf : ∀ i, 0 < f i) :
    logDet (diagOf h f) = ∑ i, Real.log (f i) := by
  rw [logDet, diag_det, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (prod_pos (fun i _ => hf i)), Real.log_prod (fun i _ => (hf i).ne')]

theorem shifted_formula (h : 0 ≤ P) {u : ℝ} (hu : 0 < u) :
    shifted P u = ∑ i, Real.log (h.posSemidef.isHermitian.eigenvalues i + u) := by
  rw [shifted, diag_shift h.posSemidef.isHermitian, logDet_diag]
  exact fun i => add_pos_of_nonneg_of_pos (h.posSemidef.eigenvalues_nonneg i) hu

theorem shifted_good (h : 0 ≤ P) : Good (shifted P) := by
  exact (continuousOn_finsetSum univ fun i _ =>
    shift_log_good (h.posSemidef.eigenvalues_nonneg i)).congr (fun _ hu => shifted_formula h hu)

theorem shifted_limit (h : 0 ≤ P) : Tendsto (fun T => avg (shifted P) T -
    Fintype.card K * ((T+1)*Real.log (T+1) - (T+1)) - P.trace.re * (1+Real.log (T+1)))
    atTop (𝓝 (Real.log 2 * entropy P)) := by
  have he : Real.log 2 * entropy P =
      ∑ i, -(h.posSemidef.isHermitian.eigenvalues i *
        Real.log (h.posSemidef.isHermitian.eigenvalues i)) := by
    rw [entropy, dif_pos h.posSemidef.isHermitian, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
    rw [Real.logb]
    field_simp
  rw [he,trace_sum_eigs h.posSemidef.isHermitian]
  refine (tendsto_finsetSum univ (fun i _ =>
    avg_log_limit (h.posSemidef.eigenvalues_nonneg i))).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  have hl := avg_eq hT (fun _ hu => shifted_formula h hu)
  rw [avg_sum univ hT (fun i => shift_log_good (h.posSemidef.eigenvalues_nonneg i))] at hl
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul, hl]
  ring

theorem entropy_limit (h : 0 ≤ P) (hb : 0 ≤ B') (ht : P.trace = B'.trace) :
    Tendsto (avg (fun u => shifted P u - shifted B' u)) atTop
      (𝓝 (Real.log 2 * (deficit B' - deficit P))) := by
  rw [deficit, deficit, show Real.logb 2 (Fintype.card K) - entropy B' -
    (Real.logb 2 (Fintype.card K) - entropy P) = entropy P - entropy B' by ring, mul_sub]
  refine ((shifted_limit h).sub (shifted_limit hb)).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  rw [avg_sub hT (shifted_good h) (shifted_good hb), ht]
  ring

theorem det_ne_of_shift (h : 0 ≤ P) {u : ℝ} (hu : 0 < u) : (P + u • (1 : Mat K)).det ≠ 0 := by
  rw [diag_shift h.posSemidef.isHermitian, diag_det]
  exact_mod_cast (prod_pos (s := univ) (fun i _ =>
    add_pos_of_nonneg_of_pos (h.posSemidef.eigenvalues_nonneg i) hu)).ne'

theorem logDet_ratio (h : 0 ≤ P) (hb : 0 ≤ B') {u : ℝ} (hu : 0 < u)
    (R : Mat K) (hr : R * (P + u • (1 : Mat K)) * R = 1) :
    shifted P u - shifted B' u = -logDet (R * (B' + u • (1 : Mat K)) * R) := by
  have he : R.det * (P + u • (1 : Mat K)).det * R.det = 1 := by
    rw [← det_mul, ← det_mul, hr, det_one]
  have hr' : R.det ≠ 0 := by
    intro hz
    simp [hz] at he
  have hP := det_ne_of_shift h hu
  have hB := det_ne_of_shift hb hu
  have he' := congrArg (fun z : ℂ => Real.log ‖z‖) he
  simp only [shifted, logDet, det_mul, norm_mul, norm_one, Real.log_one, Real.log_mul
    (mul_ne_zero (norm_ne_zero_iff.mpr hr') (norm_ne_zero_iff.mpr hP)) (norm_ne_zero_iff.mpr hr'),
    Real.log_mul (mul_ne_zero (norm_ne_zero_iff.mpr hr') (norm_ne_zero_iff.mpr hB))
      (norm_ne_zero_iff.mpr hr'), Real.log_mul (norm_ne_zero_iff.mpr hr') (norm_ne_zero_iff.mpr hP),
    Real.log_mul (norm_ne_zero_iff.mpr hr') (norm_ne_zero_iff.mpr hB)] at he' ⊢
  linarith

end
end Uniform
end QuantumCDS
end


-- Quantum/Helstrom.lean

section

namespace QuantumCDS

open Matrix Choi Finset

open scoped MatrixOrder ComplexOrder

variable {L R X Y U V : Type} [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V] {n : ℕ}

namespace Helstrom

theorem outcome_nonneg (d : Decoder U) (s : Q) : 0 ≤ block (choi d) s s :=
  ((choi_nonneg d).posSemidef.submatrix (s, ·)).nonneg

theorem outcome_le [DecidableEq U] (d : Decoder U) : block (choi d) 0 0 ≤ 1 :=
  (le_add_of_nonneg_right (outcome_nonneg d 1)).trans_eq (choi_marginal d)

theorem decoder_of_effect [DecidableEq U] (F : Matrix U U ℂ) (h : 0 ≤ F) (h' : F ≤ 1) :
    ∃ d : Decoder U, block (choi d) 0 0 = F := by
  let W := includeAt 0 F + includeAt 1 (1-F)
  have hw : 0 ≤ W := add_nonneg (includeAt_nonneg _ h) (includeAt_nonneg _ (sub_nonneg.mpr h'))
  have hm : marginal W = 1 := by
    rw [marginal_add, marginal_includeAt,marginal_includeAt,add_sub_cancel]
  obtain ⟨d,hd⟩ := of_marginal hw hm
  refine ⟨d,?_⟩
  rw [hd]
  ext i j
  simp [W,block,includeAt]

theorem gram_prob (d : Decoder U) (s : Q) (v : U → ℂ) :
    pair (Output.gram v) (block (choi d) s s) =
      ∑ j : d.Env, ‖∑ i, d.op.amp (s,j) i * v i‖ ^ 2 := by
  have he : (Output.gram v * block (choi d) s s).trace =
      ((∑ j : d.Env, ‖∑ i, d.op.amp (s,j) i * v i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Output.gram,vecMulVec_apply,
      Pi.star_apply,block,submatrix_apply,choi,rows,of_apply,conjTranspose_apply,
      Finset.mul_sum,Complex.ofReal_sum,Complex.sq_norm,← Complex.mul_conj,← Complex.star_def,
      star_sum, star_mul, Finset.sum_mul]
    conv_lhs => arg 2; ext i; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    ring
  rw [pair,he,Complex.ofReal_re]

private theorem wave_trace (e : BitEncoders n L R X Y U V) (x y : Word n) (s : Q)
    (v : Pure L R) : (∑ t, ∑ u, ‖e.wave v x y s t u‖ ^ 2) = 1 := by
  refine Eq.trans ?_ ((Compression.pair_preserves (e.a x s) (e.b y s) v.amp).trans v.normalized)
  simp only [Fintype.sum_prod_type, BitEncoders.wave, Compression.pair]
  exact sum_congr rfl fun _ _ => sum_comm

variable (w : Source L R) (e : BitEncoders n L R X Y U V) (x y : Word n)

theorem message_expand (s : Q) :
    bitMessage w e x y s = ∑ h, w.p h • ∑ t, Output.gram (e.wave (w.state h) x y s t) := by
  ext i j
  simp only [bitMessage,Matrix.sum_apply,Matrix.smul_apply,Complex.real_smul,Output.gram,
    vecMulVec_apply,Pi.star_apply]

theorem message_density (s : Q) : density (bitMessage w e x y s) := by
  rw [message_expand]
  refine ⟨posSemidef_sum _ fun h _ =>
    (posSemidef_sum _ fun _ _ => posSemidef_vecMulVec_self_star _).smul (w.nonneg h), ?_⟩
  have he (v : Pure L R) :
      (∑ t, Output.gram (e.wave v x y s t)).trace = 1 := by
    have hh := congrArg Complex.ofReal (wave_trace e x y s v)
    simp only [Complex.ofReal_sum,Complex.ofReal_one,← Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_conj_mul_self] at hh
    rw [trace_sum]
    simp only [Output.gram,trace_vecMulVec,dotProduct,Pi.star_apply,Complex.star_def]
    simpa only [mul_comm] using hh
  rw [trace_sum]
  simp only [trace_smul,he,Complex.real_smul,mul_one,← Complex.ofReal_sum,w.total,Complex.ofReal_one]

end Helstrom
end QuantumCDS
end


-- Quantum/Tests.lean

section

namespace QuantumCDS.Tests

noncomputable section

open Matrix

open scoped ComplexOrder MatrixOrder

variable {K : Type} [Fintype K] [DecidableEq K]

def mid (A B : Matrix K K ℂ) := (1/2 : ℝ) • (A + B)

def diff (A B : Matrix K K ℂ) := (1/2 : ℝ) • (A - B)

def pencil (A B : Matrix K K ℂ) (t : ℝ) := diff A B - t • mid A B

def mass (A B : Matrix K K ℂ) (t : ℝ) : ℝ :=
  if h : (pencil A B t).IsHermitian then ∑ i, max (h.eigenvalues i) 0 else 0

def count (A B : Matrix K K ℂ) (u t : ℝ) : ℝ :=
  if h : (pencil A B t).IsHermitian then ∑ i, if t * u < h.eigenvalues i then (1:ℝ) else 0
  else 0

def score (A B : Matrix K K ℂ) (t : ℝ) := mass A B t + mass B A t

def WeightedBound : Prop :=
  ∀ g : ℝ, 0 < g → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (L R X Y U V : Type) [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
      [Fintype U] [Fintype V] [DecidableEq L] [DecidableEq R] [DecidableEq U] [DecidableEq V]
      (w : Source L R) (e : BitEncoders n L R X Y U V) (t : ℝ), 0 < t → t < 1 →
      g ≤ |bias (fun x y => score (bitMessage w e x y 0) (bitMessage w e x y 1) t)| →
      c * Real.sqrt n ≤ shared w ∧ c * Real.sqrt n ≤ communication U V

end
end Tests
end QuantumCDS
end


-- Quantum/WeightedMass.lean

section

namespace QuantumCDS.Tests

noncomputable section

open Matrix Choi QuantumCDS.Uniform

open scoped MatrixOrder ComplexOrder

variable {K : Type} [Fintype K] [DecidableEq K] {A B : Matrix K K ℂ} {t : ℝ}

namespace Weighted

omit [DecidableEq K] in
private theorem herm (ha : density A) (hb : density B) (t : ℝ) :
    (pencil A B t).IsHermitian :=
  ((ha.1.isHermitian.sub hb.1.isHermitian).smul
    (by simp [IsSelfAdjoint] : IsSelfAdjoint (1/2:ℝ))).sub
    (((ha.1.isHermitian.add hb.1.isHermitian).smul
      (by simp [IsSelfAdjoint] : IsSelfAdjoint (1/2:ℝ))).smul
      (by simp [IsSelfAdjoint] : IsSelfAdjoint t))

theorem upper (ha : density A) (hb : density B) (t : ℝ) {F : Matrix K K ℂ}
    (hf : 0 ≤ F) (hf' : F ≤ 1) : pair (pencil A B t) F ≤ mass A B t := by
  let h := herm ha hb t
  let p := fun i => max (h.eigenvalues i) 0
  have hp := diag_nn h p (fun i => le_max_right _ _)
  have he : pencil A B t ≤ diagOf h p := by
    have hh := diag_nn h (fun i => p i - h.eigenvalues i)
      (fun _ => sub_nonneg.mpr (le_max_left _ _))
    apply le_trans (le_add_of_nonneg_right hh)
    conv_lhs => arg 1; rw [← diag_self h]
    rw [Uniform.diag_add]
    simp only [add_sub_cancel, le_refl]
  rw [pair_comm]
  refine (pair_mono hf he).trans ((pair_comm F _).trans_le ((pair_mono hp hf').trans_eq ?_))
  rw [pair_one, diag_trace, Complex.ofReal_re, mass, dif_pos h]

theorem attain (ha : density A) (hb : density B) (t : ℝ) :
    ∃ F : Matrix K K ℂ, 0 ≤ F ∧ F ≤ 1 ∧ pair (pencil A B t) F = mass A B t := by
  let h := herm ha hb t
  let f (i : K) : ℝ := if 0 < h.eigenvalues i then 1 else 0
  have hf (i : K) : f i ∈ Set.Icc (0:ℝ) 1 := by unfold f; split <;> simp
  refine ⟨diagOf h f, diag_nn h _ (fun i => (hf i).1), ?_, ?_⟩
  · have hn := diag_nn h (fun i => 1-f i) (fun i => sub_nonneg.mpr (hf i).2)
    apply le_trans (le_add_of_nonneg_right hn)
    rw [Uniform.diag_add]
    simpa only [add_sub_cancel] using (Uniform.diag_one h).le
  · have he : pencil A B t * diagOf h f = diagOf h (fun i => max (h.eigenvalues i) 0) := by
      conv_lhs => arg 1; rw [← diag_self h]
      rw [diag_mul]
      congr 1
      funext i
      unfold f
      split
      next h' => rw [mul_one, max_eq_left h'.le]
      next h' => rw [mul_zero, max_eq_right (not_lt.mp h')]
    rw [pair, he, diag_trace, Complex.ofReal_re, mass, dif_pos h]

end Weighted

theorem mass_le (ha : density A) (hb : density B) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    mass A B t ≤ (1-t)/2 := by
  obtain ⟨F,hF,hF',he⟩ := Weighted.attain ha hb t
  have hu := pair_mono ha.1.nonneg hF'
  rw [pair_one, ha.2, Complex.one_re] at hu
  have hl := pair_nonneg hb.1.nonneg hF
  rw [← he, pencil, diff, mid, pair_sub, pair_smul, pair_sub, pair_smul, pair_smul, pair_add]
  nlinarith [mul_nonneg (sub_nonneg.mpr ht'.le) (sub_nonneg.mpr hu), mul_nonneg ht.le hl]

end
end Tests
end QuantumCDS
end


-- Quantum/BitEntropy.lean

section

namespace QuantumCDS

open Matrix Finset

open scoped ComplexOrder

noncomputable section

namespace Selector

variable {I : Type} [Fintype I]

def duplicate (ρ : Matrix I I ℂ) : Matrix (I × Q) (I × Q) ℂ :=
  blockDiagonal fun _ : Q => (2 : ℂ)⁻¹ • ρ

variable [DecidableEq I] {ρ : Matrix I I ℂ}

/-- Sum a function over the eigenvalues using a supplied characteristic
polynomial. This avoids choosing an ordering of the repeated eigenvalues. -/
private theorem spectral_sum (h : ρ.IsHermitian) (a : I → ℝ)
    (hc : ρ.charpoly = (diagonal (fun i => (a i : ℂ))).charpoly) (f : ℝ → ℝ) :
    ∑ i, f (h.eigenvalues i) = ∑ i, f (a i) := by
  have hr := h.roots_charpoly_eq_eigenvalues
  rw [hc, charpoly_diagonal, Polynomial.roots_prod] at hr
  · simp only [Polynomial.roots_X_sub_C] at hr
    have hh := congrArg (fun m : Multiset ℂ => (m.map fun z => f z.re).sum) hr
    simp only [Multiset.bind_singleton, Multiset.map_map] at hh
    exact hh.symm
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

private theorem charpoly_duplicate (h : ρ.IsHermitian) :
    (duplicate ρ).charpoly =
    (diagonal (fun i : I × Q => ((h.eigenvalues i.1 / 2 : ℝ) : ℂ))).charpoly := by
  let W : Matrix I I ℂ := h.eigenvectorUnitary
  let d : I → ℂ := fun i => ((h.eigenvalues i / 2 : ℝ) : ℂ)
  have he : (2 : ℂ)⁻¹ • ρ = W * diagonal d * star W := by
    conv_lhs => rw [h.spectral_theorem, Unitary.conjStarAlgAut_apply,
      ← Matrix.smul_mul, ← Matrix.mul_smul]
    have hd : (2 : ℂ)⁻¹ • diagonal (RCLike.ofReal ∘ h.eigenvalues) = diagonal d := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [d, div_eq_mul_inv, mul_comm]
      · simp [hij]
    rw [hd]
  let B := blockDiagonal fun _ : Q => W
  let D := blockDiagonal fun _ : Q => diagonal d
  have hu : star B * B = 1 := by
    unfold B
    rw [Matrix.star_eq_conjTranspose, blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    have hw : Wᴴ * W = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
    simp only [hw]
    exact blockDiagonal_one
  have hm : duplicate ρ = B * D * star B := by
    unfold duplicate B D
    rw [Matrix.star_eq_conjTranspose, blockDiagonal_conjTranspose, ← blockDiagonal_mul,
      ← blockDiagonal_mul, he]
    rfl
  rw [hm, charpoly_mul_comm, ← mul_assoc, hu, one_mul]
  unfold D
  rw [blockDiagonal_diagonal]

private theorem term (t : ℝ) :
    -(t/2 * Real.logb 2 (t/2)) + -(t/2 * Real.logb 2 (t/2)) =
    -(t * Real.logb 2 t) + t := by
  by_cases ht : t = 0
  · simp [ht]
  rw [Real.logb_div ht (by norm_num), Real.logb_self_eq_one (by norm_num)]
  ring

theorem entropy_duplicate (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    entropy (duplicate ρ) = entropy ρ + 1 := by
  have hh : (duplicate ρ).IsHermitian := by
    have hh' : ((2 : ℂ)⁻¹ • ρ).IsHermitian :=
      hp.isHermitian.smul (by simp [IsSelfAdjoint])
    unfold IsHermitian duplicate
    rw [blockDiagonal_conjTranspose, hh'.eq]
  rw [entropy, dif_pos hh, entropy, dif_pos hp.isHermitian]
  rw [spectral_sum hh (fun i : I × Q => hp.isHermitian.eigenvalues i.1 / 2)
    (charpoly_duplicate hp.isHermitian) (fun t => -(t * Real.logb 2 t)), Fintype.sum_prod_type]
  simp only [Q, Fin.sum_univ_two, term, sum_add_distrib, spectrum_sum hp ht]

end Selector
end
end QuantumCDS
end


-- Quantum/BitSource.lean

section

namespace QuantumCDS.Selector

open Finset

noncomputable section

variable {L R : Type} [Fintype L] [Fintype R]

def coeff : ℂ := ↑(Real.sqrt (1/2))

theorem coeff_norm : ‖coeff‖ ^ 2 = 1/2 := by
  rw [coeff, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]

private theorem coeff_sq : coeff * star coeff = 2⁻¹ := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, coeff_norm]
  norm_num

def attach (v : Pure L R) : Pure (L × Q) (R × Q) where
  amp l r := if l.2 = r.2 then coeff * v.amp l.1 r.1 else 0
  normalized := by
    simp only [Fintype.sum_prod_type, apply_ite (fun x : ℂ => ‖x‖), norm_zero, ite_pow,
      zero_pow (by decide : 2 ≠ 0), Fintype.sum_ite_eq, norm_mul, mul_pow, coeff_norm]
    simp only [Q, Fin.sum_univ_two, ← mul_sum, sum_add_distrib, v.normalized]
    ring

def source (w : Source L R) : Source (L × Q) (R × Q) where
  count := w.count
  p := w.p
  nonneg := w.nonneg
  total := w.total
  state i := attach (w.state i)

theorem density_source (w : Source L R) (i j : L) (k l : R) (s t u v : Q) :
    (source w).density ((i,s),(k,t)) ((j,u),(l,v)) =
      if s = t ∧ u = v then (2 : ℂ)⁻¹ * w.density (i,k) (j,l) else 0 := by
  by_cases hs : s = t
  · by_cases hu : u = v
    · simp only [Source.density, source, attach, hs, hu, and_self, ↓reduceIte,
        star_mul, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [← coeff_sq]
      ring
    · simp [Source.density, source, attach, hu]
  · simp [Source.density, source, attach, hs]

theorem left_source (w : Source L R) : left (source w) = duplicate (left w) := by
  ext ⟨i,s⟩ ⟨j,u⟩
  simp only [left, duplicate, Matrix.blockDiagonal_apply, Matrix.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type, density_source]
  by_cases hs : s = u
  · subst u
    simp [mul_sum]
  · have h (t : Q) : ¬ (s = t ∧ u = t) := fun h => hs (h.1.trans h.2.symm)
    simp [hs, h]

theorem right_source (w : Source L R) : right (source w) = duplicate (right w) := by
  ext ⟨i,s⟩ ⟨j,u⟩
  simp only [right, duplicate, Matrix.blockDiagonal_apply, Matrix.smul_apply, smul_eq_mul,
    Fintype.sum_prod_type, density_source]
  by_cases hs : s = u
  · subst u
    simp [mul_sum]
  · have h (t : Q) : ¬ (t = s ∧ t = u) := fun h => hs (h.1.symm.trans h.2)
    simp [hs, h]

theorem shared_source [DecidableEq L] [DecidableEq R] (w : Source L R) :
    shared (source w) = shared w + 1 := by
  rw [shared, shared, left_source, right_source,
    entropy_duplicate (left_psd w) (left_trace w),
    entropy_duplicate (right_psd w) (right_trace w), min_add_add_right]

end
end Selector
end QuantumCDS
end


-- Quantum/BitChannels.lean

section

namespace QuantumCDS

open Finset

noncomputable section

namespace Selector

variable {L R X Y U V : Type} [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V] {n : ℕ}

def control (a : Q → Iso L X) : Iso (L × Q) (Q × X) where
  amp j i := if j.1 = i.2 then (a j.1).amp j.2 i.1 else 0
  preserves v := by
    rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type_right]
    refine sum_congr rfl fun s _ => ?_
    have h := (a s).preserves (fun l => v (l,s))
    simp only [Fintype.sum_prod_type, ite_mul, zero_mul, Fintype.sum_ite_eq]
    exact h

private def regroup (a : Iso L (Q × Y × V)) : Iso L ((Q × Y) × V) where
  amp j := a.amp (j.1.1,j.1.2,j.2)
  preserves v := by
    refine Eq.trans ?_ (a.preserves v)
    exact (Equiv.prodAssoc Q Y V).sum_comp (fun z => ‖∑ i, a.amp z i * v i‖ ^ 2)

def enc (e : BitEncoders n L R X Y U V) :
    Encoders n (L × Q) (R × Q) X (Q × Y) U V where
  a x := control (e.a x)
  b y := regroup (control (e.b y))

theorem wave_enc (e : BitEncoders n L R X Y U V) (x y : Word n) (v : Pure L R)
    (s : Q) (t : X) (r : Q) (z : Y) (u : U × V) :
    (enc e).wave (attach v) x y s (t,r,z) u =
      if s = r then coeff * e.wave v x y s (t,z) u else 0 := by
  simp only [Encoders.wave, encode, enc, control, regroup, attach,
    Fintype.sum_prod_type, ite_mul, zero_mul, Fintype.sum_ite_eq]
  by_cases hs : s = r
  · subst r
    simp only [↓reduceIte, BitEncoders.wave, mul_sum]
    exact sum_congr rfl fun l _ => sum_congr rfl fun r _ => by ring
  · simp [hs]

end Selector
end
end QuantumCDS
end


-- Quantum/WeightedSelector.lean

section

namespace QuantumCDS.Tests.Weighted

noncomputable section

open Matrix Choi Finset

variable {L R X Y U V : Type} [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V] {n : ℕ}

def weight (t : ℝ) (r s : Q) : ℝ :=
  let p := if r = 0 then (3-t)/4 else (1-t)/4
  if s = 0 then p else 1-p

variable {t : ℝ} (ht : 0 < t) (ht' : t < 1)

include ht ht' in
theorem weight_nonneg (r s : Q) : 0 ≤ weight t r s := by
  unfold weight
  dsimp only
  split_ifs <;> linarith

theorem weight_sum (t : ℝ) (r : Q) : ∑ s, weight t r s = 1 := by
  simp [Q, Fin.sum_univ_two, weight]

def coin (t : ℝ) (r s : Q) : ℂ := ↑(Real.sqrt (weight t r s))

include ht ht' in
theorem coin_norm (r s : Q) : ‖coin t r s‖ ^ 2 = weight t r s := by
  rw [coin, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (weight_nonneg ht ht' _ _)]

def flipReference (ht : 0 < t) (ht' : t < 1) (a : Iso L (Q × X × U)) :
    Iso L (Q × (Q × Q × X) × U) where
  amp j i := if j.1 = j.2.1.1 then
    coin t j.2.1.2.1 j.1 * a.amp (j.2.1.2.1,j.2.1.2.2,j.2.2) i else 0
  preserves v := by
    refine Eq.trans ?_ (a.preserves v)
    simp only [Fintype.sum_prod_type, ite_mul, zero_mul, mul_assoc, ← mul_sum, ← ite_sum_zero,
      apply_ite (fun x : ℂ => ‖x‖), norm_zero, ite_pow, zero_pow (by decide : 2 ≠ 0),
      norm_mul, mul_pow, coin_norm ht ht']
    simp only [sum_ite_eq, mem_univ, ite_true]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    simp only [← sum_mul, weight_sum, one_mul]

def enc (ht : 0 < t) (ht' : t < 1) (e : BitEncoders n L R X Y U V) :
    Encoders n (L × Q) (R × Q) (Q × Q × X) (Q × Y) U V where
  a x := flipReference ht ht' ((Selector.enc e).a x)
  b := (Selector.enc e).b

theorem wave (ht : 0 < t) (ht' : t < 1) (e : BitEncoders n L R X Y U V)
    (x y : Word n) (v : Pure L R) (s i r : Q) (a : X) (q : Q) (b : Y) (u : U × V) :
    (enc ht ht' e).wave (Selector.attach v) x y s ((i,r,a),q,b) u =
      if s = i then if r = q then
        coin t r i * (Selector.coeff * e.wave v x y r (a,b) u) else 0 else 0 := by
  by_cases hs : s = i
  · subst s
    have he : (enc ht ht' e).wave (Selector.attach v) x y i ((i,r,a),q,b) u =
        coin t r i * (Selector.enc e).wave (Selector.attach v) x y r (a,q,b) u := by
      simp only [Encoders.wave, encode, enc, flipReference, ↓reduceIte, mul_sum, mul_assoc]
    rw [he, Selector.wave_enc]
    simp [mul_ite]
  · simp [Encoders.wave, encode, enc, flipReference, hs]

variable (e : BitEncoders n L R X Y U V) (x y : Word n) (d : Decoder (U × V))

theorem contracted (ht : 0 < t) (ht' : t < 1) (v : Pure L R) (i r q : Q)
    (a : X) (b : Y) (j : d.Env) :
    ‖∑ s, ∑ u, d.op.amp (s,j) u *
      (enc ht ht' e).wave (Selector.attach v) x y s ((i,r,a),q,b) u‖ ^ 2 =
    if r = q then weight t r i * (1/2 *
      ‖∑ u, d.op.amp (i,j) u * e.wave v x y r (a,b) u‖ ^ 2) else 0 := by
  by_cases hr : r = q
  · have he : (∑ s, ∑ u, d.op.amp (s,j) u *
        (enc ht ht' e).wave (Selector.attach v) x y s ((i,r,a),q,b) u) =
      coin t r i * (Selector.coeff * ∑ u, d.op.amp (i,j) u * e.wave v x y r (a,b) u) := by
      simp only [wave, hr, ↓reduceIte, mul_ite, mul_zero, ← ite_sum_zero, sum_ite_eq',
        mem_univ, mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [he, if_pos hr, norm_mul, mul_pow, coin_norm ht ht', norm_mul, mul_pow,
      Selector.coeff_norm]
  · simp [wave, hr]

theorem pure_score (ht : 0 < t) (ht' : t < 1) (v : Pure L R) :
    QuantumCDS.score ((enc ht ht' e).wave (Selector.attach v) x y) d =
      (∑ i, ∑ r, weight t r i * ∑ z : X × Y, ∑ j : d.Env,
        ‖∑ u, d.op.amp (i,j) u * e.wave v x y r z u‖ ^ 2) / 4 := by
  unfold QuantumCDS.score
  have hc := contracted e x y d ht ht' v
  simp only [Fintype.sum_prod_type] at hc
  simp only [Fintype.sum_prod_type, hc, ← ite_sum_zero, sum_ite_eq, mem_univ, ite_true]
  simp only [mul_sum, sum_div, mul_div_assoc]
  refine sum_congr rfl fun i _ => sum_congr rfl fun r _ =>
    sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun j _ => ?_
  ring

theorem recover_pair (ht : 0 < t) (ht' : t < 1) (w : Source L R) :
    recover (Selector.source w) (enc ht ht' e) x y d =
      (∑ i, ∑ r, weight t r i * pair (bitMessage w e x y r) (block (choi d) i i)) / 4 := by
  simp only [recover, Selector.source, pure_score, ← mul_div_assoc, ← sum_div]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [Helstrom.message_expand, pair, Matrix.sum_mul, trace_sum, Complex.re_sum, mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [Matrix.smul_mul, trace_smul, Complex.real_smul, Complex.re_ofReal_mul, Matrix.sum_mul,
    trace_sum, Complex.re_sum, mul_left_comm]
  simp only [← mul_sum]
  exact congrArg (w.p h * ·) (congrArg (weight t r i * ·)
    (sum_congr rfl fun z _ => (Helstrom.gram_prob d i (e.wave (w.state h) x y r z)).symm))

end
end Weighted
end Tests
end QuantumCDS
end


-- Quantum/Weighted.lean

section

namespace QuantumCDS.Tests

noncomputable section

open Matrix Choi Finset

open scoped MatrixOrder ComplexOrder

variable {L R X Y U V : Type} [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V] {n : ℕ} {t : ℝ}

namespace Weighted

def reverse (e : BitEncoders n L R X Y U V) : BitEncoders n L R X Y U V where
  a x s := e.a x (if s = 0 then 1 else 0)
  b y s := e.b y (if s = 0 then 1 else 0)

variable (w : Source L R) (e : BitEncoders n L R X Y U V)

theorem reverse_message (x y : Word n) (s : Q) :
    bitMessage w (reverse e) x y s = bitMessage w e x y (if s = 0 then 1 else 0) := rfl

variable [DecidableEq U] [DecidableEq V]

theorem formula (ht : 0 < t) (ht' : t < 1) (x y : Word n) (d : Decoder (U × V)) :
    recover (Selector.source w) (enc ht ht' e) x y d =
      (1 + t/2 + pair (pencil (bitMessage w e x y 0) (bitMessage w e x y 1) t)
        (block (choi d) 0 0)) / 4 := by
  have hh : block (choi d) 1 1 = 1 - block (choi d) 0 0 :=
    eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (choi_marginal d))
  rw [recover_pair, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hh,
    pair_sub', pair_sub', pair_one, pair_one,
    (Helstrom.message_density w e x y 0).2, (Helstrom.message_density w e x y 1).2,
    Complex.one_re, pencil, diff, mid, pair_sub, pair_smul, pair_sub, pair_smul, pair_smul,
    pair_add]
  norm_num [weight]
  ring

theorem optimum (ht : 0 < t) (ht' : t < 1) (x y : Word n) :
    optimal (Selector.source w) (enc ht ht' e) x y =
      (1 + t/2 + mass (bitMessage w e x y 0) (bitMessage w e x y 1) t) / 4 := by
  have ha := Helstrom.message_density w e x y 0
  have hb := Helstrom.message_density w e x y 1
  have hmax : ∀ a ∈ Set.range (recover (Selector.source w) (enc ht ht' e) x y),
      a ≤ (1 + t/2 + mass (bitMessage w e x y 0) (bitMessage w e x y 1) t) / 4 := by
    rintro _ ⟨d,rfl⟩
    rw [formula]
    exact div_le_div_of_nonneg_right (add_le_add_right
      (upper ha hb t (Helstrom.outcome_nonneg d 0) (Helstrom.outcome_le d)) _) (by norm_num)
  obtain ⟨F,hF,hF',he⟩ := attain ha hb t
  obtain ⟨d,hd⟩ := Helstrom.decoder_of_effect F hF hF'
  refine le_antisymm (csSup_le ⟨_,d,rfl⟩ hmax)
    (le_trans ?_ (le_csSup ⟨_,hmax⟩ (Set.mem_range_self d)))
  rw [formula, hd, he]

theorem both (ht : 0 < t) (ht' : t < 1) (x y : Word n) :
    score (bitMessage w e x y 0) (bitMessage w e x y 1) t =
      4 * (optimal (Selector.source w) (enc ht ht' e) x y +
        optimal (Selector.source w) (enc ht ht' (reverse e)) x y) - (2+t) := by
  rw [score, optimum, optimum, reverse_message, reverse_message]
  norm_num
  ring

private theorem affine (f g : Word n → Word n → ℝ) (a : ℝ) :
    bias (fun x y => 4 * (f x y + g x y) - a) =
      4 * (bias f + bias g) - a / side n := by
  have hc : bias (fun _ _ : Word n => a) = a / side n := by
    rw [bias_eq, total_left (fun _ => a), ← side_sq]
    have := side_pos n
    field_simp
  have he (x y : Word n) :
      (if ip x y then -(4 * (f x y + g x y) - a) else 4 * (f x y + g x y) - a) =
        4 * ((if ip x y then -f x y else f x y) +
          (if ip x y then -g x y else g x y)) - (if ip x y then -a else a) := by
    split <;> ring
  rw [← hc]
  simp only [bias, mean, he, sum_sub_distrib, ← mul_sum, sum_add_distrib]
  ring

theorem one_large (ht : 0 < t) (ht' : t < 1) {g : ℝ} (hs : 1 / side n ≤ g/6)
    (h : g ≤ |bias (fun x y => score (bitMessage w e x y 0) (bitMessage w e x y 1) t)|) :
    ∃ e' : BitEncoders n L R X Y U V,
      g/16 ≤ |bias (optimal (Selector.source w) (enc ht ht' e'))| := by
  simp_rw [both w e ht ht'] at h
  rw [affine] at h
  have hsmall : |(2+t) / side n| ≤ g/2 := by
    rw [abs_of_pos (div_pos (by linarith) (side_pos n))]
    have hp := div_le_div_of_nonneg_right (show 2+t ≤ 3 by linarith) (side_pos n).le
    rw [show (3:ℝ) / side n = 3 * (1 / side n) by ring] at hp
    linarith
  by_contra! hbad
  have hbound := le_trans h (abs_sub _ _)
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)] at hbound
  have hu := abs_add_le (bias (optimal (Selector.source w) (enc ht ht' e)))
    (bias (optimal (Selector.source w) (enc ht ht' (reverse e))))
  linarith [hbad e, hbad (reverse e)]

end Weighted

theorem weighted_bound (main : LocalBound) : WeightedBound := by
  intro g hg
  obtain ⟨c,hc,m,H⟩ := main (g/16) (by positivity)
  obtain ⟨k,hk⟩ := exists_nat_ge ((2/c)^2)
  obtain ⟨j,hj⟩ := side_threshold (ε := g/6) (by positivity)
  refine ⟨c/2, by positivity, max j (max m k), ?_⟩
  intro n hn L R X Y U V _ _ _ _ _ _ _ _ _ _ w e t ht ht' h
  obtain ⟨hnj,hnmk⟩ := max_le_iff.mp hn
  obtain ⟨hnm,hnk⟩ := max_le_iff.mp hnmk
  obtain ⟨e',hgap⟩ := Weighted.one_large w e ht ht' (hj n hnj).2 h
  obtain ⟨hs,hm⟩ := H n hnm (L × Q) (R × Q) (Q × Q × X) (Q × Y) U V
    (Selector.source w) (Weighted.enc ht ht' e') hgap
  rw [Selector.shared_source] at hs
  have hroot : 2/c ≤ Real.sqrt n := by
    have hsq := hk.trans (Nat.cast_le.mpr hnk)
    nlinarith [Real.sqrt_nonneg (n : ℝ), Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  have htwo := (div_le_iff₀ hc).mp hroot
  constructor <;> linarith

end
end Tests
end QuantumCDS
end


-- Quantum/LayerBias.lean

section

namespace QuantumCDS.Tests

open MeasureTheory Set

variable {n : ℕ}

private theorem bias_mul (f : Word n → Word n → ℝ) (c : ℝ) :
    bias (fun x y => f x y * c) = bias f * c := by
  have h (x y : Word n) : (if ip x y then -(f x y * c) else f x y * c) =
      (if ip x y then -f x y else f x y) * c := by
    split <;> simp
  simp only [bias, mean, h, div_mul_eq_mul_div, Finset.sum_mul]

private theorem bias_integral (f : Word n → Word n → ℝ → ℝ)
    (hf : ∀ x y, IntegrableOn (f x y) (Ioo 0 1)) :
    IntegrableOn (fun t => bias fun x y => f x y t) (Ioo 0 1) ∧
    (∫ t in Ioo (0 : ℝ) 1, bias fun x y => f x y t) =
      bias (fun x y => ∫ t in Ioo (0 : ℝ) 1, f x y t) := by
  let a := fun x y t => if ip x y then -f x y t else f x y t
  have ha (x y : Word n) : IntegrableOn (a x y) (Ioo 0 1) := by
    by_cases h : ip x y = true
    · simp only [a, h, ↓reduceIte]
      exact (hf x y).neg
    · simpa [a, h] using hf x y
  have hr (x : Word n) : IntegrableOn (fun t => ∑ y, a x y t) (Ioo 0 1) :=
    integrable_finsetSum _ fun y _ => ha x y
  refine ⟨(integrable_finsetSum _ fun x _ => hr x).div_const _, ?_⟩
  unfold bias mean
  rw [integral_div, integral_finsetSum _ (fun x _ => hr x)]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ (fun y _ => ha x y)]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : ip x y = true <;> simp [a, h, integral_neg]

private theorem small_integral {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1 / 2)
    (b : ℝ → ℝ) (hi : IntegrableOn b (Ioo 0 1))
    (hb : ∀ t ∈ Ioo (0 : ℝ) 1, |b t| ≤ 1)
    (hs : ∀ t ∈ Ioo (0 : ℝ) 1, |b t * (1 - t^2)| < δ^2) :
    |∫ t in Ioo (0 : ℝ) 1, b t| ≤ 2 * δ := by
  have h₀ : 0 ≤ 1 - δ := by linarith
  have h₁ : 1 - δ < 1 := by linarith
  have left (t : ℝ) (ht : t ∈ Ioc 0 (1 - δ)) : ‖b t‖ ≤ δ := by
    have ht' := Ioc_subset_Ioo_right h₁ ht
    have hw : δ ≤ 1 - t^2 := by nlinarith [ht.1, ht.2, ht'.2]
    have h := hs t ht'
    rw [abs_mul, abs_of_pos (hd.trans_le hw), sq δ] at h
    rw [Real.norm_eq_abs]
    exact le_of_mul_le_mul_right
      ((mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans h.le) hd
  have right (t : ℝ) (ht : t ∈ Ioo (1 - δ) 1) : ‖b t‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact hb t (Ioo_subset_Ioo_left h₀ ht)
  have hl := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioc_lt_top left
  have hr := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioo_lt_top right
  rw [Real.norm_eq_abs, Real.volume_real_Ioc_of_le h₀] at hl
  rw [Real.norm_eq_abs, Real.volume_real_Ioo_of_le h₁.le] at hr
  have dis : Disjoint (Ioc 0 (1 - δ)) (Ioo (1 - δ) 1) :=
    Set.disjoint_left.mpr fun _ l r => (not_lt.mpr l.2) r.1
  rw [← Ioc_union_Ioo_eq_Ioo h₀ h₁, setIntegral_union dis measurableSet_Ioo
    (hi.mono_set (Ioc_subset_Ioo_right h₁)) (hi.mono_set (Ioo_subset_Ioo_left h₀))]
  refine (abs_add_le _ _).trans ?_
  nlinarith only [hl, hr, sq_nonneg δ]

/-- A fixed bias in bits gives a fixed bias at one weighted threshold. -/
theorem extract (g : ℝ) (hg : 0 < g) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ) (I : Word n → Word n → ℝ) (f : Word n → Word n → ℝ → ℝ),
      (∀ x y, IntegrableOn (f x y) (Ioo 0 1)) →
      (∀ x y, ∀ t ∈ Ioo (0 : ℝ) 1, |f x y t| ≤ 1) →
      (∀ x y, Real.log 2 * I x y = ∫ t in Ioo (0 : ℝ) 1, f x y t) →
      g ≤ |bias I| →
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ε ≤ |bias (fun x y => f x y t * (1 - t^2))| := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let δ := min (1 / 2) (g * Real.log 2 / 4)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ^2, by positivity, ?_⟩
  intro n I f hi hb hI hgap
  obtain ⟨hint, heq⟩ := bias_integral f hi
  have hunit (t : ℝ) (ht : t ∈ Ioo 0 1) : |bias fun x y => f x y t| ≤ 1 := by
    have h := bias_lipschitz (f := fun x y => f x y t) (g := fun _ _ => 0) (t := 1)
      (fun x y => by simpa using hb x y t ht)
    have hz : bias (n := n) (fun _ _ => 0) = 0 := by simp [bias, mean]
    rwa [hz, sub_zero] at h
  by_contra! hsmall
  have h := small_integral hd (min_le_left _ _) _ hint hunit (fun t ht => by
    rw [← bias_mul]
    exact hsmall t ht.1 ht.2)
  have hmul (x y : Word n) : (∫ t in Ioo (0 : ℝ) 1, f x y t) = I x y * Real.log 2 := by
    rw [← hI, mul_comm]
  simp only [heq, hmul, bias_mul, abs_mul, abs_of_pos hlog] at h
  have hd' : δ ≤ g * Real.log 2 / 4 := min_le_right _ _
  linarith only [h, hd, hd', mul_le_mul_of_nonneg_right hgap hlog.le]

end Tests
end QuantumCDS
end


-- Quantum/Layer.lean

section

namespace QuantumCDS.Tests

open Filter Function MeasureTheory Set Topology

noncomputable section

/-- The first grid point strictly to the right of a positive cutoff. -/
private def nextGrid (n : ℕ) (u : ℝ) : ℝ :=
  (⌊u * (n + 1 : ℝ)⌋₊ + 1 : ℝ) / (n + 1 : ℝ)

private theorem nextGrid_tendsto {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n => nextGrid n u) atTop (𝓝[>] u) := by
  have hlo (n : ℕ) : u < nextGrid n u :=
    (lt_div_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr (Nat.lt_floor_add_one _)
  have hhi (n : ℕ) : nextGrid n u ≤ u + 1 / (n + 1 : ℝ) := by
    rw [nextGrid, div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  have ht : Tendsto (fun n : ℕ => u + 1 / (n + 1 : ℝ)) atTop (𝓝 u) := by
    simpa using (tendsto_const_nhds (x := u)).add tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => (hlo n).le) hhi, Eventually.of_forall hlo⟩

private theorem measurable_layers (F : ℝ → ℝ → ℝ)
    (hR : ∀ u t, 0 < u → t ∈ Ioo (0 : ℝ) 1 → ∀ᶠ v in 𝓝[>] u, F v t = F u t)
    (hf : ∀ u, 0 < u → IntegrableOn (F u) (Ioo 0 1)) :
    AEStronglyMeasurable (uncurry F)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo 0 1))) := by
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n p => F (nextGrid n p.1) p.2) ?_ ?_
  · intro n
    have eval : Measurable (fun z : (ℕ → ℝ) × ℕ => z.1 z.2) :=
      measurable_from_prod_countable_left fun k => measurable_pi_apply k
    have rows : AEMeasurable (fun t (k : ℕ) => F ((k + 1 : ℝ) / (n + 1 : ℝ)) t)
        (volume.restrict (Ioo 0 1)) :=
      aemeasurable_pi_iff.mpr fun k => (hf _ (by positivity)).integrable.aemeasurable
    have index : Measurable (fun p : ℝ × ℝ => ⌊p.1 * (n + 1 : ℝ)⌋₊) :=
      (measurable_fst.mul_const _).nat_floor
    exact (eval.comp_aemeasurable (rows.comp_snd.prodMk index.aemeasurable)).aestronglyMeasurable
  · rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p hp
    exact tendsto_const_nhds.congr' (((nextGrid_tendsto hp.1).eventually
      (hR _ _ hp.1 hp.2)).mono fun _ hn => hn.symm)

private theorem avg_limit {G : ℝ → ℝ} (hg : IntegrableOn G (Ioi 0)) :
    Tendsto (Uniform.avg G) atTop (𝓝 (∫ u in Ioi (0 : ℝ), G u)) := by
  have hc : AECover (volume.restrict (Ioi (0 : ℝ))) atTop
      (fun T : ℝ => Ioi (T + 1)⁻¹ ∩ Iic (T + 1)) :=
    (aecover_Ioi_of_Ioi Uniform.cutoff_down).inter (aecover_Iic Uniform.cutoff_up)
  refine (hc.integral_tendsto_of_countably_generated hg).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  have hsub : Ioc (T + 1)⁻¹ (T + 1) ⊆ Ioi (0 : ℝ) :=
    fun _ hu => lt_trans (by positivity) hu.1
  rw [Uniform.avg, intervalIntegral.integral_of_le (Uniform.cutoff_order hT),
    Ioi_inter_Iic, Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub]

/-- Integrate first in the layer parameter or first in the cutoff.
The bound on the integral of each layer gives a finite integral over the product. -/
theorem layer_swap (F : ℝ → ℝ → ℝ) (G H : ℝ → ℝ)
    (h0 : ∀ u t, 0 < u → t ∈ Ioo (0 : ℝ) 1 → 0 ≤ F u t)
    (hR : ∀ u t, 0 < u → t ∈ Ioo (0 : ℝ) 1 → ∀ᶠ v in 𝓝[>] u, F v t = F u t)
    (hG : ∀ u, 0 < u → IntegrableOn (F u) (Ioo 0 1) ∧ (∫ t in Ioo (0 : ℝ) 1, F u t) = G u)
    (hH : ∀ t, t ∈ Ioo (0 : ℝ) 1 → IntegrableOn (fun u => F u t) (Ioi 0) ∧
      (∫ u in Ioi (0 : ℝ), F u t) = H t)
    (hbound : ∀ t, t ∈ Ioo (0 : ℝ) 1 → H t ≤ 1) :
    IntegrableOn H (Ioo 0 1) ∧ Tendsto (Uniform.avg G) atTop (𝓝 (∫ t in Ioo (0 : ℝ) 1, H t)) := by
  have hm := measurable_layers F hR (fun u hu => (hG u hu).1)
  have hi : Integrable (uncurry F)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo 0 1))) := by
    refine (integrable_prod_iff' hm).mpr ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (hH t ht).1
    · refine (integrable_const (1 : ℝ)).mono' hm.norm.prod_swap.integral_prod_right' ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      apply le_trans _ (hbound t ht)
      rw [← (hH t ht).2]
      apply le_of_eq
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact Real.norm_of_nonneg (h0 u t hu ht)
  have hg : (fun u => ∫ t in Ioo (0 : ℝ) 1, F u t) =ᵐ[volume.restrict (Ioi 0)] G :=
    (ae_restrict_mem measurableSet_Ioi).mono fun u hu => (hG u hu).2
  have hh : (fun t => ∫ u in Ioi (0 : ℝ), F u t) =ᵐ[volume.restrict (Ioo 0 1)] H :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht => (hH t ht).2
  refine ⟨hi.integral_prod_right.congr hh, ?_⟩
  rw [← integral_congr_ae hh, ← integral_integral_swap hi, integral_congr_ae hg]
  exact avg_limit (hi.integral_prod_left.congr hg)

end
end Tests
end QuantumCDS
end


-- Quantum/Pencil.lean

section

namespace QuantumCDS.Tests

noncomputable section

open Matrix Choi QuantumCDS.Uniform Loss

open scoped ComplexOrder MatrixOrder

variable {K : Type} [Fintype K] [DecidableEq K]

/-- On the positive coordinates of the left diagonal, the transported
positive part of the right diagonal has full rank. -/
private theorem positive_count_le {f g : K → ℝ} (M : Mat K)
    (h : D f = M * D g * Mᴴ) :
    Fintype.card {i // 0 < f i} ≤ Fintype.card {i // 0 < g i} := by
  let e : {i // 0 < f i} → K := Subtype.val
  let p := fun i => max (g i) 0
  let q := fun i => p i - g i
  have hp : D p = D g + D q := by
    rw [D_add]
    simp [q]
  have hq : (D q).PosSemidef := PosSemidef.diagonal fun i =>
    Complex.le_def.mpr ⟨sub_nonneg.mpr (le_max_left (g i) 0), rfl⟩
  have hf : ((D f).submatrix e e).PosDef := by
    rw [D, submatrix_diagonal _ _ Subtype.val_injective]
    exact PosDef.diagonal fun i => Complex.lt_def.mpr ⟨i.property, rfl⟩
  have hd : ((M * D p * Mᴴ).submatrix e e).PosDef := by
    rw [hp, Matrix.mul_add, Matrix.add_mul, ← h]
    exact hf.add_posSemidef ((hq.mul_mul_conjTranspose_same M).submatrix e)
  calc
    _ = ((M * D p * Mᴴ).submatrix e e).rank := (rank_of_isUnit _ hd.isUnit).symm
    _ ≤ (M * D p * Mᴴ).rank := rank_submatrix_le _ _ _
    _ ≤ (M * D p).rank := rank_mul_le_left _ _
    _ ≤ (D p).rank := rank_mul_le_right _ _
    _ = _ := by
      rw [D, rank_diagonal]
      apply Fintype.card_congr
      refine Equiv.subtypeEquivRight fun i => ?_
      rw [Complex.ofReal_ne_zero]
      rw [ne_comm, ← (show 0 ≤ p i from le_max_right _ _).lt_iff_ne]
      simp [p]

variable {X Y : Mat K}

private theorem positive_count_diag_le (hx : X.IsHermitian) (hy : Y.IsHermitian)
    (f g : K → ℝ) (R : Mat K) (h : diagOf hx f = R * diagOf hy g * Rᴴ) :
    Fintype.card {i // 0 < f i} ≤ Fintype.card {i // 0 < g i} := by
  let U := hx.eigenvectorUnitary.val
  let V := hy.eigenvectorUnitary.val
  have hu : Uᴴ * U = 1 := hx.eigenvectorUnitary.property.1
  apply positive_count_le (Uᴴ * R * V)
  have he : D f = Uᴴ * diagOf hx f * U := by
    change D f = Uᴴ * (U * D f * Uᴴ) * U
    rw [← mul_assoc Uᴴ, ← mul_assoc Uᴴ U, hu, one_mul, mul_assoc (D f), hu, mul_one]
  rw [he, h, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [diagOf, V, mul_assoc]

/-- Sylvester's law of inertia in two chosen orthonormal bases. -/
private theorem positive_count_eq (hx : X.IsHermitian) (hy : Y.IsHermitian)
    (f g : K → ℝ) (R L : Mat K) (hl : L * R = 1)
    (h : diagOf hx f = R * diagOf hy g * Rᴴ) :
    (∑ i, if 0 < f i then (1:ℝ) else 0) = ∑ i, if 0 < g i then (1:ℝ) else 0 := by
  rw [Finset.sum_boole, Finset.sum_boole, ← Fintype.card_subtype, ← Fintype.card_subtype]
  congr 1
  refine le_antisymm (positive_count_diag_le hx hy f g R h)
    (positive_count_diag_le hy hx g f L ?_)
  rw [h, ← mul_assoc, ← mul_assoc, hl, one_mul, mul_assoc, ← conjTranspose_mul, hl,
    conjTranspose_one, mul_one]

private theorem diag_sub_const (hx : X.IsHermitian) (f : K → ℝ) (t : ℝ) :
    diagOf hx (fun i => f i - t) = diagOf hx f - t • (1 : Mat K) := by
  conv_rhs => rw [sub_eq_add_neg, ← neg_smul, ← diag_one hx, Uniform.diag_smul, Uniform.diag_add]
  simp [sub_eq_add_neg]

/-- Count a single signed tail, after translating each spectrum by its threshold. -/
private theorem tail_count (hx : X.IsHermitian) (hy : Y.IsHermitian)
    (f : K → ℝ) (t u : ℝ) (R L : Mat K) (hl : L * R = 1)
    (h : diagOf hx f - t • (1 : Mat K) = R * (Y - (t*u) • (1 : Mat K)) * Rᴴ) :
    (∑ i, if t * u < hy.eigenvalues i then (1:ℝ) else 0) =
      ∑ i, if t < f i then (1:ℝ) else 0 := by
  have he := positive_count_eq hx hy (fun i => f i - t) (fun i => hy.eigenvalues i - t*u)
    R L hl (by rw [diag_sub_const, diag_sub_const, diag_self, h])
  simpa only [sub_pos] using he.symm

private theorem diag_positive (hx : X.IsHermitian) (f : K → ℝ)
    (hp : (diagOf hx f).PosDef) (i : K) : 0 < f i := by
  let U := hx.eigenvectorUnitary.val
  have hu : Uᴴ * U = 1 := hx.eigenvectorUnitary.property.1
  have hi : Function.Injective U.mulVec :=
    mulVec_injective_of_isUnit (isUnit_of_mul_isUnit_right (show IsUnit (Uᴴ * U) by rw [hu]; simp))
  have hd := hp.conjTranspose_mul_mul_same hi
  change (Uᴴ * (U * D f * Uᴴ) * U).PosDef at hd
  rw [← mul_assoc Uᴴ, ← mul_assoc Uᴴ U, hu, one_mul, mul_assoc (D f), hu, mul_one] at hd
  exact (Complex.lt_def.mp (posDef_diagonal_iff.mp hd i)).1

private theorem shifted_log_diag (hx : X.IsHermitian) {P A R : Mat K}
    (hp : 0 ≤ P) (ha : 0 ≤ A) {u : ℝ} (hu : 0 < u)
    (hs : R * (P + u • (1 : Mat K)) * R = 1) (hr : Rᴴ = R)
    (f : K → ℝ) (h : diagOf hx f = R * (A + u • (1 : Mat K)) * R) :
    (∀ i, 0 < f i) ∧ shifted P u - shifted A u = -(∑ i, Real.log (f i)) := by
  have hi : Function.Injective R.mulVec :=
    mulVec_injective_of_isUnit (isUnit_of_mul_isUnit_right (show
      IsUnit (R * (P + u • (1 : Mat K)) * R) by rw [hs]; simp))
  have hd : (A + u • (1 : Mat K)).PosDef := by
    rw [add_comm]
    exact (PosDef.one.smul hu).add_posSemidef ha.posSemidef
  have hf : ∀ i, 0 < f i := by
    apply diag_positive hx
    rw [h]
    simpa only [hr] using hd.conjTranspose_mul_mul_same hi
  exact ⟨hf, by rw [logDet_ratio hp ha hu _ hs, ← h, logDet_diag hx f hf]⟩

variable {A B : Matrix K K ℂ}

private theorem count_one_side (hx : X.IsHermitian) (ha : density A) (hb : density B)
    {R : Mat K} {u : ℝ} (hs : R * (mid A B + u • (1 : Mat K)) * R = 1) (hr : Rᴴ = R)
    (f : K → ℝ) (hf : diagOf hx f = R * diff A B * R) (t : ℝ) :
    count A B u t = ∑ i, if t < f i then (1:ℝ) else 0 := by
  have hd : (diff A B).IsHermitian :=
    (ha.1.isHermitian.sub hb.1.isHermitian).smul (star_trivial _)
  have hm : (mid A B).IsHermitian :=
    (ha.1.isHermitian.add hb.1.isHermitian).smul (star_trivial _)
  have hy : (pencil A B t).IsHermitian := hd.sub (hm.smul (star_trivial _))
  rw [count, dif_pos hy]
  refine tail_count hx hy f t u _ _ hs ?_
  have he : pencil A B t - (t*u) • (1 : Mat K) =
      diff A B - t • (mid A B + u • (1 : Mat K)) := by
    rw [pencil, smul_add, smul_smul, ← sub_sub]
  rw [hr, he, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hs, hf]

/-- One spectrum gives both the logarithmic gap and the number of
eigenvalues beyond each of the two opposite thresholds. -/
theorem pencil_spectrum (ha : density A) (hb : density B) {u : ℝ} (hu : 0 < u) :
    ∃ f : K → ℝ, (∀ i, |f i| < 1) ∧
      Uniform.shifted (mid A B) u - (Uniform.shifted A u + Uniform.shifted B u)/2 =
        (∑ i, -Real.log (1 - (f i)^2)/2) ∧
      ∀ t : ℝ, 0 < t → t < 1 → count A B u t + count B A u t =
        ∑ i, if t < |f i| then (1:ℝ) else 0 := by
  have hp : 0 ≤ mid A B := ((ha.1.add hb.1).smul (by norm_num : (0:ℝ) ≤ 1/2)).nonneg
  let R := rad (mid A B) u
  have hr : Rᴴ = R := rad_star hp.posSemidef.isHermitian u
  have hs : R * (mid A B + u • (1 : Mat K)) * R = 1 := rad_shift hp hu
  have hd : (diff A B).IsHermitian :=
    (ha.1.isHermitian.sub hb.1.isHermitian).smul (star_trivial _)
  let N := R * diff A B * R
  have hn : N.IsHermitian := by
    change Nᴴ = N
    rw [show N = R * diff A B * R from rfl, conjTranspose_mul, conjTranspose_mul,
      hr, hd.eq, mul_assoc]
  let f := hn.eigenvalues
  have hf : diagOf hn f = R * diff A B * R := diag_self hn
  have hf' : diagOf hn (fun i => -f i) = R * diff B A * R := by
    have hg : diff B A = -diff A B := by rw [diff, diff, ← smul_neg, neg_sub]
    rw [hg, Matrix.mul_neg, Matrix.neg_mul, ← hf]
    simpa only [neg_one_smul, neg_one_mul] using (Uniform.diag_smul hn (-1) f).symm
  have h₀ : mid A B + diff A B = A := by unfold mid diff; module
  have h₁ : mid A B + diff B A = B := by unfold mid diff; module
  have he₀ : diagOf hn (fun i => 1 + f i) = R * (A + u • (1 : Mat K)) * R := by
    have ha' : A + u • (1 : Mat K) = mid A B + u • (1 : Mat K) + diff A B := by
      rw [add_right_comm, h₀]
    rw [ha', Matrix.mul_add, Matrix.add_mul, hs, ← Uniform.diag_add, Uniform.diag_one, hf]
  have he₁ : diagOf hn (fun i => 1 + -f i) = R * (B + u • (1 : Mat K)) * R := by
    have hb' : B + u • (1 : Mat K) = mid A B + u • (1 : Mat K) + diff B A := by
      rw [add_right_comm, h₁]
    rw [hb', Matrix.mul_add, Matrix.add_mul, hs, ← Uniform.diag_add, Uniform.diag_one, hf']
  obtain ⟨hl, el⟩ := shifted_log_diag hn hp ha.1.nonneg hu hs hr _ he₀
  obtain ⟨hr', er⟩ := shifted_log_diag hn hp hb.1.nonneg hu hs hr _ he₁
  refine ⟨f, fun i => abs_lt.mpr ⟨by linarith [hl i], by linarith [hr' i]⟩, ?_, ?_⟩
  · have he (i : K) : Real.log (1 - (f i)^2) =
        Real.log (1 + f i) + Real.log (1 + -f i) := by
      rw [show 1 - (f i)^2 = (1 + f i)*(1 + -f i) by ring, Real.log_mul
        (hl i).ne' (hr' i).ne']
    simp only [he, ← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_add_distrib]
    linarith
  · intro t ht _
    have hs' : R * (mid B A + u • (1 : Mat K)) * R = 1 := by
      rw [show mid B A = mid A B by rw [mid, mid, add_comm B A]]
      exact hs
    rw [count_one_side hn ha hb hs hr f hf, count_one_side hn hb ha hs' hr _ hf',
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases le_total 0 (f i) with hi | hi
    · rw [abs_of_nonneg hi, if_neg (by linarith : ¬t < -f i), add_zero]
    · rw [abs_of_nonpos hi, if_neg (by linarith : ¬t < f i), zero_add]

end
end Tests
end QuantumCDS
end


-- Quantum/Threshold.lean

section

namespace QuantumCDS.Tests

noncomputable section

open MeasureTheory Set Filter Topology Matrix QuantumCDS.Uniform

open scoped MatrixOrder ComplexOrder

private def weight (t : ℝ) : ℝ := t / (1 - t^2)

private lemma threshold_integral {z : ℝ} (hz : |z| < 1) :
    IntegrableOn (fun t => weight t * (if t < |z| then 1 else 0)) (Ioo 0 1) ∧
    (∫ t in Ioo (0:ℝ) 1, weight t * (if t < |z| then 1 else 0)) =
      -Real.log (1 - z^2) / 2 := by
  have he : EqOn (fun t => weight t * (if t < |z| then 1 else 0))
      ((Ioo 0 |z|).indicator weight) (Ioo 0 1) := by
    intro t ht
    simp [Set.indicator, ht.1]
  have hi (x : ℝ) (hx : x ∈ uIcc 0 |z|) : 0 < 1 - x^2 := by
    rw [uIcc_of_le (abs_nonneg z)] at hx
    nlinarith [hx.1, hx.2.trans_lt hz]
  have hc : ContinuousOn weight (uIcc 0 |z|) :=
    continuousOn_id.div (continuousOn_const.sub (continuousOn_id.pow 2)) fun x hx => (hi x hx).ne'
  have hg := hc.intervalIntegrable (μ := volume)
  have ho : IntegrableOn weight (Ioo 0 |z|) :=
    (hg.1).mono_set Ioo_subset_Ioc_self
  rw [integrableOn_congr_fun he measurableSet_Ioo, setIntegral_congr_fun measurableSet_Ioo he]
  refine ⟨((integrable_indicator_iff measurableSet_Ioo).mpr ho).integrableOn, ?_⟩
  rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right
    (Ioo_subset_Ioo_right hz.le), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (abs_nonneg z)]
  have hd (x : ℝ) (hx : x ∈ uIcc 0 |z|) :
      HasDerivAt (fun y => -Real.log (1 - y^2) / 2) (weight x) x := by
    have d := ((((hasDerivAt_id' x).pow 2).const_sub 1).log (hi x hx).ne').neg.div_const 2
    convert d using 1 <;> try rfl
    simp only [weight, Pi.pow_apply]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hg, sq_abs]
  simp

private lemma shift_integral (z : ℝ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun u => if t * u < z then (1:ℝ) else 0) (Ioi 0) ∧
    (∫ u in Ioi (0:ℝ), if t * u < z then (1:ℝ) else 0) = max z 0 / t := by
  have he : EqOn (fun u => if t * u < z then (1:ℝ) else 0)
      ((Ioo 0 (z/t)).indicator (fun _ => (1:ℝ))) (Ioi 0) := by
    intro u hu
    simp [Set.indicator, mem_Ioi.mp hu, lt_div_iff₀ ht, mul_comm t u]
  rw [integrableOn_congr_fun he measurableSet_Ioi, setIntegral_congr_fun measurableSet_Ioi he]
  have hi : IntegrableOn (fun _ => (1:ℝ)) (Ioo 0 (z/t)) :=
    (continuousOn_const.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  refine ⟨((integrable_indicator_iff measurableSet_Ioo).mpr hi).integrableOn, ?_⟩
  rw [setIntegral_indicator measurableSet_Ioo, inter_eq_self_of_subset_right Ioo_subset_Ioi_self,
    setIntegral_const, Real.volume_real_Ioo, smul_eq_mul, mul_one, sub_zero]
  rcases le_total z 0 with h|h
  · rw [max_eq_right h, max_eq_right (div_nonpos_of_nonpos_of_nonneg h ht.le),zero_div]
  · rw [max_eq_left h,max_eq_left (div_nonneg h ht.le)]

variable {K : Type} [Fintype K] [DecidableEq K] {A B : Matrix K K ℂ}

private lemma integrate_count (A B : Matrix K K ℂ) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun u => count A B u t) (Ioi 0) ∧
    (∫ u in Ioi (0:ℝ), count A B u t) = mass A B t / t := by
  by_cases h : (pencil A B t).IsHermitian
  · simp only [count, mass, dif_pos h]
    refine ⟨integrable_finsetSum _ (fun i _ => (shift_integral _ ht).1), ?_⟩
    rw [integral_finsetSum _ (fun i _ => (shift_integral _ ht).1), Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => (shift_integral _ ht).2
  · simp [count, mass, h]

private lemma count_right (A B : Matrix K K ℂ) (u : ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ v in 𝓝[>] u, count A B v t = count A B u t := by
  by_cases h : (pencil A B t).IsHermitian
  · simp only [count, dif_pos h]
    have aux (z : ℝ) : ∀ᶠ v in 𝓝[>] u, (if t*v < z then (1:ℝ) else 0) =
        (if t*u < z then (1:ℝ) else 0) := by
      by_cases hz : t*u < z
      · have hu : u < z/t := (lt_div_iff₀ ht).mpr (by rwa [mul_comm])
        filter_upwards [nhdsGT_basis u |>.mem_of_mem hu] with v hv
        rw [if_pos hz, if_pos (show t*v < z by rw [mul_comm]; exact (lt_div_iff₀ ht).mp hv.2)]
      · filter_upwards [self_mem_nhdsWithin] with v hv
        have hv' : u < v := hv
        rw [if_neg hz, if_neg (not_lt.mpr ((le_of_not_gt hz).trans (mul_le_mul_of_nonneg_left hv'.le ht.le)))]
    filter_upwards [Filter.eventually_all.mpr (fun i => aux (h.eigenvalues i))] with v hv
    exact Finset.sum_congr rfl fun i _ => hv i
  · simp [count, h]

def layers (A B : Matrix K K ℂ) (u t : ℝ) :=
  weight t * (count A B u t + count B A u t)

def logGap (A B : Matrix K K ℂ) (u : ℝ) :=
  shifted (mid A B) u - (shifted A u + shifted B u) / 2

def payoff (A B : Matrix K K ℂ) (t : ℝ) := score A B t / (1 - t^2)

theorem layers_right (A B : Matrix K K ℂ) (u : ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ v in 𝓝[>] u, layers A B v t = layers A B u t := by
  filter_upwards [count_right A B u ht, count_right B A u ht] with v hv hv'
  rw [layers, layers, hv, hv']

theorem layers_nn (A B : Matrix K K ℂ) (u : ℝ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    0 ≤ layers A B u t := by
  have hn (C D : Matrix K K ℂ) : 0 ≤ count C D u t := by
    unfold count
    split
    · exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
    · exact le_rfl
  have hd : 0 < 1 - t^2 := by nlinarith [ht.1,ht.2]
  exact mul_nonneg (div_nonneg ht.1.le hd.le) (add_nonneg (hn A B) (hn B A))

theorem layers_shift (A B : Matrix K K ℂ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    IntegrableOn (fun u => layers A B u t) (Ioi 0) ∧
    (∫ u in Ioi (0:ℝ), layers A B u t) = payoff A B t := by
  obtain ⟨i₁,h₁⟩ := integrate_count A B ht.1
  obtain ⟨i₂,h₂⟩ := integrate_count B A ht.1
  refine ⟨(Integrable.add i₁ i₂).const_mul _, ?_⟩
  simp only [layers, integral_const_mul, integral_add i₁ i₂, h₁, h₂, weight, payoff, score]
  have h := ht.1
  have hd : 0 < 1 - t^2 := by nlinarith [ht.2]
  field_simp

theorem layers_threshold {u : ℝ}
    (hs : ∃ f : K → ℝ, (∀ i, |f i| < 1) ∧
      logGap A B u = (∑ i, -Real.log (1 - (f i)^2)/2) ∧
      ∀ t : ℝ, 0 < t → t < 1 → count A B u t + count B A u t =
        ∑ i, if t < |f i| then (1:ℝ) else 0) :
    IntegrableOn (layers A B u) (Ioo 0 1) ∧
    (∫ t in Ioo (0:ℝ) 1, layers A B u t) = logGap A B u := by
  obtain ⟨f, hf, he, hc⟩ := hs
  have heq : EqOn (layers A B u)
      (fun t => ∑ i, weight t * (if t < |f i| then (1:ℝ) else 0)) (Ioo 0 1) := by
    intro t ht
    rw [layers, hc t ht.1 ht.2, Finset.mul_sum]
  rw [integrableOn_congr_fun heq measurableSet_Ioo, setIntegral_congr_fun measurableSet_Ioo heq, he]
  exact ⟨integrable_finsetSum _ (fun i _ => (threshold_integral (hf i)).1),
    (integral_finsetSum _ (fun i _ => (threshold_integral (hf i)).1)).trans
      (Finset.sum_congr rfl fun i _ => (threshold_integral (hf i)).2)⟩

theorem gap_limit (ha : density A) (hb : density B) :
    Tendsto (avg (logGap A B)) atTop
      (𝓝 (Real.log 2 * (entropy (mid A B) - (entropy A + entropy B) / 2))) := by
  have hm : density (mid A B) := by
    refine ⟨(ha.1.add hb.1).smul (by norm_num : (0:ℝ) ≤ 1/2), ?_⟩
    rw [mid, trace_smul, trace_add, ha.2, hb.2, Complex.real_smul]
    norm_num
  have hl := entropy_limit hm.1.nonneg ha.1.nonneg (hm.2.trans ha.2.symm)
  have hr := entropy_limit hm.1.nonneg hb.1.nonneg (hm.2.trans hb.2.symm)
  have hh := (hl.add hr).const_mul (1/2 : ℝ)
  simp only [deficit] at hh
  convert hh.congr' _ using 2
  · ring
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  rw [← avg_add (f := fun u => shifted (mid A B) u - shifted A u)
    (g := fun u => shifted (mid A B) u - shifted B u) hT
    ((shifted_good hm.1.nonneg).sub (shifted_good ha.1.nonneg))
    ((shifted_good hm.1.nonneg).sub (shifted_good hb.1.nonneg)), ← avg_mul]
  apply avg_eq hT
  intros
  unfold logGap
  ring

end
end Tests
end QuantumCDS
end


-- Quantum/HolevoIntegral.lean

section

namespace QuantumCDS.Tests

noncomputable section

open MeasureTheory Set Filter Matrix

open scoped MatrixOrder ComplexOrder

variable {K : Type} [Fintype K] [DecidableEq K] {A B : Matrix K K ℂ}

private lemma mass_nn (A B : Matrix K K ℂ) (t : ℝ) : 0 ≤ mass A B t := by
  unfold mass
  split
  · exact Finset.sum_nonneg fun _ _ => le_max_right _ _
  · exact le_rfl

theorem payoff_abs (ha : density A) (hb : density B) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    |payoff A B t| ≤ 1 := by
  have hd : 0 < 1 - t^2 := by nlinarith [ht.1, ht.2]
  have hs : 0 ≤ score A B t := add_nonneg (mass_nn A B t) (mass_nn B A t)
  rw [payoff, abs_of_nonneg (div_nonneg hs hd.le), div_le_iff₀ hd, score]
  nlinarith [mass_le ha hb ht.1 ht.2, mass_le hb ha ht.1 ht.2, ht.1, ht.2]

theorem holevo_integral (ha : density A) (hb : density B) :
    IntegrableOn (payoff A B) (Ioo 0 1) ∧
    Real.log 2 * (entropy (mid A B) - (entropy A + entropy B) / 2) =
      ∫ t in Ioo (0:ℝ) 1, payoff A B t := by
  obtain ⟨hi,hl⟩ := layer_swap (layers A B) (logGap A B) (payoff A B)
    (fun u _ _ ht => layers_nn A B u ht)
    (fun u _ _ ht => layers_right A B u ht.1)
    (fun _ hu => layers_threshold (pencil_spectrum ha hb hu))
    (fun _ ht => layers_shift A B ht)
    (fun _ ht => (le_abs_self _).trans (payoff_abs ha hb ht))
  exact ⟨hi, tendsto_nhds_unique (gap_limit ha hb) hl⟩

end
end Tests
end QuantumCDS
end

open SqrtCDS
open QuantumCDS

theorem solution : QuantumCDS.HolevoBound := by
  intro g hg
  obtain ⟨ε, hε, pick⟩ := Tests.extract g hg
  obtain ⟨c, hc, n₀, lower⟩ := Tests.weighted_bound local_bound ε hε
  refine ⟨c, hc, n₀, ?_⟩
  intro n hn L R X Y U V _ _ _ _ _ _ _ _ _ _ w e h
  let A (x y : Word n) := bitMessage w e x y 0
  let B (x y : Word n) := bitMessage w e x y 1
  let I (x y : Word n) := QuantumCDS.holevo (A x y) (B x y)
  let f (x y : Word n) := Tests.payoff (A x y) (B x y)
  have ha (x y) : density (A x y) := Helstrom.message_density w e x y 0
  have hb (x y) : density (B x y) := Helstrom.message_density w e x y 1
  have hi (x y) := Tests.holevo_integral (ha x y) (hb x y)
  have hI : g ≤ |bias I| := by
    simpa only [bias, walsh, ite_mul, neg_one_mul, one_mul, A, B, I] using h
  obtain ⟨t, ht, ht', htest⟩ := pick n I f (fun x y => (hi x y).1)
    (fun x y _ hs => Tests.payoff_abs (ha x y) (hb x y) hs) (fun x y => (hi x y).2) hI
  apply lower n hn L R X Y U V w e t ht ht'
  have hd : 0 < 1 - t^2 := by nlinarith
  simpa only [f, A, B, Tests.payoff, div_mul_cancel₀ _ hd.ne'] using htest
