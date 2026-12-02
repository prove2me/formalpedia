-- Prove2me | solution 1 for TDHamSim.QueryOptimal.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:08:22.747297+00:00
-- url     : https://prove2.me/submissions/cfc1e6be-1de1-47eb-b449-9d0f89e89c0e

import Definitions.hex_7a.hex_28.Def_TDHamSim_QueryOptimal_Model
import Mathlib
import Definitions.hex_1d.hex_48.Def_TDHamSim_QueryOptimal_Cayley
section
open scoped Matrix.Norms.L2Operator

namespace TDHamSim.QueryOptimal.Dev.L12

open Matrix

theorem act_mul {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (M : Matrix ι κ ℂ)
    (N : Matrix κ μ ℂ) (v : Ket μ) : act (M * N) v = act M (act N v) := by
  unfold act
  congr 1
  rw [← Matrix.mulVec_mulVec]

theorem act_add {ι κ : Type} [Fintype κ] (M N : Matrix ι κ ℂ) (v : Ket κ) :
    act (M + N) v = act M v + act N v := by
  unfold act
  ext i
  simp [Matrix.add_mulVec]

theorem act_sub {ι κ : Type} [Fintype κ] (M N : Matrix ι κ ℂ) (v : Ket κ) :
    act (M - N) v = act M v - act N v := by
  unfold act
  ext i
  simp [Matrix.sub_mulVec]

theorem act_smul {ι κ : Type} [Fintype κ] (c : ℂ) (M : Matrix ι κ ℂ) (v : Ket κ) :
    act (c • M) v = c • act M v := by
  unfold act
  ext i
  simp [Matrix.smul_mulVec]

theorem act_one {ι : Type} [Fintype ι] [DecidableEq ι] (v : Ket ι) : act (1 : Mat ι) v = v := by
  unfold act
  ext i
  simp

end TDHamSim.QueryOptimal.Dev.L12
end

section
namespace TDHamSim.QueryOptimal.Dev.Eq13

open Real

end TDHamSim.QueryOptimal.Dev.Eq13
end

section
open scoped Matrix.Norms.L2Operator

namespace TDHamSim.QueryOptimal.Dev.Eq13

open Matrix

theorem conj_diag_inv {ι : Type} [Fintype ι] [DecidableEq ι] (U : Mat ι) (hU1 : U * Uᴴ = 1)
    (hU2 : Uᴴ * U = 1) (d : ι → ℂ) (hd : ∀ i, d i ≠ 0) :
    (U * diagonal d * Uᴴ)⁻¹ = U * diagonal (fun i => (d i)⁻¹) * Uᴴ := by
  apply Matrix.inv_eq_right_inv
  calc U * diagonal d * Uᴴ * (U * diagonal (fun i => (d i)⁻¹) * Uᴴ)
      = U * diagonal d * (Uᴴ * U) * diagonal (fun i => (d i)⁻¹) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [hU2, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]
      have : (fun i => d i * (d i)⁻¹) = fun _ => (1 : ℂ) := by
        funext i; exact mul_inv_cancel₀ (hd i)
      rw [this]
      simp [hU1]

theorem shift_mul_inv {ι : Type} [Fintype ι] [DecidableEq ι] (K : Mat ι) (hK : K.IsHermitian) (x : ℝ) :
    (1 + (Complex.I * (x : ℂ)) • K) * (1 + (Complex.I * (x : ℂ)) • K)⁻¹ = 1 := by
  classical
  set Uu : Mat ι := (hK.eigenvectorUnitary : Matrix ι ι ℂ) with hUu
  have hU1 : Uu * Uuᴴ = 1 := by
    have := Unitary.coe_mul_star_self hK.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using this
  have hU2 : Uuᴴ * Uu = 1 := by
    have := Unitary.coe_star_mul_self hK.eigenvectorUnitary
    simpa [Matrix.star_eq_conjTranspose] using this
  set ev : ι → ℝ := hK.eigenvalues with hev
  have hspec : K = Uu * diagonal (fun i => (ev i : ℂ)) * Uuᴴ := by
    have := hK.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [Matrix.star_eq_conjTranspose, Function.comp_def] using this
  set c : ℂ := Complex.I * (x : ℂ) with hc
  have hdiag_conj : c • K = Uu * diagonal (fun i => c * (ev i : ℂ)) * Uuᴴ := by
    conv_lhs => rw [hspec]
    have : diagonal (fun i => c * (ev i : ℂ)) = c • diagonal (fun i => (ev i : ℂ)) := by
      rw [← diagonal_smul]; rfl
    rw [this, Matrix.mul_smul, Matrix.smul_mul]
  have hone : (1 : Mat ι) = Uu * diagonal (fun _ => (1 : ℂ)) * Uuᴴ := by
    rw [diagonal_one, Matrix.mul_one, hU1]
  have hsum : ∀ a b : ι → ℂ, Uu * diagonal a * Uuᴴ + Uu * diagonal b * Uuᴴ =
      Uu * diagonal (fun i => a i + b i) * Uuᴴ := by
    intro a b
    rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]
  have hA : 1 + c • K = Uu * diagonal (fun i => 1 + c * (ev i : ℂ)) * Uuᴴ := by
    rw [hdiag_conj, hone, hsum]
  have hne : ∀ i, (1 + c * (ev i : ℂ)) ≠ 0 := by
    have hx : ∀ x y : ℝ, (1 + Complex.I * (x : ℂ) * (y : ℂ)) ≠ 0 := by
      intro x y h
      have := congrArg Complex.re h
      simp at this
    intro i
    exact hx _ _
  rw [hA, conj_diag_inv Uu hU1 hU2 _ hne]
  calc Uu * diagonal (fun i => 1 + c * (ev i : ℂ)) * Uuᴴ *
        (Uu * diagonal (fun i => (1 + c * (ev i : ℂ))⁻¹) * Uuᴴ)
      = Uu * diagonal (fun i => (1 + c * (ev i : ℂ)) * (1 + c * (ev i : ℂ))⁻¹) * Uuᴴ := by
        calc _ = Uu * diagonal (fun i => 1 + c * (ev i : ℂ)) * (Uuᴴ * Uu) * diagonal (fun i => (1 + c * (ev i : ℂ))⁻¹) * Uuᴴ := by
              simp only [Matrix.mul_assoc]
          _ = _ := by
            rw [hU2, Matrix.mul_one, Matrix.mul_assoc Uu, Matrix.diagonal_mul_diagonal]
    _ = 1 := by
      have : (fun i => (1 + c * (ev i : ℂ)) * (1 + c * (ev i : ℂ))⁻¹) = fun _ => (1 : ℂ) := by
        funext i; exact mul_inv_cancel₀ (hne i)
      rw [this]; simp [hU1]

end TDHamSim.QueryOptimal.Dev.Eq13

namespace TDHamSim.QueryOptimal

end TDHamSim.QueryOptimal
end

section
open scoped Matrix.Norms.L2Operator

namespace TDHamSim.QueryOptimal.Dev.L3

open Matrix TDHamSim.QueryOptimal

theorem iota_adj_mul {a n : ℕ} : (iota a n)ᴴ * iota a n = (1 : Mat (Bits n)) := by
  refine Matrix.ext fun x y => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, iota, Matrix.one_apply]
  rw [Finset.sum_eq_single ((fun _ => false), x)]
  · by_cases h : x = y <;> simp [h]
  · intro b _ hb
    by_cases h : b.1 = (fun _ => false) ∧ b.2 = x
    · exfalso; apply hb; ext <;> simp [h.1, h.2]
    · simp [h]
  · simp

theorem anc_eq {a n : ℕ} : ancProj a n = iota a n * (iota a n)ᴴ := rfl

theorem anc_herm {a n : ℕ} : (ancProj a n)ᴴ = ancProj a n := by
  rw [anc_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

theorem anc_idem {a n : ℕ} : ancProj a n * ancProj a n = ancProj a n := by
  rw [anc_eq, Matrix.mul_assoc, ← Matrix.mul_assoc (iota a n)ᴴ, iota_adj_mul, Matrix.one_mul]

theorem iota_adj_anc {a n : ℕ} : (iota a n)ᴴ * ancProj a n = (iota a n)ᴴ := by
  rw [anc_eq, ← Matrix.mul_assoc, iota_adj_mul, Matrix.one_mul]

theorem anc_iota {a n : ℕ} : ancProj a n * iota a n = iota a n := by
  rw [anc_eq, Matrix.mul_assoc, iota_adj_mul, Matrix.mul_one]


theorem cs_sq (w : ℝ) (hw : 0 ≤ w) : cosine w ^ 2 + sine w ^ 2 = 1 := by
  unfold cosine sine
  rw [div_pow, div_pow, Real.sq_sqrt (by linarith)]
  have : (1 + w / 2) ≠ 0 := by positivity
  field_simp
  ring

theorem localR_unitary (a n : ℕ) (w : ℝ) (hw : 0 ≤ w) : IsUnitary (localR a n w) := by
  have h := cs_sq w hw
  have hC : ((cosine w : ℝ) : ℂ) ^ 2 + ((sine w : ℝ) : ℂ) ^ 2 = 1 := by exact_mod_cast h
  have hι := iota_adj_mul (a := a) (n := n)
  have hP := anc_idem (a := a) (n := n)
  have hιP := iota_adj_anc (a := a) (n := n)
  have hPι := anc_iota (a := a) (n := n)
  have hPh := anc_herm (a := a) (n := n)
  unfold IsUnitary localR
  constructor
  · rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_add, Matrix.conjTranspose_sub, hPh, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.one_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
      Matrix.mul_assoc, hι, hP, hιP, hPι, smul_smul]
    simp only [Complex.star_def, Complex.conj_ofReal, map_neg, Complex.conj_I, map_mul, ← anc_eq]
    refine Matrix.fromBlocks_inj.2 ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (norm := module) hC • (1 : Mat (Bits n))
    · module
    · module
    · have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (norm := module) hC • ((-(Complex.I ^ 2)) • ancProj a n) + hI • (-(1 : Mat (Bits a × Bits n)))
  · rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_add, Matrix.conjTranspose_sub, hPh, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.one_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
      Matrix.mul_assoc, hι, hP, hιP, hPι, smul_smul]
    simp only [Complex.star_def, Complex.conj_ofReal, map_neg, Complex.conj_I, map_mul, ← anc_eq]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    refine Matrix.fromBlocks_inj.2 ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (norm := module) hC • (1 : Mat (Bits n)) + hI • (-(((sine w : ℂ)) ^ 2) • (1 : Mat (Bits n)))
    · linear_combination (norm := module) hI • (((sine w : ℂ) * (cosine w : ℂ)) • (iota a n)ᴴ)
    · linear_combination (norm := module) hI • (((sine w : ℂ) * (cosine w : ℂ)) • iota a n)
    · linear_combination (norm := module) hC • ancProj a n +
        hI • (-(((cosine w : ℂ) ^ 2) • ancProj a n + 1 - ancProj a n))

section core

variable {A N : Type} [Fintype A] [Fintype N] [DecidableEq A] [DecidableEq N]

theorem core_G1 (ι : Matrix A N ℂ) (O : Mat A) (K R : Mat N) (c s r κ α' : ℂ)
    (hιι : ιᴴ * ι = 1) (hOO : O * O = 1) (hιOι : ιᴴ * O * ι = α' • K)
    (hR : (1 + κ • K) * R = 1)
    (hR1 : c + (-Complex.I * s) * r * Complex.I = 1)
    (hK1 : c * κ + (-Complex.I * s) * r * α' = -κ) :
    c • (1 : Mat N) + (-Complex.I * s) • (ιᴴ * (O * (r • ((1 + Complex.I • O) * ι * R)))) =
      (1 - κ • K) * R := by
  have a1 : ∀ X : Mat N, ιᴴ * (O * (ι * X)) = α' • (K * X) := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hιOι, Matrix.smul_mul]
  have a2 : ∀ X : Matrix A N ℂ, O * (O * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hOO, Matrix.one_mul]
  have a3 : ∀ X : Mat N, ιᴴ * (ι * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hιι, Matrix.one_mul]
  have e1 : (1 : Mat N) = R + κ • (K * R) := by
    conv_lhs => rw [← hR]
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
  have e2 : ιᴴ * (O * (r • ((1 + Complex.I • O) * ι * R))) = r • (α' • (K * R) + Complex.I • R) := by
    simp only [Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_assoc, a1, a2, a3]
  rw [e2]
  conv_lhs => rw [e1]
  have : (1 - κ • K) * R = R - κ • (K * R) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
  rw [this]
  simp only [smul_add, smul_smul]
  linear_combination (norm := module) hR1 • R + hK1 • (K * R)


theorem core_G2 (ι : Matrix A N ℂ) (O : Mat A) (K R : Mat N) (c s r κ α' : ℂ)
    (hιι : ιᴴ * ι = 1) (hOO : O * O = 1) (hιOι : ιᴴ * O * ι = α' • K)
    (hR : (1 + κ • K) * R = 1)
    (hY : s + Complex.I * r * (Complex.I + (c - 1) * Complex.I) = r)
    (hZ : s * κ + Complex.I * r * (c - 1) * α' = 0) :
    s • ι + Complex.I • ((c • (ι * ιᴴ) + 1 - ι * ιᴴ) * (O * (r • ((1 + Complex.I • O) * ι * R)))) =
      r • ((1 + Complex.I • O) * ι * R) := by
  have a1 : ∀ X : Mat N, ιᴴ * (O * (ι * X)) = α' • (K * X) := fun X => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hιOι, Matrix.smul_mul]
  have a2 : ∀ X : Matrix A N ℂ, O * (O * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hOO, Matrix.one_mul]
  have a3 : ∀ X : Mat N, ιᴴ * (ι * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hιι, Matrix.one_mul]
  have e1 : ι = ι * R + κ • (ι * (K * R)) := by
    have : ι = ι * ((1 + κ • K) * R) := by rw [hR, Matrix.mul_one]
    conv_lhs => rw [this]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc]
  have e2 : (c • (ι * ιᴴ) + 1 - ι * ιᴴ) * (O * (r • ((1 + Complex.I • O) * ι * R))) =
      r • (O * (ι * R) + Complex.I • (ι * R) + (c - 1) • (α' • (ι * (K * R)) + Complex.I • (ι * R))) := by
    simp only [Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_one, a1, a2, a3, smul_add, smul_sub, smul_smul]
    module
  rw [e2]
  have e1' : s • ι = s • (ι * R) + (s * κ) • (ι * (K * R)) := by
    conv_lhs => rw [e1]
    rw [smul_add, smul_smul]
  rw [e1']
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc]
  linear_combination (norm := module) hY • (ι * R) + hZ • (ι * (K * R))

end core

theorem scal_facts (w α : ℝ) (hw : 0 < w) (hα : 0 < α) :
    let r : ℂ := ((Real.sqrt (w / 2) : ℝ) : ℂ)
    let c : ℂ := ((cosine w : ℝ) : ℂ)
    let s : ℂ := ((sine w : ℝ) : ℂ)
    let κ : ℂ := Complex.I * ((w / (2 * α) : ℝ) : ℂ)
    let α' : ℂ := (α : ℂ)⁻¹
    (c + (-Complex.I * s) * r * Complex.I = 1) ∧
    (c * κ + (-Complex.I * s) * r * α' = -κ) ∧
    (s + Complex.I * r * (Complex.I + (c - 1) * Complex.I) = r) ∧
    (s * κ + Complex.I * r * (c - 1) * α' = 0) := by
  intro r c s κ α'
  have hr0 : 0 < Real.sqrt (w / 2) := Real.sqrt_pos.2 (by positivity)
  have hr2 : (Real.sqrt (w / 2)) ^ 2 = w / 2 := Real.sq_sqrt (by positivity)
  have hs2 : Real.sqrt (2 * w) = 2 * Real.sqrt (w / 2) := by
    rw [show 2 * w = (2 * Real.sqrt (w / 2)) ^ 2 by rw [mul_pow, hr2]; ring]
    exact Real.sqrt_sq (by positivity)
  have hw' : w = 2 * (r : ℂ) ^ 2 := by
    have : (w : ℂ) = 2 * ((Real.sqrt (w / 2) : ℝ) : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, hr2]; push_cast; ring
    exact this
  have hc : c = (1 - r ^ 2) / (1 + r ^ 2) := by
    simp only [c, cosine]; push_cast; rw [hw']; ring
  have hs : s = 2 * r / (1 + r ^ 2) := by
    simp only [s, sine]; rw [hs2]; push_cast; rw [hw']; ring
  have hκ : κ = Complex.I * r ^ 2 / α := by
    simp only [κ]; push_cast; rw [hw']; ring
  have hαC : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  have hrC : (1 + r ^ 2) ≠ 0 := by
    have : (1 + (Real.sqrt (w / 2)) ^ 2 : ℝ) ≠ 0 := by positivity
    simp only [r]
    exact_mod_cast this
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  simp only [α']
  rw [hc, hs, hκ]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring_nf <;> simp [hI] <;> ring

theorem act_fromBlocks {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Mat ι) (B : Matrix ι κ ℂ) (C : Matrix κ ι ℂ) (D : Mat κ) (x : Ket ι) (y : Ket κ) :
    act (Matrix.fromBlocks A B C D) (join x y) =
      join (act A x + act B y) (act C x + act D y) := by
  unfold act join
  ext i
  rcases i with i | i
  · simp [Matrix.fromBlocks_mulVec]
  · simp [Matrix.fromBlocks_mulVec]

theorem sandwich {a n : ℕ} (M : Mat (Bits a × Bits n)) (x y : Bits n) :
    ((iota a n)ᴴ * M * iota a n) x y = M ((fun _ => false), x) ((fun _ => false), y) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, iota]
  rw [Finset.sum_eq_single ((fun _ => false), y)]
  · rw [Finset.sum_eq_single ((fun _ => false), x)]
    · simp
    · intro b _ hb
      by_cases h : b.1 = (fun _ => false) ∧ b.2 = x
      · exfalso; apply hb; ext <;> simp [h.1, h.2]
      · simp [h]
    · simp
  · intro b _ hb
    by_cases h : b.1 = (fun _ => false) ∧ b.2 = y
    · exfalso; apply hb; ext <;> simp [h.1, h.2]
    · simp [h]
  · simp

end TDHamSim.QueryOptimal.Dev.L3

namespace TDHamSim.QueryOptimal

open Matrix

theorem chk_lemma_3 {n a : ℕ} (K : Mat (Bits n)) (O : Mat (Bits a × Bits n))
    (α w : ℝ) (hα : 0 < α) (hw : 0 < w) (hw1 : w ≤ 1)
    (hK : K.IsHermitian) (hbound : opNorm K ≤ α)
    (hO : O.IsHermitian) (hOU : IsUnitary O)
    (hblock : ∀ x y, O ((fun _ => false), x) ((fun _ => false), y) = (α : ℂ)⁻¹*K x y) :
    IsUnitary (localR a n w) ∧ ∀ v : Ket (Bits n),
      act (localR a n w) (join v (act O (act (catalyst α w K O) v))) =
        join (act (cayley α w K) v) (act (catalyst α w K O) v) := by
  refine ⟨Dev.L3.localR_unitary a n w hw.le, fun v => ?_⟩
  open Dev.L3 in
  have hOO : O * O = 1 := by
    have := hOU.1
    rwa [hO.eq] at this
  have hιι := Dev.L3.iota_adj_mul (a := a) (n := n)
  have hιOι : (iota a n)ᴴ * O * iota a n = (α : ℂ)⁻¹ • K := by
    ext x y
    rw [Dev.L3.sandwich, hblock]; simp
  set κ : ℂ := Complex.I * ((w / (2 * α) : ℝ) : ℂ) with hκ
  have hR : (1 + κ • K) * (1 + κ • K)⁻¹ = 1 := Dev.Eq13.shift_mul_inv K hK _
  obtain ⟨s1, s2, s3, s4⟩ := Dev.L3.scal_facts w α hw hα
  have G1 := Dev.L3.core_G1 (iota a n) O K (1 + κ • K)⁻¹ _ _ _ κ _ hιι hOO hιOι hR s1 s2
  have G2 := Dev.L3.core_G2 (iota a n) O K (1 + κ • K)⁻¹ _ _ _ κ _ hιι hOO hιOι hR s3 s4
  have hcat : catalyst α w K O = (Real.sqrt (w / 2) : ℂ) •
      ((1 + Complex.I • O) * iota a n * (1 + κ • K)⁻¹) := rfl
  have hcay : cayley α w K = (1 - κ • K) * (1 + κ • K)⁻¹ := rfl
  have hloc : localR a n w = Matrix.fromBlocks ((cosine w : ℂ) • 1)
      ((-Complex.I * sine w) • (iota a n)ᴴ) ((sine w : ℂ) • iota a n)
      (Complex.I • ((cosine w : ℂ) • (iota a n * (iota a n)ᴴ) + 1 - iota a n * (iota a n)ᴴ)) := rfl
  rw [hloc, Dev.L3.act_fromBlocks]
  congr 1
  · have h1 := congrArg (fun M => act M v) G1
    simp only [Dev.L12.act_add, Dev.L12.act_smul, Dev.L12.act_mul, Dev.L12.act_one] at h1
    rw [hcat, hcay]
    simp only [Dev.L12.act_add, Dev.L12.act_smul, Dev.L12.act_mul, Dev.L12.act_one]
    exact h1
  · have h2 := congrArg (fun M => act M v) G2
    simp only [Dev.L12.act_add, Dev.L12.act_smul, Dev.L12.act_mul, Dev.L12.act_one, Dev.L12.act_sub] at h2
    rw [hcat]
    simp only [Dev.L12.act_add, Dev.L12.act_smul, Dev.L12.act_mul, Dev.L12.act_one, Dev.L12.act_sub]
    exact h2

end TDHamSim.QueryOptimal
end

theorem solution : type_of% @TDHamSim.QueryOptimal.chk_lemma_3 := @TDHamSim.QueryOptimal.chk_lemma_3
