-- Prove2me | solution 1 for TakeokaWildeNoise.eq_52
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-19T13:32:07.518082+00:00
-- url     : https://prove2.me/submissions/597e1906-5f2b-492f-b6f5-1d5f17ae637a

import Mathlib
import Definitions.hex_f2.hex_f3.Def_TakeokaWildeNoise_Divergences
import Definitions.hex_36.hex_4d.Def_TakeokaWildeNoise_Bosonic

open scoped ENNReal

noncomputable section
open TakeokaWildeNoise
open QAlgorithms.Papers.Independent.Frontier18.P01
open Matrix
open scoped ENNReal Matrix.Norms.Operator
namespace ThermalRE

variable {I : Type} [Fintype I] [DecidableEq I]

def D (p : I → ℝ) : Matrix I I ℂ := diagonal (fun i => (p i : ℂ))

def phi : (I → ℂ) →⋆ₐ[ℝ] Matrix I I ℂ where
  toAlgHom := Matrix.diagonalAlgHom ℝ
  map_star' x := (diagonal_conjTranspose x).symm

lemma functional (p : I → ℝ) (f : ℝ → ℝ) : cfc f (D p) = D (fun i => f (p i)) := by
  let _ : ContinuousFunctionalCalculus ℝ (I → ℂ) IsSelfAdjoint :=
    IsSelfAdjoint.instIsometricContinuousFunctionalCalculus.toContinuousFunctionalCalculus
  let v := fun i => algebraMap ℝ ℂ (p i)
  have hp : IsSelfAdjoint v := by
    unfold IsSelfAdjoint
    funext i
    simp [v]
  have hf : ContinuousOn f (spectrum ℝ v) := by
    rw [Pi.spectrum_eq]
    apply Set.Finite.continuousOn
    exact Set.finite_iUnion fun i => (Set.finite_singleton _).subset
      (CFC.spectrum_algebraMap_subset (A := ℂ) (p i))
  change cfc f (phi v) = _
  rw [← phi.map_cfc f v hf phi.toLinearMap.continuous_of_finiteDimensional hp (hp.map phi)]
  rw [cfc_map_pi (S := ℝ) (q := fun _ => IsSelfAdjoint) f v (by rwa [← Pi.spectrum_eq]) hp (fun i => congrFun hp i)]
  unfold v
  simp_rw [cfc_algebraMap]
  rfl

lemma ker (p q : I → ℝ) :
    LinearMap.ker (D q).mulVecLin ≤ LinearMap.ker (D p).mulVecLin ↔
      ∀ i, q i = 0 → p i = 0 := by
  constructor
  · intro h i hi
    have hz : Pi.single i (1 : ℂ) ∈ LinearMap.ker (D q).mulVecLin := by
      simp [LinearMap.mem_ker, D, hi]
    have he := LinearMap.mem_ker.mp (h hz)
    simpa [D, mulVecLin_apply, diagonal_mulVec_single] using congrFun he i
  · intro h x hx
    rw [LinearMap.mem_ker, D, mulVecLin_apply] at hx ⊢
    funext i
    have e := congrFun hx i
    simp only [mulVec_diagonal, Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero] at e ⊢
    exact e.imp_left (h i)

def d (x y : ℝ) := x * Real.log x - x * Real.log y + y - x

lemma finiteD (p q : I → ℝ) (h : ∀ i, q i = 0 → p i = 0) :
    finiteRelativeEntropy (D p) (D q) = ENNReal.ofReal (∑ i, d (p i) (q i)) := by
  rw [finiteRelativeEntropy, if_pos ((ker p q).mpr h), functional, functional]
  simp [D, diagonal_mul_diagonal, trace_diagonal,
    Complex.re_sum, d, Finset.sum_add_distrib, Finset.sum_sub_distrib]

lemma nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y = 0 → x = 0) :
    0 ≤ d x y := by
  rcases hx.eq_or_lt with he|hx
  · simpa [d, ← he] using hy
  have hpos := hy.lt_of_ne (fun he => hx.ne' (h he.symm))
  have e := Real.log_le_sub_one_of_pos (div_pos hpos hx)
  rw [Real.log_div hpos.ne' hx.ne'] at e
  have b := mul_le_mul_of_nonneg_right e hx.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hx.ne'] at b
  unfold d
  nlinarith

def p (x : ℝ) (k : ℕ) := x ^ k / (x+1) ^ (k+1)

lemma supform (X Y : Matrix ℕ ℕ ℂ) : relEnt X Y =
    ⨆ s : Finset ℕ, finiteRelativeEntropy (coordinateCompression s X) (coordinateCompression s Y) := by
  unfold relEnt generalizedRelativeEntropy
  refine iSup_congr fun s => ?_
  congr 1

lemma compress (x : ℝ) (s : Finset ℕ) :
    coordinateCompression s (thermal x) = D (fun i : s => p x i) := by
  funext i j
  simp only [coordinateCompression, thermal, D, diagonal_apply, p, Subtype.ext_iff]

lemma mass (x : ℝ) (hx : 0 ≤ x) :
    HasSum (p x) 1 ∧ HasSum (fun k : ℕ => (k : ℝ) * p x k) x := by
  have hp : 0 < x+1 := by positivity
  have hr : 0 ≤ x/(x+1) := by positivity
  have lt : x/(x+1) < 1 := (div_lt_one hp).mpr (by linarith)
  have e : 1 - x/(x+1) = 1/(x+1) := by field_simp; ring
  have ep (k : ℕ) : p x k = (x/(x+1))^k / (x+1) := by
    rw [p, pow_succ, div_pow, div_div]
  constructor
  · have h := (hasSum_geometric_of_lt_one hr lt).div_const (x+1)
    rw [e, one_div, inv_inv, div_self hp.ne'] at h
    simpa only [funext ep] using h
  · have hn : ‖x/(x+1)‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr]
    have h := (hasSum_coe_mul_geometric_of_norm_lt_one hn).div_const (x+1)
    rw [e, show x/(x+1)/(1/(x+1))^2/(x+1) = x by field_simp] at h
    simpa only [ep, mul_div_assoc] using h

lemma cross (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : ∀ k, p y k = 0 → p x k = 0) :
    HasSum (fun k => p x k * Real.log (p y k)) (-gfun x y) := by
  obtain ⟨a,b⟩ := mass x hx
  have h := (b.mul_right (Real.log y)).sub ((b.add a).mul_right (Real.log (y+1)))
  rw [show -gfun x y = x * Real.log y - (x+1)*Real.log (y+1) by unfold gfun; ring]
  refine h.congr_fun ?_
  intro k
  by_cases hz : p y k = 0
  · simp [hs k hz]
  have hn : y^k ≠ 0 := fun he => hz (by simp [p, he])
  rw [show Real.log (p y k) = k * Real.log y - (k+1 : ℕ) * Real.log (y+1) by
    rw [p, Real.log_div hn (by positivity), Real.log_pow, Real.log_pow]]
  push_cast
  ring

lemma formula (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : ∀ k, p y k = 0 → p x k = 0) :
    relEnt (thermal x) (thermal y) = ENNReal.ofReal (-gfun x x + gfun x y) := by
  have h := (((cross x x hx hx (fun _ => id)).sub (cross x y hx hy hs)).add
    (mass y hy).1).sub (mass x hx).1
  rw [show -gfun x x - -gfun x y + 1 - 1 = -gfun x x + gfun x y by ring] at h
  change HasSum (fun k => d (p x k) (p y k)) (-gfun x x + gfun x y) at h
  have hn (k : ℕ) : 0 ≤ d (p x k) (p y k) :=
    nonneg _ _ (by unfold p; positivity) (by unfold p; positivity) (hs k)
  rw [supform]
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hn h.summable, ENNReal.tsum_eq_iSup_sum]
  refine iSup_congr fun s => ?_
  rw [compress, compress, finiteD (I := ↥s) (fun i => p x i) (fun i => p y i) (fun i => hs i), Finset.sum_coe_sort s
    (fun k => d (p x k) (p y k)), ENNReal.ofReal_sum_of_nonneg (fun k _ => hn k)]

end ThermalRE
open ThermalRE

theorem solution (N₁ N₂ : ℝ) (hN₁ : 0 ≤ N₁) (hN₂ : 0 ≤ N₂) :
    relEnt (thermal N₁) (thermal N₂) =
        (if N₂ = 0 ∧ 0 < N₁ then ⊤ else ENNReal.ofReal (-gfun N₁ N₁ + gfun N₁ N₂)) ∧
    relEnt (thermal N₁) (thermal N₂) =
        (if N₂ = 0 ∧ 0 < N₁ then ⊤ else
          ENNReal.ofReal (-(N₁ + 1) * Real.log (N₁ + 1) + N₁ * Real.log N₁ +
            (N₁ + 1) * Real.log (N₂ + 1) - N₁ * Real.log N₂)) := by
  have main : relEnt (thermal N₁) (thermal N₂) =
      (if N₂ = 0 ∧ 0 < N₁ then ⊤ else ENNReal.ofReal (-gfun N₁ N₁ + gfun N₁ N₂)) := by
    by_cases h : N₂ = 0 ∧ 0 < N₁
    · rw [if_pos h]
      obtain ⟨rfl,hx⟩ := h
      apply top_unique
      rw [supform]
      refine le_iSup_of_le ({1} : Finset ℕ) ?_
      rw [compress, compress, finiteRelativeEntropy, if_neg]
      · intro h
        have hh := (ker _ _).mp h (⟨1, by simp⟩ : ↥({1} : Finset ℕ)) (by simp [p])
        change p N₁ 1 = 0 at hh
        exact (show 0 < p N₁ 1 by unfold p; positivity).ne' hh
    · rw [if_neg h]
      apply formula N₁ N₂ hN₁ hN₂
      intro k hk
      rcases hN₂.eq_or_lt with hy|hy
      · have hx : N₁ = 0 := le_antisymm (le_of_not_gt (fun hz => h ⟨hy.symm,hz⟩)) hN₁
        simpa only [hx, ← hy] using hk
      · exact False.elim ((show 0 < p N₂ k by unfold p; positivity).ne' hk)
  refine ⟨main, ?_⟩
  rw [main]
  split
  · rfl
  · congr 1
    unfold gfun
    ring

end
