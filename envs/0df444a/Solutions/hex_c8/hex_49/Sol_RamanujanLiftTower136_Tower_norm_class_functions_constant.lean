-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.norm_class_functions_constant
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:18:32.929438+00:00
-- url     : https://prove2.me/submissions/68d22bf3-edc5-4933-bd4d-d10dc5252a86

import Definitions.hex_2b.hex_8b.Def_RamanujanLiftTower136_Tower_NormClasses
import Theorems.hex_bc.hex_b7.Thm_RamanujanLiftTower136_Tower_narrow_class_number_one

namespace RamanujanLiftTower136.Tower
open Classical QuadraticAlgebra

def bil (x y : D) : F := x.re*y.re + x.imI*y.imI + 3*(x.imJ*y.imJ) + 3*(x.imK*y.imK)

lemma smul_comp (a : OF) (x : D) : a • x = (a : F) • x := by
  rw [← algebraMap_smul F a x]

noncomputable def bilL : D →ₗ[OF] D →ₗ[OF] F :=
  LinearMap.mk₂ OF bil
    (fun x x' y => by simp only [bil, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
      QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add]; ring)
    (fun a x y => by
      rw [smul_comp, Algebra.smul_def a (bil x y)]
      show bil ((a : F) • x) y = (a : F) * bil x y
      simp only [bil, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
        QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, smul_eq_mul]; ring)
    (fun x y y' => by simp only [bil, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
      QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add]; ring)
    (fun a x y => by
      rw [smul_comp, Algebra.smul_def a (bil x y)]
      show bil x ((a : F) • y) = (a : F) * bil x y
      simp only [bil, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
        QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, smul_eq_mul]; ring)

lemma nrd_eq_bil (x : D) : nrd x = bilL x x := by
  simp [bilL, bil, nrd]; ring


lemma r_integral : IsIntegral ℤ r := by
  refine ⟨Polynomial.X^2 - Polynomial.C 17, by monicity!, ?_⟩
  simp [r]; ext <;> simp [pow_two]

def rO : OF := ⟨r, r_integral⟩

lemma exists_den (z : F) : ∃ d : ℕ, 0 < d ∧ ∃ w : OF, (w : F) = (d : F) * z := by
  obtain ⟨p, q⟩ := z
  refine ⟨p.den * q.den, Nat.mul_pos p.pos q.pos, ((p.num * q.den : ℤ) : OF) + ((q.num * p.den : ℤ) : OF) * rO, ?_⟩
  push_cast
  show ((p.num : F) * (q.den : F) + (q.num : F) * (p.den : F) * r) = _
  ext
  · simp [r]; rw [← Rat.mul_den_eq_num p]; ring
  · simp [r]; rw [← Rat.mul_den_eq_num q]; ring

lemma exists_den_finset (T : Finset F) : ∃ d : ℕ, 0 < d ∧ ∀ z ∈ T, ∃ w : OF, (w : F) = (d : F) * z := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a T ha ih =>
    obtain ⟨d, hd, hT⟩ := ih
    obtain ⟨e, he, w, hw⟩ := exists_den a
    refine ⟨d * e, Nat.mul_pos hd he, ?_⟩
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact ⟨(d : OF) * w, by push_cast; linear_combination (d : F) * hw⟩
    · obtain ⟨w', hw'⟩ := hT z hz
      exact ⟨(e : OF) * w', by push_cast; linear_combination (e : F) * hw'⟩


lemma sqrt17_sq' : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)

lemma tauPlus_mul' (x y : F) : tauPlus (x * y) = tauPlus x * tauPlus y := by
  unfold tauPlus; simp only [re_mul, im_mul]; push_cast
  linear_combination (-((x.im : ℝ) * y.im)) * sqrt17_sq'

lemma tauMinus_mul' (x y : F) : tauMinus (x * y) = tauMinus x * tauMinus y := by
  unfold tauMinus; simp only [re_mul, im_mul]; push_cast
  linear_combination (-((x.im : ℝ) * y.im)) * sqrt17_sq'

lemma tauPlus_add (x y : F) : tauPlus (x + y) = tauPlus x + tauPlus y := by
  unfold tauPlus; simp; ring

lemma tauMinus_add (x y : F) : tauMinus (x + y) = tauMinus x + tauMinus y := by
  unfold tauMinus; simp; ring

lemma tauPlus_three : tauPlus 3 = 3 := by unfold tauPlus; simp
lemma tauMinus_three : tauMinus 3 = 3 := by unfold tauMinus; simp

lemma eq_zero_of_tau (z : F) (h1 : tauPlus z = 0) (h2 : tauMinus z = 0) : z = 0 := by
  unfold tauPlus at h1; unfold tauMinus at h2
  have hre : (z.re : ℝ) = 0 := by linarith
  have him : (z.im : ℝ) * Real.sqrt 17 = 0 := by linarith
  have hs : Real.sqrt 17 ≠ 0 := by positivity
  have him' : (z.im : ℝ) = 0 := by
    rcases mul_eq_zero.1 him with h | h
    · exact h
    · exact absurd h hs
  ext
  · exact_mod_cast hre
  · exact_mod_cast him'

lemma nrd_ne_zero (x : D) (hx : x ≠ 0) : nrd x ≠ 0 := by
  intro h
  have hp : tauPlus (nrd x) = 0 := by rw [h]; simp [tauPlus]
  have hm : tauMinus (nrd x) = 0 := by rw [h]; simp [tauMinus]
  simp only [nrd, pow_two, tauPlus_add, tauPlus_mul', tauPlus_three] at hp
  simp only [nrd, pow_two, tauMinus_add, tauMinus_mul', tauMinus_three] at hm
  apply hx
  have a1 : tauPlus x.re = 0 := by nlinarith [mul_self_nonneg (tauPlus x.re), mul_self_nonneg (tauPlus x.imI), mul_self_nonneg (tauPlus x.imJ), mul_self_nonneg (tauPlus x.imK)]
  have a2 : tauPlus x.imI = 0 := by nlinarith [mul_self_nonneg (tauPlus x.re), mul_self_nonneg (tauPlus x.imI), mul_self_nonneg (tauPlus x.imJ), mul_self_nonneg (tauPlus x.imK)]
  have a3 : tauPlus x.imJ = 0 := by nlinarith [mul_self_nonneg (tauPlus x.re), mul_self_nonneg (tauPlus x.imI), mul_self_nonneg (tauPlus x.imJ), mul_self_nonneg (tauPlus x.imK)]
  have a4 : tauPlus x.imK = 0 := by nlinarith [mul_self_nonneg (tauPlus x.re), mul_self_nonneg (tauPlus x.imI), mul_self_nonneg (tauPlus x.imJ), mul_self_nonneg (tauPlus x.imK)]
  have b1 : tauMinus x.re = 0 := by nlinarith [mul_self_nonneg (tauMinus x.re), mul_self_nonneg (tauMinus x.imI), mul_self_nonneg (tauMinus x.imJ), mul_self_nonneg (tauMinus x.imK)]
  have b2 : tauMinus x.imI = 0 := by nlinarith [mul_self_nonneg (tauMinus x.re), mul_self_nonneg (tauMinus x.imI), mul_self_nonneg (tauMinus x.imJ), mul_self_nonneg (tauMinus x.imK)]
  have b3 : tauMinus x.imJ = 0 := by nlinarith [mul_self_nonneg (tauMinus x.re), mul_self_nonneg (tauMinus x.imI), mul_self_nonneg (tauMinus x.imJ), mul_self_nonneg (tauMinus x.imK)]
  have b4 : tauMinus x.imK = 0 := by nlinarith [mul_self_nonneg (tauMinus x.re), mul_self_nonneg (tauMinus x.imI), mul_self_nonneg (tauMinus x.imJ), mul_self_nonneg (tauMinus x.imK)]
  apply QuaternionAlgebra.ext
  · exact eq_zero_of_tau _ a1 b1
  · exact eq_zero_of_tau _ a2 b2
  · exact eq_zero_of_tau _ a3 b3
  · exact eq_zero_of_tau _ a4 b4


lemma F_inv_nat'' (k : ℕ) (hk : k ≠ 0) : ((k : F))⁻¹ = ⟨1/k, 0⟩ := by
  apply inv_eq_of_mul_eq_one_right
  ext <;> simp; field_simp

lemma norm_principal (hN : narrowClassOne) (I : Set D) (hI : fullLattice I) :
    ∃ y : F, totallyPositive y ∧ idealNorm I = principalIdeal y := by
  obtain ⟨L, hL, ⟨s, hs⟩, hspan⟩ := hI
  let T : Finset F := (s ×ˢ s).image (fun p => bilL p.1 p.2)
  obtain ⟨d, hd, hT⟩ := exists_den_finset T
  let μ : F →ₗ[OF] F := LinearMap.mulLeft OF (d : F)
  let ν : F →ₗ[OF] F := LinearMap.mulLeft OF ((d : F)⁻¹)
  let ι : OF →ₗ[OF] F := Algebra.linearMap OF F
  have hdF : (d : F) ≠ 0 := by exact_mod_cast hd.ne'
  have hNle : idealNorm I ≤ Submodule.span OF (T : Set F) := by
    unfold idealNorm; rw [Submodule.span_le]; rintro _ ⟨x, hx, rfl⟩
    rw [← hL] at hx
    rw [nrd_eq_bil]
    have : bilL x x ∈ Submodule.map₂ bilL L L := Submodule.apply_mem_map₂ _ hx hx
    rw [← hs, Submodule.map₂_span_span] at this
    have hset : ((T : Set F)) = Set.image2 (fun m n => (bilL m) n) (s : Set D) (s : Set D) := by
      ext z; simp [T, Set.mem_image2, Prod.exists, and_assoc]
    rw [hset]; exact this
  let P := (idealNorm I).map μ
  have hP : P ≤ LinearMap.range ι := by
    calc P ≤ (Submodule.span OF (T : Set F)).map μ := Submodule.map_mono hNle
      _ = Submodule.span OF (μ '' (T : Set F)) := Submodule.map_span _ _
      _ ≤ LinearMap.range ι := by
        rw [Submodule.span_le]; rintro _ ⟨z, hz, rfl⟩
        obtain ⟨w, hw⟩ := hT z hz
        exact ⟨w, by simpa [μ, ι] using hw⟩
  let J0 : Ideal OF := P.comap ι
  have hJ0 : idealAsModule J0 = P := by
    unfold idealAsModule
    show Submodule.span OF (ι '' (J0 : Set OF)) = P
    rw [Submodule.span_image, Submodule.span_eq, Submodule.map_comap_eq_self hP]
  have hne : J0 ≠ ⊥ := by
    intro h0
    obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
      by_contra hc
      push Not at hc
      have : Submodule.span F I ≤ ⊥ := by
        rw [Submodule.span_le]; intro x hx; simp [hc x hx]
      rw [hspan] at this
      exact one_ne_zero ((Submodule.eq_bot_iff _).1 (le_bot_iff.1 this) 1 trivial)
    have hm : μ (nrd x) ∈ P := Submodule.mem_map_of_mem (Submodule.subset_span ⟨x, hxI, rfl⟩)
    rw [← hJ0, h0] at hm
    unfold idealAsModule at hm
    simp at hm
    exact mul_ne_zero hdF (nrd_ne_zero x hx0) (by simpa [μ] using hm)
  obtain ⟨y, hy, hyP⟩ := hN J0 hne
  rw [hJ0] at hyP
  refine ⟨(d : F)⁻¹ * y, ?_, ?_⟩
  · rw [F_inv_nat'' d hd.ne']
    have h1 : tauPlus (⟨1/d, 0⟩ : F) = 1/d := by simp [tauPlus]
    have h2 : tauMinus (⟨1/d, 0⟩ : F) = 1/d := by simp [tauMinus]
    have hdpos : (0 : ℝ) < 1/d := by positivity
    exact ⟨by rw [tauPlus_mul', h1]; exact mul_pos hdpos hy.1,
      by rw [tauMinus_mul', h2]; exact mul_pos hdpos hy.2⟩
  · have hcomp : ν.comp μ = LinearMap.id := LinearMap.ext fun z => by simp [μ, ν, hdF]
    have : idealNorm I = P.map ν := by
      show _ = ((idealNorm I).map μ).map ν
      rw [← Submodule.map_comp, hcomp, Submodule.map_id]
    rw [this, hyP]; unfold principalIdeal; rw [Submodule.map_span, Set.image_singleton]; rfl


theorem ncf_of_nco (hN : narrowClassOne) (n : ℕ) (h : IdealClass → ℂ)
    (hh : factorsThroughNorm (levelOrder n) h) (c c' : IdealClass)
    (hc : c ∈ classSet (levelOrder n)) (hc' : c' ∈ classSet (levelOrder n)) :
    h c = h c' := by
  obtain ⟨I, hI, rfl⟩ := hc
  obtain ⟨J, hJ, rfl⟩ := hc'
  obtain ⟨yI, hyI, eI⟩ := norm_principal hN I hI.1.1
  obtain ⟨yJ, hyJ, eJ⟩ := norm_principal hN J hJ.1.1
  have hyI0 : yI ≠ 0 := by
    rintro rfl; have := hyI.1; simp [tauPlus] at this
  have hinv : tauPlus yI * tauPlus yI⁻¹ = 1 ∧ tauMinus yI * tauMinus yI⁻¹ = 1 := by
    rw [← tauPlus_mul', ← tauMinus_mul', mul_inv_cancel₀ hyI0]
    constructor <;> simp [tauPlus, tauMinus]
  have p1 : 0 < tauPlus yI⁻¹ := by
    by_contra hneg; push Not at hneg; nlinarith [hyI.1]
  have p2 : 0 < tauMinus yI⁻¹ := by
    by_contra hneg; push Not at hneg; nlinarith [hyI.2]
  refine hh I J hI hJ ⟨yJ * yI⁻¹, ⟨?_, ?_⟩, ?_⟩
  · rw [tauPlus_mul']; exact mul_pos hyJ.1 p1
  · rw [tauMinus_mul']; exact mul_pos hyJ.2 p2
  · rw [eJ, eI]; unfold principalIdeal
    rw [Submodule.span_mul_span, Set.singleton_mul_singleton, inv_mul_cancel_right₀ hyI0]

end RamanujanLiftTower136.Tower

open RamanujanLiftTower136.Tower in
theorem solution (n : ℕ) (h : IdealClass → ℂ)
    (hh : factorsThroughNorm (levelOrder n) h) (c c' : IdealClass)
    (hc : c ∈ classSet (levelOrder n)) (hc' : c' ∈ classSet (levelOrder n)) :
    h c = h c' := ncf_of_nco narrow_class_number_one n h hh c c' hc hc'
