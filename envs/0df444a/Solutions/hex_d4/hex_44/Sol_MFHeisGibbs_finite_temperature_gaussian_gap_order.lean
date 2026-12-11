-- Prove2me | solution 1 for MFHeisGibbs.finite_temperature_gaussian_gap_order
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T07:31:35.996901+00:00
-- url     : https://prove2.me/submissions/074bec37-dc99-44b5-afe8-55dabf6a5611

/- Adapted from Formal Papers, PaperLib and Tau Ceti. Apache 2.0.
Copyright (c) 2026 The PaperLib contributors and The Tau Ceti contributors. -/
import Mathlib
import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
import Definitions.hex_ed.hex_66.Def_MFHeisGibbs_Generators
import Definitions.hex_d8.hex_4e.Def_MFHeisGibbs_Gap
import Theorems.hex_83.hex_8a.Thm_MFHeisGibbs_finite_temperature_coherent_gap_order
import Theorems.hex_cf.hex_fa.Thm_MFHeisGibbs_corollary_6
import Theorems.hex_98.hex_c0.Thm_MFHeisGibbs_proposition_6
import Theorems.hex_4c.hex_3c.Thm_MFHeisGibbs_eq_27
import Theorems.hex_35.hex_e3.Thm_MFHeisGibbs_lemma_20_corollary_5
import Theorems.hex_7c.hex_07.Thm_MFHeisGibbs_magnetization_estimates
noncomputable section
set_option maxHeartbeats 2400000
section
namespace DaviesMissionPort
open scoped InnerProductSpace
end DaviesMissionPort
end
section
namespace DaviesMissionPort
open Matrix MFHeisGibbs ComplexConjugate
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
private theorem gibbsExp_posDef (n : ℕ) (t : ℝ) :
    (NormedSpace.exp ((-(t : ℂ)) • Hn n)).PosDef := by
  have h := (Hn_isHermitian n).smul (show IsSelfAdjoint (-(t : ℂ)) by simp [IsSelfAdjoint])
  exact h.isSelfAdjoint.exp_nonneg.posSemidef.posDef_iff_isUnit.mpr (Matrix.isUnit_exp _)
theorem partition_pos (n : ℕ) (β : ℝ) : 0 < partition β n :=
  (Complex.pos_iff.mp (gibbsExp_posDef n β).trace_pos).1
theorem rhoPow_posDef (n : ℕ) (β a : ℝ) : (rhoPow β a n).PosDef := by
  unfold rhoPow
  have hcoef : 0 < partition β n ^ (-a) := Real.rpow_pos_of_pos (partition_pos n β) _
  exact (gibbsExp_posDef n (a * β)).smul (Complex.pos_iff.mpr ⟨hcoef, by simp⟩)
@[instance_reducible] noncomputable def missionKMSCore (n : ℕ) (β : ℝ) : InnerProductSpace.Core ℂ (Op n) := by
  let R := rhoPow β (1 / 2) n
  have hR : R.PosDef := rhoPow_posDef n β _
  have hsquare : ∃ Q : Op n, IsUnit Q ∧ IsSelfAdjoint Q ∧ R = Q * Q :=
    CStarAlgebra.isStrictlyPositive_iff_exists_isUnit_and_isSelfAdjoint_and_eq_mul_self.mp
      hR.isStrictlyPositive
  let Q := hsquare.choose
  have hunit : IsUnit Q := hsquare.choose_spec.1
  have hHerm : IsSelfAdjoint Q := hsquare.choose_spec.2.1
  have hQQ : R = Q * Q := hsquare.choose_spec.2.2
  have hnorm (X : Op n) : kmsInner β X X =
      ((Q * X * Q)ᴴ * (Q * X * Q)).trace := by
    change (R * Xᴴ * R * X).trace = _
    rw [hQQ]
    simp only [conjTranspose_mul, hHerm.isHermitian.eq, mul_assoc]
    rw [Matrix.trace_mul_comm Q]
    simp only [mul_assoc]
  exact {
    inner := kmsInner β
    conj_inner_symm := by
      intro X Y
      change star (R * Yᴴ * R * X).trace = (R * Xᴴ * R * Y).trace
      rw [← Matrix.trace_conjTranspose]
      simp only [conjTranspose_mul, hR.isHermitian.eq, conjTranspose_conjTranspose, mul_assoc]
      rw [Matrix.trace_mul_comm R]
      simp only [mul_assoc]
    re_inner_nonneg := fun X ↦ by
      rw [hnorm]
      exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
    add_left := fun X Y Z ↦ by simp [kmsInner, Matrix.mul_add, Matrix.add_mul]
    smul_left := fun X Y r ↦ by simp [kmsInner]
    definite := fun X hx ↦ by
      rw [hnorm, Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at hx
      apply hunit.mul_left_cancel
      apply hunit.mul_right_cancel
      simpa using hx
  }
end DaviesMissionPort
end
section
namespace DaviesMissionPort
open MFHeisGibbs DaviesMFHeis
open scoped InnerProductSpace
end DaviesMissionPort
end
section
namespace DaviesMissionPort
open MFHeisGibbs DaviesMFHeis Matrix
open scoped ComplexOrder
theorem trace_gibbs (β : ℝ) (n : ℕ) : (rhoPow β 1 n).trace = 1 := by
  let W := NormedSpace.exp ((-(β : ℂ)) • Hn n)
  have hW : W.IsHermitian := (Hn_isHermitian n).smul
    (show IsSelfAdjoint (-(β : ℂ)) by simp [IsSelfAdjoint]) |>.exp
  have hstar : star W.trace = W.trace := by rw [← Matrix.trace_conjTranspose, hW.eq]
  have ht : ((partition β n : ℝ) : ℂ) = W.trace :=
    Complex.conj_eq_iff_re.mp hstar
  simp only [rhoPow, one_mul, Real.rpow_neg_one, Matrix.trace_smul, smul_eq_mul,
    Complex.ofReal_inv]
  change (partition β n : ℂ)⁻¹ * W.trace = 1
  rw [← ht, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (partition_pos n β).ne')]
theorem rhoHalf_sq (β : ℝ) (n : ℕ) :
    rhoPow β (1 / 2) n * rhoPow β (1 / 2) n = rhoPow β 1 n := by
  simp only [rhoPow, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul,
    ← Real.rpow_add (partition_pos n β), ← Matrix.exp_add_of_commute _ _ (Commute.refl _),
    ← add_smul, ← Complex.ofReal_neg, ← Complex.ofReal_add, one_mul]
  norm_num
  ring_nf
  rw [neg_smul]
  rfl
theorem kmsInner_one (β : ℝ) {n : ℕ} (X : Op n) :
    kmsInner β (1 : Op n) X = (rhoPow β 1 n * X).trace := by
  simp only [kmsInner, Matrix.conjTranspose_one, mul_one, rhoHalf_sq]
end DaviesMissionPort
end
section
open Matrix MFHeisGibbs DaviesMissionPort
namespace PhaseDiagram
theorem normal_upper_tail_pos (x : ℝ) : 0 < 1 - normalCdf x := by
  let μ := ProbabilityTheory.gaussianReal 0 1
  change 0 < 1 - ProbabilityTheory.cdf μ x
  rw [ProbabilityTheory.cdf_eq_real, ← MeasureTheory.probReal_compl_eq_one_sub measurableSet_Iic,
    Set.compl_Iic]
  apply ENNReal.toReal_pos _ (MeasureTheory.measure_ne_top _ _)
  intro hz
  have hv := ProbabilityTheory.gaussianReal_absolutelyContinuous' 0
    (one_ne_zero : (1 : NNReal) ≠ 0) hz
  simp at hv
theorem sector_energy_of_positive_gap {n : ℕ} (β : ℝ) (L : Module.End ℂ (Op n))
    (V : Set (Op n)) {r : ℝ} (hr : 0 < r) (hg : r ≤ sectorGap β L V)
    {X : Op n} (hx : X ∈ V) (hv : 0 < gibbsVar β X) :
    r * gibbsVar β X ≤ dirichlet β L X := by
  let S := {q : ℝ | ∃ Y ∈ V, 0 < gibbsVar β Y ∧ q = dirichlet β L Y / gibbsVar β Y}
  change r ≤ sInf S at hg
  have hb : BddBelow S := by
    by_contra h
    rw [Real.sInf_of_not_bddBelow h] at hg
    exact hr.not_ge hg
  exact (le_div_iff₀ hv).mp (hg.trans (csInf_le hb ⟨X,hx,hv,rfl⟩))
theorem restrict_positive_sector_bound {n : ℕ} (β : ℝ) (L : Module.End ℂ (Op n))
    (V : Set (Op n)) {r : ℝ} (hr : 0 < r) (hg : r ≤ sectorGap β L Set.univ)
    (hw : ∃ X ∈ V, 0 < gibbsVar β X) : r ≤ sectorGap β L V := by
  obtain ⟨X, hx, hv⟩ := hw
  refine le_csInf ⟨_, X, hx, hv, rfl⟩ ?_
  rintro q ⟨Y, _, hY, rfl⟩
  exact (le_div_iff₀ hY).mpr (sector_energy_of_positive_gap β L Set.univ hr hg (Set.mem_univ Y) hY)
theorem sector_centered_energy_of_positive_gap {n : ℕ} (β : ℝ) (L : Module.End ℂ (Op n))
    (V : Set (Op n)) {r : ℝ} (hr : 0 < r) (hg : r ≤ sectorGap β L V)
    {X : Op n} (hx : X ∈ V) (hc : kmsInner β 1 X = 0) :
    r * kmsNormSq β X ≤ dirichlet β L X := by
  have htr := (kmsInner_one β X).symm.trans hc
  have he : gibbsVar β X = kmsNormSq β X := by simp only [gibbsVar,htr,zero_smul,sub_zero]
  by_cases hX : X = 0
  · subst X
    simp [kmsNormSq,dirichlet,kmsInner]
  have hp : 0 < kmsNormSq β X := by
    let C := missionKMSCore n β
    let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
    let : InnerProductSpace ℂ (Op n) := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ _)
    exact (re_inner_self_pos (𝕜:=ℂ)).mpr hX
  rw [← he]
  exact sector_energy_of_positive_gap β L V hr hg hx (he.trans_gt hp)
end PhaseDiagram
end
section
namespace DaviesPort
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}
end DaviesPort
end
section
namespace DaviesMissionPort
open Matrix MFHeisGibbs DaviesMFHeis
variable {n : ℕ}
end DaviesMissionPort
end
section
namespace DaviesPort.SpinSymmetry
open Matrix MFHeisGibbs DaviesMFHeis DaviesMissionPort
variable {n : ℕ}
private theorem permU_one : permU (1 : Equiv.Perm (Fin n)) = 1 := by
  ext x y
  simp [permU, Matrix.one_apply, funext_iff]
theorem permU_mul_left (π : Equiv.Perm (Fin n)) (X : Op n) (x y : Fin n → Bool) :
    (permU π * X) x y = X (x ∘ π) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (x ∘ π)]
  · simp [permU, Function.comp_def]
  · intro w _ hw
    have h : ¬∀ k, x k = w (π.symm k) := fun h ↦ hw (funext fun j ↦ by simpa using (h (π j)).symm)
    simp [permU, h]
  · simp
theorem permU_mul (π τ : Equiv.Perm (Fin n)) : permU π * permU τ = permU (π * τ) := by
  ext x y
  rw [permU_mul_left]
  simp only [permU, Matrix.of_apply, Function.comp_apply]
  congr 1
  apply propext
  constructor
  · exact fun h k ↦ by simpa using h (π.symm k)
  · exact fun h k ↦ by simpa using h (π k)
theorem permU_adjoint (π : Equiv.Perm (Fin n)) : (permU π)ᴴ = permU π⁻¹ := by
  ext x y
  simp only [permU, Matrix.conjTranspose_apply, Matrix.of_apply, inv_inv]
  have q : (∀ k, y k = x (π⁻¹ k)) ↔ (∀ k, x k = y (π k)) := by
    constructor
    · exact fun h k ↦ by simpa using (h (π k)).symm
    · exact fun h k ↦ by simpa using (h (π⁻¹ k)).symm
  by_cases h : ∀ k, y k = x (π⁻¹ k)
  · rw [if_pos h, if_pos (q.mp h)]
    simp
  · rw [if_neg h, if_neg (mt q.mpr h)]
    simp
theorem permU_unitary (π : Equiv.Perm (Fin n)) :
    permU π ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change permU π * (permU π)ᴴ = 1
  rw [permU_adjoint, permU_mul, mul_inv_cancel, permU_one]
theorem tensorPow_one : tensorPow n (1 : Matrix Bool Bool ℂ) = 1 := by
  ext x y
  by_cases h : x = y
  · simp [h,tensorPow,Matrix.one_apply]
  · obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hn
      exact h (funext hn)
    simp only [tensorPow,Matrix.of_apply,Matrix.one_apply,if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]
theorem permU_mul_right (π : Equiv.Perm (Fin n)) (X : Op n) (x y : Fin n → Bool) :
    (X * permU π) x y = X x (y ∘ π.symm) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (y ∘ π.symm)]
  · simp [permU, Function.comp_def]
  · intro w _ hw
    have h : ¬∀ k, w k = y (π.symm k) := fun h ↦ hw (funext h)
    simp [permU,h]
  · simp
theorem permU_local (π : Equiv.Perm (Fin n)) (i : Fin n) (a : Fin 3) :
    permU π * pauliAt i a = pauliAt (π i) a * permU π := by
  ext x y
  rw [permU_mul_left, permU_mul_right]
  simp only [pauliAt, Matrix.of_apply, Function.comp_apply, π.symm_apply_apply]
  have h : (∀ k ≠ i, x (π k) = y k) ↔ ∀ k ≠ π i, x k = y (π.symm k) := by
    constructor
    · intro hx k hk
      have hi : π.symm k ≠ i := fun he ↦ hk (by rw [← he, π.apply_symm_apply])
      simpa using hx (π.symm k) hi
    · intro hx k hk
      simpa using hx (π k) (π.injective.ne hk)
  by_cases hleft : ∀ k ≠ i, x (π k) = y k
  · rw [if_pos hleft, if_pos (h.mp hleft)]
  · rw [if_neg hleft, if_neg (mt h.mpr hleft)]
theorem permU_commutes_Stot (π : Equiv.Perm (Fin n)) (a : Fin 3) :
    Commute (permU π) (Stot n a) := by
  change _ * _ = _ * _
  simp only [Stot, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul, permU_local]
  exact congrArg _ (Equiv.sum_comp π (fun i ↦ pauliAt i a * permU π))
theorem permU_commutes_casimir (π : Equiv.Perm (Fin n)) :
    Commute (permU π) (S2tot n) := by
  unfold S2tot
  exact Commute.sum_right _ _ _ fun a _ ↦
    (permU_commutes_Stot π a).mul_right (permU_commutes_Stot π a)
end DaviesPort.SpinSymmetry
end
section
open Matrix MFHeisGibbs DaviesMFHeis DaviesPort
namespace PhaseDiagram.Interchange
variable {n : ℕ}
theorem fixedSpace (X : Op n) : X ∈ Pn n ↔ X ∈ commSn n := by
  change _ ↔ X ∈ ⨅ _, _
  rw [Submodule.mem_iInf]
  simp only [LinearMap.mem_ker, adL, LinearMap.sub_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, sub_eq_zero]
  constructor
  · intro h π
    have all (i j : Fin n) (hne : i ≠ j) : Commute (swapOp i j) X := by
      rcases lt_or_gt_of_ne hne with hlt|hgt
      · exact (h i j hlt).symm
      · change permU (Equiv.swap i j) * X = X * permU (Equiv.swap i j)
        simpa [swapOp, Equiv.swap_comm j i] using (h j i hgt).symm
    induction π using Equiv.Perm.swap_induction_on with
    | one =>
      have he : permU (1 : Equiv.Perm (Fin n)) = 1 := by
        ext x y
        simp [permU, Matrix.one_apply, funext_iff]
      simp [he]
    | swap_mul π i j hne ih =>
      rw [← SpinSymmetry.permU_mul]
      exact (all i j hne).mul_left ih
  · intro h i j _
    exact (h (Equiv.swap i j)).symm
end PhaseDiagram.Interchange
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
open Matrix MFHeisGibbs DaviesMFHeis DaviesPort DaviesMissionPort
open scoped InnerProductSpace MatrixOrder ComplexOrder
namespace PhaseDiagram.Interchange
variable {n : ℕ}
private theorem commute_density (β : ℝ) (i j : Fin n) :
    Commute (rhoPow β (1 / 2) n) (swapOp i j) := by
  have h : Commute (Hn n) (swapOp i j) :=
    (SpinSymmetry.permU_commutes_casimir (Equiv.swap i j)).symm.smul_left _
  exact ((h.smul_left _).exp_left).smul_left _
theorem orthogonal (β : ℝ) (X : Op n) :
    (∀ Y ∈ Pn n, kmsInner β Y X = 0) ↔ X ∈ hsPerp (Pn n) := by
  let R := rhoPow β (1/2) n
  have hr : Rᴴ = R := (rhoPow_posDef n β _).isHermitian.eq
  have hu : IsUnit R := (rhoPow_posDef n β _).isStrictlyPositive.isUnit
  let u := hu.unit
  have hur : (u : Op n) = R := hu.unit_spec
  have adj : ((↑u⁻¹ : Op n))ᴴ = ↑u⁻¹ := by
    rw [Matrix.coe_units_inv, Matrix.conjTranspose_nonsing_inv, hur, hr]
  have hc (i j : Fin n) : Commute (u : Op n) (swapOp i j) := hur ▸ commute_density β i j
  constructor
  · intro h Y hY
    have hy : (↑u⁻¹ : Op n) * Y * ↑u⁻¹ ∈ Pn n := fun i j hij =>
      ((hc i j).units_inv_left.mul_left (hY i j hij : Commute Y _)).mul_left (hc i j).units_inv_left
    have he := h _ hy
    change (R * _ᴴ * R * X).trace = 0 at he
    simpa only [conjTranspose_mul, adj, ← hur, mul_assoc, Units.inv_mul_cancel_left,
      Units.mul_inv_cancel_left] using he
  · intro h Y hY
    have hy : R * Y * R ∈ Pn n := fun i j hij =>
      ((commute_density β i j).mul_left (hY i j hij : Commute Y _)).mul_left (commute_density β i j)
    simpa only [kmsInner, conjTranspose_mul, hr, mul_assoc, R] using h _ hy
end PhaseDiagram.Interchange
end
section
open Matrix MFHeisGibbs DaviesMFHeis DaviesPort DaviesMissionPort
open scoped InnerProductSpace
namespace PhaseDiagram
theorem centered_coercivity_of_permutation_sectors {n : ℕ} (β : ℝ) (L : Module.End ℂ (Op n))
    {a b : ℝ}
    (sym : ∀ X Y, kmsInner β X (L Y) = kmsInner β (L X) Y)
    (inv : ∀ X ∈ Pn n, L X ∈ Pn n)
    (hin : ∀ X ∈ Pn n, kmsInner β 1 X = 0 → a * kmsNormSq β X ≤ dirichlet β L X)
    (hout : ∀ X ∈ hsPerp (Pn n), b * kmsNormSq β X ≤ dirichlet β L X)
    (X : Op n) (center : kmsInner β 1 X = 0) :
    min a b * kmsNormSq β X ≤ dirichlet β L X := by
  let C := missionKMSCore n β
  let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Op n) := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ _)
  let V := commSn n
  obtain ⟨u,v,hx,_⟩ := Submodule.existsUnique_add_of_isCompl V.isCompl_orthogonal X
  let U : Op n := u
  let W : Op n := v
  have hu : U ∈ Pn n := (Interchange.fixedSpace U).mpr u.property
  have orth (Y : Op n) (hy : Y ∈ Pn n) : kmsInner β Y W = 0 :=
    v.property Y ((Interchange.fixedSpace Y).mp hy)
  have hw := (Interchange.orthogonal β W).mp orth
  have h1 : (1 : Op n) ∈ Pn n := by intro i j _; simp
  have hu0 : kmsInner β 1 U = 0 := by
    change inner ℂ (1 : Op n) X = 0 at center
    rw [← hx,inner_add_right] at center
    change _ + kmsInner β 1 W = 0 at center
    rw [orth 1 h1,add_zero] at center
    exact center
  have cross : inner ℂ U W = 0 := orth U hu
  have crossL : inner ℂ (L U) W = 0 := orth _ (inv U hu)
  have cross' : inner ℂ W U = 0 := inner_eq_zero_symm.mp cross
  have crossL' : inner ℂ W (L U) = 0 := inner_eq_zero_symm.mp crossL
  have crossR : inner ℂ U (L W) = 0 := (sym U W).trans crossL
  have hnorm : kmsNormSq β X = kmsNormSq β U + kmsNormSq β W := by
    change (inner ℂ X X).re = _
    rw [← hx]
    change (inner ℂ (U+W) (U+W)).re = _
    simp only [inner_add_left,inner_add_right,cross,cross',zero_add,add_zero,Complex.add_re]
    rfl
  have henergy : dirichlet β L X = dirichlet β L U + dirichlet β L W := by
    change (inner ℂ X (-(L X))).re = _
    rw [← hx]
    change (inner ℂ (U+W) (-(L (U+W)))).re = _
    simp only [map_add,inner_neg_right,inner_add_left,inner_add_right,crossL',crossR,
      add_zero,zero_add,Complex.neg_re,Complex.add_re]
    change _ = (inner ℂ U (-(L U))).re + (inner ℂ W (-(L W))).re
    simp only [inner_neg_right,Complex.neg_re,neg_add]
  rw [hnorm,henergy,mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_right (min_le_left a b) (C.re_inner_nonneg U)).trans
    (hin U hu hu0)) ((mul_le_mul_of_nonneg_right (min_le_right a b) (C.re_inner_nonneg W)).trans (hout W hw))
end PhaseDiagram
end
section
end
section
end
section
end
section
end
section
end
section
open Matrix MFHeisGibbs DaviesMissionPort DaviesPort DaviesMFHeis
open scoped InnerProductSpace
namespace PhaseDiagram
theorem gap_of_centered_coercivity {n : ℕ} (hn : 1 ≤ n) (β : ℝ) (L : Module.End ℂ (Op n))
    (ray : ScalarKernel L → specGap L = sInf {q : ℝ | ∃ X : Op n, X ≠ 0 ∧
      trace (rhoPow β 1 n * X) = 0 ∧ q = dirichlet β L X / kmsNormSq β X})
    (hZ : Stot n 2 ≠ 0) (htr : trace (rhoPow β 1 n * Stot n 2) = 0) (hone : L 1 = 0) (sym : ∀ X Y, kmsInner β X (L Y) = kmsInner β (L X) Y)
    {r : ℝ} (hr : 0 < r)
    (coercive : ∀ X, kmsInner β 1 X = 0 → r * kmsNormSq β X ≤ dirichlet β L X) :
    ScalarKernel L ∧ r ≤ specGap L := by
  let C := missionKMSCore n β
  let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Op n) := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ _)
  have hk : ScalarKernel L := by
    intro X
    constructor
    · intro hx
      let m := (rhoPow β 1 n * X).trace
      let Y := X - m • (1 : Op n)
      have hYcenter : kmsInner β 1 Y = 0 := by
        rw [kmsInner_one]
        simp [Y,m,Matrix.mul_sub,trace_gibbs]
      have hLY : L Y = 0 := by simp [Y,hx,hone]
      have hbound := coercive Y hYcenter
      have hE : dirichlet β L Y = 0 := by simp [dirichlet,hLY,kmsInner]
      rw [hE] at hbound
      have hy : Y = 0 := by
        by_contra h
        have hp : 0 < kmsNormSq β Y := (re_inner_self_pos (𝕜:=ℂ)).mpr h
        exact (not_lt_of_ge hbound) (mul_pos hr hp)
      exact ⟨m,sub_eq_zero.mp hy⟩
    · rintro ⟨c,rfl⟩
      simp [hone]
  refine ⟨hk, ?_⟩
  rw [ray hk]
  apply le_csInf
  · exact ⟨_,Stot n 2,hZ,htr,rfl⟩
  · rintro _ ⟨X,hX,hcenter,rfl⟩
    apply (le_div_iff₀ ((re_inner_self_pos (𝕜:=ℂ)).mpr hX)).mpr
    exact coercive X (by rw [kmsInner_one]; exact hcenter)
end PhaseDiagram
end
section
end
section
namespace Papers.arxiv_2607_21798
section
end
end Papers.arxiv_2607_21798
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
open Matrix MFHeisGibbs
namespace PhaseDiagram
private theorem main_magnetization_norm_floor (β : ℝ) (hβ : 0 ≤ β) :
    ∃ d > (0 : ℝ), ∀ n : ℕ, 2 ≤ n → d * (n:ℝ)^(1 + phase β) ≤ kmsNormSq β (Stot n 2) := by
  have eqn (n : ℕ) (hn : 2 ≤ n) : gibbsVar β (Stot n 2) = kmsNormSq β (Stot n 2) := by
    simp [gibbsVar,magnetization_estimates.1 β n hβ hn]
  rcases lt_trichotomy β 2 with hot | rfl | cold
  · obtain ⟨d,hd,bound⟩ := magnetization_estimates.2.1 β hβ hot
    refine ⟨d,hd,fun n hn => ?_⟩
    simpa [phase,hot,eqn n hn] using bound n hn
  · refine ⟨1/12288,by norm_num,fun n hn => ?_⟩
    have h := magnetization_estimates.2.2.2 n hn
    norm_num [phase] at *
    linarith
  · obtain ⟨d,hd,bound⟩ := magnetization_estimates.2.2.1 β cold
    refine ⟨d,hd,fun n hn => ?_⟩
    rw [show phase β = 1 by simp [phase,not_lt_of_ge cold.le,cold.ne'],
      show (1:ℝ)+1 = (2:ℕ) by norm_num,Real.rpow_natCast,← eqn n hn]
    exact bound n hn
theorem main_trial_scale {n a d v : ℝ} (hn : 0 < n) (hd : 0 < d)
    (hv : d*n^(1+a) ≤ v) : n/v ≤ d⁻¹*n^(-a) := by
  have hp : 0 < d*n^(1+a) := mul_pos hd (Real.rpow_pos_of_pos hn _)
  apply (div_le_iff₀ (hp.trans_le hv)).mpr
  calc
    n = d⁻¹*n^(-a)*(d*n^(1+a)) := by
      rw [Real.rpow_add hn,Real.rpow_one,Real.rpow_neg hn.le]
      field_simp [ne_of_gt hd,ne_of_gt (Real.rpow_pos_of_pos hn a)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hv (by positivity)
end PhaseDiagram
end
section
open Real Matrix MFHeisGibbs MeasureTheory ProbabilityTheory
namespace PhaseDiagram
theorem gaussian_kernel_overlap (f : ℝ → ℂ) {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) (ν μ : ℝ) :
    oftKernel β s f ν μ =
      Real.exp (-(β * (ν - μ)) ^ 2 / (8 * s ^ 2)) *
        ∫ u : ℝ, ‖f (u + β * ((ν + μ)/2))‖ ^ 2 ∂(gaussianReal (s^2/2) (s^2).toNNReal) := by
  let m := (ν + μ)/2
  let c := s^2/2 - β*m
  let E := Real.exp (-(β * (ν - μ)) ^ 2 / (8 * s ^ 2))
  let G := fun u : ℝ => gaussianPDFReal (s^2/2) (s^2).toNNReal u * ‖f (u + β*m)‖^2
  have hv : (s^2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hs)).ne'
  have hco : ((s^2).toNNReal : ℝ) = s^2 := by simp [sq_nonneg]
  have hsqrt : Real.sqrt (2 * Real.pi * s^2) = Real.sqrt (2 * Real.pi) * s := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
  have product (ω : ℝ) : gHat β s (ω-ν) * gHat β s (ω-μ) =
      β * E * gaussianPDFReal (s^2/2) (s^2).toNNReal (β*ω+c) := by
    simp only [gHat, gaussianPDFReal, hco, hsqrt]
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (by positivity), ← Real.exp_add]
    dsimp only [E, c, m]
    have hpow : - (β^2 * (ω-ν)^2) / (4*s^2) + - (β^2 * (ω-μ)^2) / (4*s^2) =
        - (β*(ν-μ))^2 / (8*s^2) + - (β*ω+(s^2/2 - β*((ν+μ)/2))-s^2/2)^2 / (2*s^2) := by
      field_simp
      ring
    rw [hpow, Real.exp_add]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hshift : (∫ ω : ℝ, G (β*ω+c)) = β⁻¹ * ∫ u, G u := by
    change (∫ ω : ℝ, (fun y => G (y+c)) (β*ω)) = _
    have eq := Measure.integral_comp_mul_left (fun y => G (y+c)) β
    simpa only [integral_add_right_eq_self G c, abs_of_pos (inv_pos.mpr hβ), smul_eq_mul] using eq
  rw [integral_gaussianReal_eq_integral_smul hv]
  change oftKernel β s f ν μ = E * ∫ u, G u
  calc
    _ = ∫ ω : ℝ, (β*E) * G (β*ω+c) := by
      apply integral_congr_ae
      filter_upwards [] with ω
      rw [mul_assoc, product]
      simp only [G, show β*ω+c+β*m=β*ω+s^2/2 by dsimp [c]; ring]
      ring
    _ = _ := by rw [integral_const_mul, hshift]; field_simp
end PhaseDiagram
end
section
open Set
namespace MFHeisGibbs
theorem rate_comparison {f : ℝ → ℂ} (hf : IsKMSFilter f) (x : ℝ) :
    cStar f * ‖fM x‖ ^ 2 ≤ ‖f x‖ ^ 2 ∧ ‖f x‖ ^ 2 ≤ ‖fM x‖ ^ 2 := by
  have negHalf (y : ℝ) (hy : y ≤ 0) : cStar f ≤ ‖f y‖ ^ 2 ∧ ‖f y‖ ^ 2 ≤ 1 := by
    refine ⟨csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; positivity⟩ ⟨y, hy, rfl⟩, ?_⟩
    nlinarith [hf.2.1 y, norm_nonneg (f y), sq_nonneg (1 - ‖f y‖),
      mul_nonneg (sub_nonneg.mpr (hf.2.1 y)) (add_nonneg (show (0:ℝ) ≤ 1 by norm_num) (norm_nonneg (f y)))]
  by_cases hx : x ≤ 0
  · simpa [fM, hx] using negHalf x hx
  · have h := negHalf (-x) (by linarith)
    have he : ‖f x‖ = Real.exp (-x / 2) * ‖f (-x)‖ := by
      conv_lhs => rw [hf.1.2 x]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Complex.norm_conj]
    rw [he, mul_pow]
    simp only [fM, if_neg hx, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    constructor
    · simpa [mul_comm] using mul_le_mul_of_nonneg_left h.1 (sq_nonneg (Real.exp (-x/2)))
    · simpa using mul_le_mul_of_nonneg_left h.2 (sq_nonneg (Real.exp (-x/2)))
theorem metropolis_KMS : IsKMSFilter fM := by
  have cont : Continuous fM := by
    apply continuous_if_le continuous_id continuous_const continuousOn_const
    · fun_prop
    · intro x hx
      change x = 0 at hx
      simp [hx]
  refine ⟨⟨cont, ?_⟩, ?_, ?_⟩
  · intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · rw [fM, if_pos hx.le, fM, if_neg (by linarith : ¬ -x ≤ 0)]
      rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add]
      rw [show -x / 2 + - -x / 2 = 0 by ring, Real.exp_zero, Complex.ofReal_one]
    · simp [fM]
    · simp only [fM, if_neg hx.not_ge, if_pos (neg_nonpos.mpr hx.le), map_one, mul_one]
  · intro x
    by_cases h : x ≤ 0
    · simp [fM,h]
    · rw [fM, if_neg h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by linarith)
  · have h : ((fun x => ‖fM x‖ ^ 2) '' Iic 0) = ({1} : Set ℝ) := by
      ext r
      constructor
      · rintro ⟨x, hx, rfl⟩
        simp [fM, show x ≤ 0 from hx]
      · rintro (rfl : r = 1)
        exact ⟨0, show (0 : ℝ) ≤ 0 by rfl, by simp [fM]⟩
    simp [cStar, h]
end MFHeisGibbs
end
section
open MeasureTheory ProbabilityTheory MFHeisGibbs
namespace PhaseDiagram
theorem oft_diagonal_pos {β s : ℝ} (hβ : 0 < β) (hs : 0 < s)
    {f : ℝ → ℂ} (hf : IsKMSFilter f) (u : ℝ) : 0 < oftKernel β s f u u := by
  let μ := gaussianReal (s^2/2) (s^2).toNNReal
  let g (x : ℝ) := ‖f (x+β*((u+u)/2))‖^2
  have positive (x : ℝ) : 0 < g x := by
    let y := x+β*((u+u)/2)
    have hM : 0 < ‖fM y‖^2 := by unfold fM; split_ifs <;> simp [Real.exp_ne_zero]
    exact (mul_pos hf.2.2 hM).trans_le (rate_comparison hf y).1
  have hint : Integrable g μ := by
    apply (integrable_const (μ := μ) (1 : ℝ)).mono'
    · exact ((hf.1.1.comp (continuous_id.add continuous_const)).norm.pow 2).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_pos (positive x)]
      simpa [g] using pow_le_pow_left₀ (norm_nonneg _) (hf.2.1 (x+β*((u+u)/2))) 2
  rw [gaussian_kernel_overlap f hβ hs]
  simp only [sub_self, mul_zero, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero, one_mul]
  apply (integral_pos_iff_support_of_nonneg (fun x => (positive x).le) hint).2
  have hsupp : Function.support g = Set.univ := Set.eq_univ_of_forall fun x => (positive x).ne'
  simp [hsupp, μ]
theorem bSigma_pos {s : ℝ} (hs : 0 < s) {f : ℝ → ℂ} (hf : IsKMSFilter f) :
    0 < bSigma s f := by
  have h := oft_diagonal_pos (β:=1) (by norm_num) hs hf 0
  rw [gaussian_kernel_overlap _ (by norm_num) hs] at h
  simpa [bSigma] using h
end PhaseDiagram
end
section
namespace HeisenbergPort
open Matrix
open scoped Matrix
variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k]
theorem specProj_cfc {H : Matrix d d ℂ} (hH : H.IsHermitian) (E : ℝ) :
    MFHeisGibbs.specProj hH E = cfc (Set.indicator {E} (1 : ℝ → ℝ)) H := by
  classical
  rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, MFHeisGibbs.specProj]
  have hd : (fun i => if hH.eigenvalues i = E then (1 : ℂ) else 0) =
      RCLike.ofReal ∘ (Set.indicator {E} (1 : ℝ → ℝ)) ∘ hH.eigenvalues := by
    funext i
    by_cases h : hH.eigenvalues i = E <;> simp [h, Function.comp_def]
  rw [hd]
  rfl
theorem bohrFrequencies_subtype {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    MFHeisGibbs.bohrFreqs hH =
      Finset.univ.image (fun p : MFHeisGibbs.specFinset hH × MFHeisGibbs.specFinset hH =>
        (p.1 : ℝ) - (p.2 : ℝ)) := by
  classical
  ext w
  simp only [MFHeisGibbs.bohrFreqs, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    true_and, Prod.exists, Subtype.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩
theorem bohrComponent_subtype {H : Matrix d d ℂ} (hH : H.IsHermitian) (A : Matrix d d ℂ) (w : ℝ) :
    MFHeisGibbs.bohrComp hH A w =
      ∑ p : MFHeisGibbs.specFinset hH × MFHeisGibbs.specFinset hH,
        if (p.1 : ℝ) - (p.2 : ℝ) = w then
          cfc (Set.indicator {(p.1 : ℝ)} (1 : ℝ → ℝ)) H * A *
            cfc (Set.indicator {(p.2 : ℝ)} (1 : ℝ → ℝ)) H else 0 := by
  classical
  let levels := MFHeisGibbs.specFinset hH
  let f (x y : ℝ) : Matrix d d ℂ :=
    if x - y = w then cfc (Set.indicator {x} (1 : ℝ → ℝ)) H * A *
      cfc (Set.indicator {y} (1 : ℝ → ℝ)) H else 0
  simp only [MFHeisGibbs.bohrComp, specProj_cfc, Fintype.sum_prod_type]
  change (∑ x ∈ levels, ∑ y ∈ levels, f x y) = ∑ x : levels, ∑ y : levels, f x y
  rw [Finset.sum_coe_sort levels (fun x : ℝ => ∑ y : levels, f x y)]
  exact Finset.sum_congr rfl fun x _ => (Finset.sum_coe_sort levels (f x)).symm
end HeisenbergPort
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {ι d a : Type*} [Fintype ι] [Fintype d] [Fintype a]
noncomputable def sectorFrequencies (energy : ι → ℝ) : Finset ℝ :=
  Finset.univ.image (fun p : ι × ι ↦ energy p.1 - energy p.2)
noncomputable def sectorComponent (energy : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : Matrix d d ℂ) (ω : ℝ) : Matrix d d ℂ :=
  ∑ p : ι × ι, if energy p.1 - energy p.2 = ω then P p.1 * J * P p.2 else 0
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {ι d a : Type*} [Fintype ι] [Fintype d] [Fintype a]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Matrix
variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}
end Matrix
namespace PaperLib.Matrix
open _root_.Matrix
variable {d 𝕜 : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]
noncomputable def eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) : Matrix d d 𝕜 :=
  cfc (Set.indicator {μ} 1) A
theorem eigenspaceProj_def (A : Matrix d d 𝕜) (μ : ℝ) :
    eigenspaceProj A μ = cfc (Set.indicator {μ} 1) A := by rfl
theorem isHermitian_eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) :
    (eigenspaceProj A μ).IsHermitian :=
  (cfc_predicate (Set.indicator {μ} (1 : ℝ → ℝ)) A : IsSelfAdjoint _).isHermitian
@[simp, grind =]
theorem eigenspaceProj_conjTranspose (A : Matrix d d 𝕜) (μ : ℝ) :
    (eigenspaceProj A μ)ᴴ = eigenspaceProj A μ :=
  (isHermitian_eigenspaceProj A μ).eq
theorem IsHermitian.sum_eigenspaceProj_of_subset_spectrum {A : Matrix d d 𝕜}
    (hA : A.IsHermitian) {s : Finset ℝ} (hs : spectrum ℝ A ⊆ ↑s) :
    ∑ μ ∈ s, eigenspaceProj A μ = 1 := by
  simp only [eigenspaceProj_def]
  rw [← cfc_sum (fun μ ↦ Set.indicator {μ} (1 : ℝ → ℝ)) A s
      (fun μ _ ↦ A.finite_real_spectrum.continuousOn _),
    ← cfc_one ℝ A hA.isSelfAdjoint]
  refine cfc_congr fun x hx ↦ ?_
  rw [Finset.sum_apply, Finset.sum_eq_single x]
  · simp
  · intro μ _ hμx
    exact Set.indicator_of_notMem (by simp [hμx.symm]) 1
  · intro hx'
    exact False.elim (hx' (hs hx))
end PaperLib.Matrix
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d a : Type*} [Fintype d] [DecidableEq d] [Fintype a]
noncomputable def energyLevels (H : Matrix d d ℂ) (hH : H.IsHermitian) : Finset ℝ :=
  Finset.univ.image hH.eigenvalues
theorem energyLevels_eq_spectrum (H : Matrix d d ℂ) (hH : H.IsHermitian) :
    (energyLevels H hH : Set ℝ) = spectrum ℝ H := by
  simp [energyLevels, hH.spectrum_real_eq_range_eigenvalues]
theorem sum_energyLevel_projectors (H : Matrix d d ℂ) (hH : H.IsHermitian) :
    ∑ μ ∈ energyLevels H hH, PaperLib.Matrix.eigenspaceProj H μ = 1 :=
  PaperLib.Matrix.IsHermitian.sum_eigenspaceProj_of_subset_spectrum hH
    (energyLevels_eq_spectrum H hH).ge
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]
omit [DecidableEq d] in
theorem sectorComponent_adjoint (E : ι → ℝ) (P : ι → Matrix d d ℂ)
    (hP : ∀ u, (P u).IsHermitian) (J : Matrix d d ℂ) (ω : ℝ) :
    (sectorComponent E P J ω)ᴴ = sectorComponent E P Jᴴ (-ω) := by
  classical
  unfold sectorComponent
  rw [Matrix.conjTranspose_sum]
  refine Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ ?_
  rintro ⟨x, y⟩
  dsimp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
  by_cases h : E x - E y = ω
  · have h' : E y - E x = -ω := by linarith
    simp only [h, h', ite_true, Matrix.conjTranspose_mul, (hP _).eq, mul_assoc]
  · have h' : E y - E x ≠ -ω := by intro he; apply h; linarith
    simp [h, h']
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d : Type*} [Fintype d] [DecidableEq d]
noncomputable def bohrComponent (H : Matrix d d ℂ) (hH : H.IsHermitian) (ω : ℝ)
    (X : Matrix d d ℂ) : Matrix d d ℂ :=
  sectorComponent (fun μ : energyLevels H hH ↦ (μ : ℝ))
    (fun μ ↦ PaperLib.Matrix.eigenspaceProj H μ.val) X ω
noncomputable abbrev bohrFrequencies (H : Matrix d d ℂ) (hH : H.IsHermitian) :=
  sectorFrequencies (fun μ : energyLevels H hH ↦ (μ : ℝ))
theorem sum_bohrComponent (H : Matrix d d ℂ) (hH : H.IsHermitian) (X : Matrix d d ℂ) :
    ∑ ω ∈ bohrFrequencies H hH, bohrComponent H hH ω X = X := by
  classical
  let E := fun μ : energyLevels H hH ↦ (μ : ℝ)
  let P := fun μ : energyLevels H hH ↦ PaperLib.Matrix.eigenspaceProj H μ.val
  have hmem (p : energyLevels H hH × energyLevels H hH) :
      E p.1 - E p.2 ∈ sectorFrequencies E :=
    Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
  have hsum : ∑ μ, P μ = 1 := by
    rw [Finset.sum_coe_sort]
    exact sum_energyLevel_projectors H hH
  change ∑ ω ∈ sectorFrequencies E, ∑ p : energyLevels H hH × energyLevels H hH,
    (if E p.1 - E p.2 = ω then P p.1 * X * P p.2 else 0) = X
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, hmem, ite_true, Fintype.sum_prod_type,
    ← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul, mul_one]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d : Type*} [Fintype d]
variable {ι a : Type*} [Fintype ι] [Fintype a]
variable [DecidableEq d]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix MatrixOrder ComplexOrder
variable {d : Type*} [Fintype d] [DecidableEq d]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix ComplexConjugate
variable {d a : Type*} [Fintype d] [DecidableEq d] [Fintype a]
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open scoped Matrix
variable {d a : Type*} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype a]
end Papers.arxiv_2607_21798
end
end
section
namespace DaviesMissionPort
open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
end DaviesMissionPort
end
section
open Matrix MFHeisGibbs Papers.arxiv_2607_21798 DaviesMissionPort
namespace PhaseDiagram
theorem mission_bohr_component {n : ℕ} (w : ℝ) (A : Op n) :
    MFHeisGibbs.bohrComp (Hn_isHermitian n) A w =
      bohrComponent (Hn n) (Hn_isHermitian n) w A := by
  have hH := Hn_isHermitian n
  have levels : energyLevels (Hn n) hH = MFHeisGibbs.specFinset hH := by
    apply Finset.coe_injective
    rw [energyLevels_eq_spectrum, hH.spectrum_real_eq_range_eigenvalues]
    simp [MFHeisGibbs.specFinset]
  rw [HeisenbergPort.bohrComponent_subtype, bohrComponent, sectorComponent, levels]
  rfl
end PhaseDiagram
end
section
namespace PhaseDiagram
open MFHeisGibbs Papers.arxiv_2607_21798
theorem mission_bohr_frequencies (n : ℕ) :
    bohrFrequencies (Hn n) (Hn_isHermitian n) = bohr n := by
  have lev : energyLevels (Hn n) (Hn_isHermitian n) = specFinset (Hn_isHermitian n) := by
    apply Finset.coe_injective
    rw [energyLevels_eq_spectrum, (Hn_isHermitian n).spectrum_real_eq_range_eigenvalues]
    simp [specFinset]
  change Finset.univ.image (fun p : energyLevels (Hn n) (Hn_isHermitian n) × energyLevels (Hn n) (Hn_isHermitian n) => (p.1 : ℝ) - (p.2 : ℝ)) = _
  rw [lev]
  exact (HeisenbergPort.bohrFrequencies_subtype _).symm
theorem sum_pauli_components {n : ℕ} (i : Fin n) (a : Fin 3) : ∑ ν ∈ bohr n, sig i a ν = pauliAt i a := by
  have h := sum_bohrComponent (Hn n) (Hn_isHermitian n) (pauliAt i a)
  rw [mission_bohr_frequencies] at h
  simpa only [sig, mission_bohr_component] using h
end PhaseDiagram
end
section
end
section
end
section
open Matrix MFHeisGibbs DaviesMFHeis
namespace PhaseDiagram
noncomputable def lindbladLinear (n : ℕ) :
    Module.End ℂ (Op n) →ₗ[ℂ] Module.End ℂ (Op n) where
  toFun := lindbladOf
  map_add' T U := by
    ext1 X
    simp [lindbladOf, add_mul, mul_add, smul_add]
    abel
  map_smul' c T := by
    ext1 X
    simp [lindbladOf, smul_sub, smul_add, Matrix.smul_mul, Matrix.mul_smul, smul_comm c]
end PhaseDiagram
end
section
section
section NormalizedStates
open scoped InnerProductSpace
namespace QuantumInformation
variable {H : Type*} [SeminormedAddCommGroup H]
variable [InnerProductSpace ℂ H]
end QuantumInformation
end NormalizedStates
section OperatorCommutators
namespace QuantumInformation
variable {R V : Type*}
def commutatorOp [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) : V →ₗ[R] V :=
  A ∘ₗ B - B ∘ₗ A
lemma commutatorOp_def [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) :
    commutatorOp A B = A ∘ₗ B - B ∘ₗ A :=
  rfl
@[simp, grind =]
lemma commutatorOp_apply [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) (v : V) :
    commutatorOp A B v = A (B v) - B (A v) :=
  rfl
end QuantumInformation
end OperatorCommutators
section QuantumCovarianceDefs
namespace QuantumInformation
variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
end QuantumInformation
end QuantumCovarianceDefs
section PauliOperators
open scoped InnerProductSpace
namespace QuantumInformation
def pauliZMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => -1
def pauliXMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 0
noncomputable def pauliYMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => -Complex.I
    | 1, 0 => Complex.I
    | 1, 1 => 0
@[simp, grind =]
lemma pauliZMat_apply_zero_zero : pauliZMat 0 0 = 1 := rfl
@[simp, grind =]
lemma pauliZMat_apply_zero_one : pauliZMat 0 1 = 0 := rfl
@[simp, grind =]
lemma pauliZMat_apply_one_zero : pauliZMat 1 0 = 0 := rfl
@[simp, grind =]
lemma pauliZMat_apply_one_one : pauliZMat 1 1 = -1 := rfl
@[simp, grind =]
lemma pauliXMat_apply_zero_zero : pauliXMat 0 0 = 0 := rfl
@[simp, grind =]
lemma pauliXMat_apply_zero_one : pauliXMat 0 1 = 1 := rfl
@[simp, grind =]
lemma pauliXMat_apply_one_zero : pauliXMat 1 0 = 1 := rfl
@[simp, grind =]
lemma pauliXMat_apply_one_one : pauliXMat 1 1 = 0 := rfl
@[simp, grind =]
lemma pauliYMat_apply_zero_zero : pauliYMat 0 0 = 0 := rfl
@[simp, grind =]
lemma pauliYMat_apply_zero_one : pauliYMat 0 1 = -Complex.I := rfl
@[simp, grind =]
lemma pauliYMat_apply_one_zero : pauliYMat 1 0 = Complex.I := rfl
@[simp, grind =]
lemma pauliYMat_apply_one_one : pauliYMat 1 1 = 0 := rfl
abbrev QubitSpace (n : ℕ) : Type :=
  EuclideanSpace ℂ (Fin n → Bool)
def bitSpin (b : Bool) : ℝ :=
  if b then -1 else 1
@[simp, grind =]
lemma bitSpin_false : bitSpin false = 1 :=
  rfl
@[simp, grind =]
lemma bitSpin_true : bitSpin true = -1 :=
  rfl
def diagBasisOp {n : ℕ} (f : (Fin n → Bool) → ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ (f x : ℂ) * ψ.ofLp x)
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]
@[simp, grind =]
lemma diagBasisOp_apply {n : ℕ} (f : (Fin n → Bool) → ℝ) (ψ : QubitSpace n)
    (x : Fin n → Bool) :
    (diagBasisOp f ψ).ofLp x = (f x : ℂ) * ψ.ofLp x :=
  rfl
def pauliZOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  diagBasisOp (fun x ↦ bitSpin (x i))
@[simp, grind =]
lemma pauliZOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliZOp i ψ).ofLp x = (bitSpin (x i) : ℂ) * ψ.ofLp x :=
  rfl
def bitFlip {n : ℕ} (i : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x i (!x i)
lemma bitFlip_apply {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i x = Function.update x i (!x i) :=
  rfl
@[simp, grind =]
lemma bitFlip_same {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i x i = !x i := by
  simp [bitFlip_apply]
lemma bitFlip_ne {n : ℕ} {i j : Fin n} (x : Fin n → Bool) (h : j ≠ i) :
    bitFlip i x j = x j := by
  simp [bitFlip_apply, h]
@[simp, grind =]
lemma bitFlip_bitFlip {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i (bitFlip i x) = x := by
  simp [bitFlip_apply]
lemma bitFlip_involutive {n : ℕ} (i : Fin n) :
    Function.Involutive (bitFlip i) :=
  bitFlip_bitFlip i
def bitFlipEquiv {n : ℕ} (i : Fin n) : Equiv.Perm (Fin n → Bool) :=
  (bitFlip_involutive i).toPerm
@[simp, grind =]
lemma bitFlipEquiv_apply {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlipEquiv i x = bitFlip i x := by
  simp [bitFlipEquiv]
def pauliXOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (bitFlip i x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp, grind =]
lemma pauliXOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliXOp i ψ).ofLp x = ψ.ofLp (bitFlip i x) :=
  rfl
noncomputable def pauliYOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ -Complex.I * (bitSpin (x i) : ℂ) * ψ.ofLp (bitFlip i x))
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]
@[simp, grind =]
lemma pauliYOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliYOp i ψ).ofLp x = -Complex.I * (bitSpin (x i) : ℂ) * ψ.ofLp (bitFlip i x) :=
  rfl
end QuantumInformation
end PauliOperators
end
end
section
section
section CommutatorRingAlgebra
namespace QuantumInformation
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
@[simp]
lemma commutatorOp_self (A : V →ₗ[R] V) : commutatorOp A A = 0 := by
  rw [commutatorOp_def, sub_self]
end QuantumInformation
end CommutatorRingAlgebra
end
end
section
section
open scoped InnerProductSpace
namespace QuantumInformation
variable {n : ℕ}
lemma pauliYMat_isHermitian : pauliYMat.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] lemma bitSpin_mul_self (b : Bool) : bitSpin b * bitSpin b = 1 := by cases b <;> simp
@[simp] lemma bitSpin_not (b : Bool) : bitSpin (!b) = -bitSpin b := by cases b <;> simp
lemma isSymmetric_diagBasisOp (f : (Fin n → Bool) → ℝ) : (diagBasisOp f).IsSymmetric := by
  intro ψ φ
  simp only [PiLp.inner_apply, diagBasisOp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
lemma diagBasisOp_comp (f g : (Fin n → Bool) → ℝ) :
    diagBasisOp f ∘ₗ diagBasisOp g = diagBasisOp (f * g) := by ext ψ x; simp [mul_assoc]
@[simp] lemma commutatorOp_diagBasisOp (f g : (Fin n → Bool) → ℝ) :
    commutatorOp (diagBasisOp f) (diagBasisOp g) = 0 := by
  rw [commutatorOp_def, diagBasisOp_comp, diagBasisOp_comp, mul_comm, sub_self]
lemma isSymmetric_pauliZOp (i : Fin n) : (pauliZOp i).IsSymmetric :=
  isSymmetric_diagBasisOp (fun x ↦ bitSpin (x i))
@[simp] lemma pauliZOp_comp_self (i : Fin n) : pauliZOp i ∘ₗ pauliZOp i = LinearMap.id := by
  ext ψ x; simp [← mul_assoc, ← Complex.ofReal_mul]
@[simp] lemma commutatorOp_pauliZOp (i j : Fin n) : commutatorOp (pauliZOp i) (pauliZOp j) = 0 :=
  commutatorOp_diagBasisOp _ _
lemma bitFlip_comm (i j : Fin n) (x : Fin n → Bool) :
    bitFlip j (bitFlip i x) = bitFlip i (bitFlip j x) := by
  by_cases hij : i = j; · subst hij; rfl
  rw [bitFlip_apply j, bitFlip_ne x (Ne.symm hij), bitFlip_apply i x,
    Function.update_comm hij, ← bitFlip_apply j x, ← bitFlip_ne x hij, ← bitFlip_apply i]
lemma bitFlip_ne_self (i : Fin n) (x : Fin n → Bool) : bitFlip i x ≠ x := by
  intro h; have hi := congrFun h i; rw [bitFlip_same] at hi; cases x i <;> simp at hi
@[simp] lemma pauliXOp_comp_self (i : Fin n) : pauliXOp i ∘ₗ pauliXOp i = LinearMap.id := by
  ext ψ x; simp [pauliXOp_apply]
lemma isSymmetric_pauliXOp (i : Fin n) : (pauliXOp i).IsSymmetric := by
  intro ψ φ; simp only [PiLp.inner_apply, pauliXOp_apply, RCLike.inner_apply]
  exact Finset.sum_equiv (bitFlipEquiv i) (fun _ ↦ by simp) fun x _ ↦ by simp
@[simp] lemma commutatorOp_pauliXOp (i j : Fin n) : commutatorOp (pauliXOp i) (pauliXOp j) = 0 := by
  ext ψ x; simp [commutatorOp_apply, pauliXOp_apply, bitFlip_comm i j x]
@[simp] lemma pauliYOp_comp_self (i : Fin n) : pauliYOp i ∘ₗ pauliYOp i = LinearMap.id := by
  ext ψ x; cases h : x i <;> simp [pauliYOp_apply, h, ← mul_assoc]
lemma isSymmetric_pauliYOp (i : Fin n) : (pauliYOp i).IsSymmetric := by
  intro ψ φ; simp only [PiLp.inner_apply, pauliYOp_apply, RCLike.inner_apply, map_mul, map_neg,
    Complex.conj_I, Complex.conj_ofReal]
  refine Finset.sum_equiv (bitFlipEquiv i) (fun _ ↦ by simp) fun x _ ↦ ?_
  simp only [bitFlipEquiv_apply, bitFlip_same, bitFlip_bitFlip, bitSpin_not, Complex.ofReal_neg]
  ring
@[simp] lemma commutatorOp_pauliYOp (i j : Fin n) : commutatorOp (pauliYOp i) (pauliYOp j) = 0 := by
  ext ψ x; by_cases hij : i = j; · subst hij; simp
  simp only [commutatorOp_apply, LinearMap.zero_apply, PiLp.sub_apply, WithLp.ofLp_zero,
    Pi.zero_apply, pauliYOp_apply, bitFlip_ne _ (Ne.symm hij), bitFlip_ne _ hij,
    bitFlip_comm i j x]; ring
end QuantumInformation
end
end
section
section
open scoped Matrix Pointwise Kronecker MatrixGroups
namespace QuantumInformation
section SingleQubitPauliGroup
private lemma zmod4_cases {P : ZMod 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ k : ZMod 4, P k
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
noncomputable def pauliPhase (k : ZMod 4) : ℂ :=
  Complex.I ^ k.val
lemma pauliPhase_def (k : ZMod 4) : pauliPhase k = Complex.I ^ k.val :=
  rfl
@[simp, grind =]
lemma pauliPhase_zero : pauliPhase 0 = 1 := by
  simp [pauliPhase_def]
@[simp, grind =]
lemma pauliPhase_one : pauliPhase 1 = Complex.I := by
  rw [pauliPhase_def, show (1 : ZMod 4).val = 1 from rfl, pow_one]
@[simp, grind =]
lemma pauliPhase_two : pauliPhase 2 = -1 := by
  rw [pauliPhase_def, show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq]
@[simp, grind =]
lemma pauliPhase_three : pauliPhase 3 = -Complex.I := by
  rw [pauliPhase_def, show (3 : ZMod 4).val = 3 from rfl, show (3 : ℕ) = 2 + 1 from rfl,
    pow_succ, Complex.I_sq, neg_one_mul]
private lemma complex_I_pow_mod_four (n : ℕ) : Complex.I ^ (n % 4) = Complex.I ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
lemma pauliPhase_add (k m : ZMod 4) : pauliPhase (k + m) = pauliPhase k * pauliPhase m := by
  rw [pauliPhase_def, ZMod.val_add, complex_I_pow_mod_four, pow_add]
  rfl
lemma prod_pauliPhase {ι : Type*} (s : Finset ι) (f : ι → ZMod 4) :
    ∏ i ∈ s, pauliPhase (f i) = pauliPhase (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has, pauliPhase_add, ih]
@[simp]
lemma star_pauliPhase (k : ZMod 4) : star (pauliPhase k) = pauliPhase (-k) := by
  induction k using zmod4_cases
  · simp
  · rw [show -(1 : ZMod 4) = 3 from rfl]; simp
  · rw [show -(2 : ZMod 4) = 2 from rfl]; simp
  · rw [show -(3 : ZMod 4) = 1 from rfl]; simp
def pauliZMatC : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliZMat.map Complex.ofReal
@[simp, grind =]
lemma pauliZMatC_apply (i j : Fin 2) : pauliZMatC i j = (pauliZMat i j : ℂ) :=
  rfl
def pauliXMatC : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliXMat.map Complex.ofReal
@[simp, grind =]
lemma pauliXMatC_apply (i j : Fin 2) : pauliXMatC i j = (pauliXMat i j : ℂ) :=
  rfl
private lemma pauliZMatC_isHermitian : pauliZMatC.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma pauliXMatC_isHermitian : pauliXMatC.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
noncomputable def pauliBitMat (x z : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  match x, z with
  | false, false => 1
  | true, false => pauliXMatC
  | false, true => pauliZMatC
  | true, true => pauliYMat
@[simp] lemma pauliBitMat_false_false : pauliBitMat false false = 1 := rfl
@[simp] lemma pauliBitMat_true_false : pauliBitMat true false = pauliXMatC := rfl
@[simp] lemma pauliBitMat_false_true : pauliBitMat false true = pauliZMatC := rfl
@[simp] lemma pauliBitMat_true_true : pauliBitMat true true = pauliYMat := rfl
lemma pauliBitMat_isHermitian (x z : Bool) : (pauliBitMat x z).IsHermitian := by
  cases x <;> cases z
  · exact Matrix.isHermitian_one
  · exact pauliZMatC_isHermitian
  · exact pauliXMatC_isHermitian
  · exact pauliYMat_isHermitian
def pauliMulPhase (x₁ z₁ x₂ z₂ : Bool) : ZMod 4 :=
  match x₁, z₁, x₂, z₂ with
  | false, false, _, _ => 0
  | _, _, false, false => 0
  | true, false, false, true => 3
  | true, false, true, true => 1
  | false, true, true, false => 1
  | false, true, true, true => 3
  | true, true, true, false => 3
  | true, true, false, true => 1
  | true, false, true, false => 0
  | false, true, false, true => 0
  | true, true, true, true => 0
@[simp]
lemma pauliMulPhase_self (x z : Bool) : pauliMulPhase x z x z = 0 := by
  cases x <;> cases z <;> rfl
lemma pauliBitMat_mul (x₁ z₁ x₂ z₂ : Bool) :
    pauliBitMat x₁ z₁ * pauliBitMat x₂ z₂ =
      pauliPhase (pauliMulPhase x₁ z₁ x₂ z₂) • pauliBitMat (xor x₁ x₂) (xor z₁ z₂) := by
  cases x₁ <;> cases z₁ <;> cases x₂ <;> cases z₂ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauliMulPhase, Matrix.mul_apply,
      Fin.sum_univ_two]
end SingleQubitPauliGroup
end QuantumInformation
end
end
section
section
open scoped Matrix MatrixGroups
namespace QuantumInformation
section MultiQubitPauliGroup
noncomputable def pauliNMat {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun a b ↦
    pauliPhase k *
      ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i))
lemma pauliNMat_def {n : ℕ} (k : ZMod 4) (x z a b : Fin n → Bool) :
    pauliNMat k x z a b = pauliPhase k *
      ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) :=
  rfl
@[simp]
lemma pauliNMat_zero_false_false {n : ℕ} :
    pauliNMat (n := n) 0 (fun _ ↦ false) (fun _ ↦ false) = 1 := by
  ext a b
  rw [pauliNMat_def, pauliPhase_zero, one_mul]
  by_cases hab : a = b
  · subst hab; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    rw [Matrix.one_apply_ne hab]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hne : finTwoEquiv.symm (a i) ≠ finTwoEquiv.symm (b i) :=
      finTwoEquiv.symm.injective.ne hi
    simp [Matrix.one_apply_ne hne]
lemma pauliNMat_mul {n : ℕ} (k₁ k₂ : ZMod 4) (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    pauliNMat k₁ x₁ z₁ * pauliNMat k₂ x₂ z₂ =
      pauliNMat (k₁ + k₂ + ∑ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i))
        (fun i ↦ xor (x₁ i) (x₂ i)) (fun i ↦ xor (z₁ i) (z₂ i)) := by
  classical
  ext a c
  rw [Matrix.mul_apply, pauliNMat_def]
  have hsum :
      (∑ b : Fin n → Bool, pauliNMat k₁ x₁ z₁ a b * pauliNMat k₂ x₂ z₂ b c) =
        (pauliPhase k₁ * pauliPhase k₂) *
          ∑ b : Fin n → Bool, ∏ i : Fin n,
            pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) *
              pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm (b i)) (finTwoEquiv.symm (c i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [pauliNMat_def, pauliNMat_def, Finset.prod_mul_distrib]
    ring
  rw [hsum, ← Fintype.prod_sum fun i b' ↦
    pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
      pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i))]
  have hfactor : ∀ i : Fin n,
      (∑ b' : Bool,
        pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
          pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i))) =
        pauliPhase (pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i)) *
          pauliBitMat (xor (x₁ i) (x₂ i)) (xor (z₁ i) (z₂ i))
            (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (c i)) := by
    intro i
    rw [Fintype.sum_equiv finTwoEquiv.symm
        (fun b' ↦ pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
          pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i)))
        (fun b'' ↦ pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) b'' *
          pauliBitMat (x₂ i) (z₂ i) b'' (finTwoEquiv.symm (c i)))
        (fun _ ↦ rfl),
      ← Matrix.mul_apply, pauliBitMat_mul]
    rfl
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, prod_pauliPhase, pauliPhase_add, pauliPhase_add]
  ring
@[simp]
lemma pauliNMat_conjTranspose {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (pauliNMat k x z)ᴴ = pauliNMat (-k) x z := by
  ext b a
  rw [Matrix.conjTranspose_apply, pauliNMat_def, pauliNMat_def, star_mul, star_pauliPhase,
    mul_comm _ (pauliPhase (-k))]
  congr 1
  change (starRingEnd ℂ)
      (∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i))) =
    ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (b i)) (finTwoEquiv.symm (a i))
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hH := congrFun (congrFun (pauliBitMat_isHermitian (x i) (z i)).eq
    (finTwoEquiv.symm (b i))) (finTwoEquiv.symm (a i))
  simpa [Matrix.conjTranspose_apply] using hH
lemma pauliNMat_mem_unitaryGroup {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    pauliNMat k x z ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliNMat_conjTranspose,
    pauliNMat_mul]
  have hz : ∀ i : Fin n, pauliMulPhase (x i) (z i) (x i) (z i) = 0 := fun i ↦ pauliMulPhase_self _ _
  simp_rw [hz, Finset.sum_const_zero, add_neg_cancel, add_zero, Bool.xor_self,
    pauliNMat_zero_false_false]
noncomputable def pauliNUnitary {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨pauliNMat k x z, pauliNMat_mem_unitaryGroup k x z⟩
@[simp, grind =]
lemma coe_pauliNUnitary {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (pauliNUnitary k x z : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliNMat k x z :=
  rfl
noncomputable def pauliSiteX {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (Function.update (fun _ ↦ false) i true) (fun _ ↦ false)
lemma pauliSiteX_def {n : ℕ} (i : Fin n) :
    pauliSiteX i = pauliNUnitary 0 (Function.update (fun _ ↦ false) i true) (fun _ ↦ false) :=
  rfl
noncomputable def pauliSiteY {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (Function.update (fun _ ↦ false) i true)
    (Function.update (fun _ ↦ false) i true)
lemma pauliSiteY_def {n : ℕ} (i : Fin n) :
    pauliSiteY i =
      pauliNUnitary 0 (Function.update (fun _ ↦ false) i true)
        (Function.update (fun _ ↦ false) i true) :=
  rfl
noncomputable def pauliSiteZ {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (fun _ ↦ false) (Function.update (fun _ ↦ false) i true)
lemma pauliSiteZ_def {n : ℕ} (i : Fin n) :
    pauliSiteZ i = pauliNUnitary 0 (fun _ ↦ false) (Function.update (fun _ ↦ false) i true) :=
  rfl
private lemma pauliBitMat_mul_eq_apply {n : ℕ} (i : Fin n) (x z : Fin n → Bool)
    (hother : ∀ j ≠ i, x j = false ∧ z j = false) (ψ : QubitSpace n) (a : Fin n → Bool) :
    (Matrix.toEuclideanLin (pauliNMat (n := n) 0 x z) ψ).ofLp a =
      (pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (a i)) * ψ.ofLp a) +
        (pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (!(a i))) *
          ψ.ofLp (bitFlip i a)) := by
  classical
  change (pauliNMat (n := n) 0 x z *ᵥ ψ.ofLp) a = _
  rw [Matrix.mulVec]
  simp only [dotProduct, pauliNMat_def, pauliPhase_zero, one_mul]
  have hprod_vanish : ∀ b : Fin n → Bool, (∃ j ≠ i, b j ≠ a j) →
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) =
        0 := by
    intro b ⟨j, hji, hba⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    obtain ⟨hxj, hzj⟩ := hother j hji
    rw [hxj, hzj, pauliBitMat_false_false,
      Matrix.one_apply_ne (finTwoEquiv.symm.injective.ne hba.symm)]
  have hrest_one : ∀ b : Fin n → Bool, (∀ j ≠ i, b j = a j) →
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) =
        pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) := by
    intro b hb
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have h1 : (∏ j ∈ Finset.univ.erase i,
        pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hji := (Finset.mem_erase.mp hj).1
      obtain ⟨hxj, hzj⟩ := hother j hji
      rw [hxj, hzj, hb j hji, pauliBitMat_false_false, Matrix.one_apply_eq]
    rw [h1, mul_one]
  have hsub : ∀ b : Fin n → Bool, b ≠ a → b ≠ bitFlip i a →
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) *
        ψ.ofLp b = 0 := by
    intro b hba hbfa
    suffices h : ∃ j ≠ i, b j ≠ a j by rw [hprod_vanish b h, zero_mul]
    by_contra hnone
    push Not at hnone
    by_cases hbi : b i = a i
    · exact hba (funext fun j ↦ if hj : j = i then hj ▸ hbi else hnone j hj)
    · have hbni : b i = !(a i) := by cases hb' : b i <;> cases ha' : a i <;> simp_all
      exact hbfa (funext fun j ↦ if hj : j = i then by simp [hj, hbni]
        else by simp [bitFlip_ne a hj, hnone j hj])
  have hmem : bitFlip i a ∈ Finset.univ.erase a :=
    Finset.mem_erase.mpr ⟨bitFlip_ne_self i a, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) _ hmem]
  have hzero : (∑ b ∈ (Finset.univ.erase a).erase (bitFlip i a),
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) *
        ψ.ofLp b) = 0 :=
    Finset.sum_eq_zero fun b hb ↦ hsub b (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
      (Finset.mem_erase.mp hb).1
  rw [hzero, add_zero, hrest_one a (fun _ _ ↦ rfl),
    hrest_one (bitFlip i a) (fun j hji ↦ bitFlip_ne a hji), bitFlip_same]
theorem toEuclideanLin_pauliSiteZ {n : ℕ} (i : Fin n) :
    Matrix.toEuclideanLin ((pauliSiteZ i : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliZOp i := by
  ext ψ a
  rw [pauliSiteZ_def, coe_pauliNUnitary, pauliBitMat_mul_eq_apply i _ _ (fun j hj ↦ by simp [hj]),
    pauliZOp_apply]
  cases a i <;> simp [finTwoEquiv]
theorem toEuclideanLin_pauliSiteX {n : ℕ} (i : Fin n) :
    Matrix.toEuclideanLin ((pauliSiteX i : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliXOp i := by
  ext ψ a
  rw [pauliSiteX_def, coe_pauliNUnitary, pauliBitMat_mul_eq_apply i _ _ (fun j hj ↦ by simp [hj]),
    pauliXOp_apply]
  cases a i <;> simp [finTwoEquiv]
theorem toEuclideanLin_pauliSiteY {n : ℕ} (i : Fin n) :
    Matrix.toEuclideanLin ((pauliSiteY i : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliYOp i := by
  ext ψ a
  rw [pauliSiteY_def, coe_pauliNUnitary, pauliBitMat_mul_eq_apply i _ _ (fun j hj ↦ by simp [hj]),
    pauliYOp_apply]
  cases a i <;> simp [finTwoEquiv]
end MultiQubitPauliGroup
end QuantumInformation
end
end
section
section
namespace Papers.arxiv_2607_21798
open QuantumInformation Matrix
noncomputable def sitePauli {n : ℕ} (axis : Fin 3) (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ![(pauliSiteX i).val, (pauliSiteY i).val, (pauliSiteZ i).val] axis
@[simp] theorem sitePauli_x {n : ℕ} (i : Fin n) :
    sitePauli 0 i = (pauliSiteX i).val := rfl
@[simp] theorem sitePauli_y {n : ℕ} (i : Fin n) :
    sitePauli 1 i = (pauliSiteY i).val := rfl
@[simp] theorem sitePauli_z {n : ℕ} (i : Fin n) :
    sitePauli 2 i = (pauliSiteZ i).val := rfl
noncomputable def siteSpin {n : ℕ} (axis : Fin 3) (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (1 / 2 : ℂ) • sitePauli axis i
private theorem sitePauli_mul_self {n : ℕ} (a : Fin 3) (i : Fin n) :
    sitePauli a i * sitePauli a i = 1 := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_one]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · rw [sitePauli_x]
    simpa only [← toEuclideanLin_pauliSiteX] using pauliXOp_comp_self i
  · rw [sitePauli_y]
    simpa only [← toEuclideanLin_pauliSiteY] using pauliYOp_comp_self i
  · rw [sitePauli_z]
    simpa only [← toEuclideanLin_pauliSiteZ] using pauliZOp_comp_self i
theorem siteSpin_sq {n : ℕ} (a : Fin 3) (i : Fin n) :
    (siteSpin a i)^2 = (1 / 4 : ℂ) • 1 := by
  rw [siteSpin, pow_two, Matrix.smul_mul, Matrix.mul_smul, sitePauli_mul_self, smul_smul]
  norm_num
end Papers.arxiv_2607_21798
end
end
section
section
namespace Papers.arxiv_2607_21798
open Filter Asymptotics
end Papers.arxiv_2607_21798
end
end
section
namespace HeisenbergPort
open Matrix QuantumInformation Papers.arxiv_2607_21798
open scoped Matrix
private theorem pauli_single_entry {n : ℕ} (i : Fin n) (u v : Fin n → Bool)
    (huv : ∀ j ≠ i, u j = false ∧ v j = false) (a b : Fin n → Bool) :
    pauliNMat 0 u v a b =
      if ∀ j ≠ i, a j = b j then
        pauliBitMat (u i) (v i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) else 0 := by
  classical
  rw [pauliNMat_def, pauliPhase_zero, one_mul]
  by_cases h : ∀ j ≠ i, a j = b j
  · rw [if_pos h]
    apply Finset.prod_eq_single i
    · intro j _ hji
      simp [huv j hji, h j hji]
    · simp
  · rw [if_neg h]
    push Not at h
    obtain ⟨j, hji, hab⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [huv j hji, hab]
theorem pauliAt_eq_sitePauli {n : ℕ} (i : Fin n) (a : Fin 3) :
    MFHeisGibbs.pauliAt i a = sitePauli a i := by
  ext x y
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
    simp only [sitePauli_x, sitePauli_y, sitePauli_z, pauliSiteX_def, pauliSiteY_def,
      pauliSiteZ_def, coe_pauliNUnitary, MFHeisGibbs.pauliAt, Matrix.of_apply] <;>
    rw [pauli_single_entry i _ _ (by intro j hj; simp [hj])] <;>
    split_ifs <;> first | rfl | (cases hx : x i <;> cases hy : y i <;> simp [MFHeisGibbs.pauli, finTwoEquiv])
end HeisenbergPort
end
section
open Matrix MFHeisGibbs Papers.arxiv_2607_21798
namespace PhaseDiagram
theorem local_pauli_sq {n : ℕ} (i : Fin n) (a : Fin 3) : pauliAt i a * pauliAt i a = 1 := by
  have h := congrArg ((4:ℂ) • ·) (siteSpin_sq a i)
  rw [HeisenbergPort.pauliAt_eq_sitePauli]
  norm_num [siteSpin, pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h
  exact h
end PhaseDiagram
end
section
open Filter Topology Matrix MFHeisGibbs Papers.arxiv_2607_21798
namespace PhaseDiagram
theorem pauli_dissipator {n : ℕ} (i : Fin n) (a : Fin 3) : lindbladLinear n (sandwich (pauliAt i a)) =
    conjMap (pauliAt i a) (pauliAt i a) - LinearMap.id := by
  ext1 Y
  simp [lindbladLinear, lindbladOf, sandwich, conjMap, (pauliAt_isHermitian i a).eq, local_pauli_sq,
    ← two_smul ℂ, smul_smul]
end PhaseDiagram
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
end
section
open Matrix MFHeisGibbs
open scoped Pointwise
namespace PhaseDiagram
private theorem eigen_smul_rate {n : ℕ} (L : Module.End ℂ (Op n)) (r : ℝ) (hr : 0 < r)
    (z : ℂ) : ((r:ℂ) • L).HasEigenvalue ((r:ℂ)*z) ↔ L.HasEigenvalue z := by
  have hc : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  constructor
  · intro h
    obtain ⟨X, hX⟩ := h.exists_hasEigenvector
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ?_, hX.2⟩
    have e := congrArg (fun Y : Op n => (r:ℂ)⁻¹ • Y) hX.apply_eq_smul
    simpa only [LinearMap.smul_apply,smul_smul,← mul_assoc,inv_mul_cancel₀ hc,one_smul,one_mul] using e
  · intro h
    obtain ⟨X, hX⟩ := h.exists_hasEigenvector
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ?_, hX.2⟩
    simp only [LinearMap.smul_apply,hX.apply_eq_smul,smul_smul]
theorem specGap_scale_pos {n : ℕ} (L : Module.End ℂ (Op n)) (r : ℝ) (hr : 0 < r) :
    specGap ((r:ℂ) • L) = r * specGap L := by
  let S (A : Module.End ℂ (Op n)) := {t : ℝ | ∃ z : ℂ, z ≠ 0 ∧ A.HasEigenvalue z ∧ t = -z.re}
  have hc : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hs : S ((r:ℂ) • L) = r • S L := by
    ext t
    constructor
    · rintro ⟨z, hz, h, rfl⟩
      let w := z / (r:ℂ)
      have hw : (r:ℂ) * w = z := by dsimp [w]; field_simp
      have he := (eigen_smul_rate L r hr w).mp (hw ▸ h)
      refine ⟨-w.re, ⟨w,div_ne_zero hz hc,he,rfl⟩,?_⟩
      change r * -w.re = -z.re
      conv_rhs => rw [← hw]
      simp [Complex.mul_re]
    · rintro ⟨u,⟨w, hne, h, rfl⟩,rfl⟩
      refine ⟨(r:ℂ)*w,mul_ne_zero hc hne,(eigen_smul_rate L r hr w).mpr h,?_⟩
      simp [Complex.mul_re, smul_eq_mul]
  change sInf (S ((r:ℂ) • L)) = r * sInf (S L)
  rw [hs,Real.sInf_smul_of_nonneg hr.le]
  rfl
theorem gaussian_hot_coherent (s : ℝ) (f : ℝ → ℂ) (n : ℕ) :
    LFall 0 s f n = (bSigma s f : ℂ) • LC 0 fM n := by
  have jump (i : Fin n) (a : Fin 3) : sigFilter (fun ν => fM (0*ν)) i a = pauliAt i a := by
    simpa [sigFilter, bohrFilter, fM, bohr, sig] using sum_pauli_components i a
  change (if (0 : ℝ) = 0 then LF0 s f n else LF 0 s f n) =
    (bSigma s f : ℂ) • lindbladLinear n (transC (fun ν => fM (0*ν)) n)
  simp only [if_true, LF0, transC, jump, map_sum, pauli_dissipator]
theorem gaussian_hot_gap_order (s : ℝ) (f : ℝ → ℂ) (hs : 0 < s) (hf : IsKMSFilter f)
    (coherent : GapOrder (LC 0 fM) (phase 0)) : GapOrder (LFall 0 s f) (phase 0) := by
  let r := bSigma s f
  have hr : 0 < r := bSigma_pos hs hf
  have hc : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  obtain ⟨c, h₁, C, h₂, bounds⟩ := coherent
  refine ⟨r*c,mul_pos hr h₁,r*C,mul_pos hr h₂,?_⟩
  intro n hn
  obtain ⟨kernel, lo, hi⟩ := bounds n hn
  rw [gaussian_hot_coherent]
  change ScalarKernel ((r:ℂ) • LC 0 fM n) ∧ _
  refine ⟨fun X => ?_,?_,?_⟩
  · simpa only [LinearMap.smul_apply,smul_eq_zero,hc,false_or] using kernel X
  · rw [specGap_scale_pos _ _ hr,mul_assoc]
    exact mul_le_mul_of_nonneg_left lo hr.le
  · rw [specGap_scale_pos _ _ hr,mul_assoc]
    exact mul_le_mul_of_nonneg_left hi hr.le
end PhaseDiagram
end
section
end
section
namespace DaviesPort.SpinSymmetry
open Matrix MFHeisGibbs DaviesMFHeis
theorem covariant_preserves_commSn (n : ℕ) (L : Module.End ℂ (Op n))
    (cov : ∀ π X, L (Delta 1 π X) = Delta 1 π (L X)) {X : Op n} (hX : X ∈ commSn n) :
    L X ∈ commSn n := by
  rw [commSn, Submodule.mem_iInf] at hX ⊢
  intro π
  let P := permU π
  have hU := permU_unitary π
  have h₁ : Pᴴ * P = 1 := hU.1
  have h₂ : P * Pᴴ = 1 := hU.2
  have hc := hX π
  change P * X - X * P = 0 at hc
  have fixed : P * X * Pᴴ = X := by rw [sub_eq_zero.mp hc, mul_assoc, h₂, mul_one]
  have h := cov π X
  change L ((tensorPow n 1 * P) * X * (tensorPow n 1 * P)ᴴ) =
    (tensorPow n 1 * P) * L X * (tensorPow n 1 * P)ᴴ at h
  rw [tensorPow_one, one_mul, fixed] at h
  change P * L X - L X * P = 0
  apply sub_eq_zero.mpr
  simpa only [mul_assoc, h₁, mul_one] using congrArg (fun Z ↦ Z * P) h.symm
end DaviesPort.SpinSymmetry
end
open Matrix MFHeisGibbs DaviesMissionPort DaviesMFHeis DaviesPort
namespace PhaseDiagram
theorem gaussian_order_of_corollary_six (β s : ℝ) (hβ : 0 < β) (hs : 0 < s)
    (f : ℝ → ℂ) (hf : IsKMSFilter f) (coherent : GapOrder (LC β f) (phase β))
    (sector : ∀ n : ℕ, 2 ≤ n →
      (cStar f * β / (54 * s * Real.sqrt (2 * Real.pi))) *
        Real.exp (-β - 2 * β^2/s^2 - (β+s^2/2)^2/(2*s^2)) ≤
          sectorGap β (LF β s f n) (hsPerp (Pn n)) ∧
      cStar f * (1-normalCdf (max (s/2) (β/(2*s)))) * sectorGap β (LC β f n) (Pn n) ≤
        sectorGap β (LF β s f n) (Pn n)) : GapOrder (LFall β s f) (phase β) := by
  let a := cStar f * (1-normalCdf (max (s/2) (β/(2*s))))
  let b := (cStar f * β / (54 * s * Real.sqrt (2 * Real.pi))) *
        Real.exp (-β - 2 * β^2/s^2 - (β+s^2/2)^2/(2*s^2))
  have ha : 0 < a := mul_pos hf.2.2 (normal_upper_tail_pos _)
  have hb : 0 < b := by dsimp [b]; have := hf.2.2; positivity
  obtain ⟨c,hc,_,_,coh⟩ := coherent
  obtain ⟨d,hd,mag⟩ := main_magnetization_norm_floor β hβ.le
  refine ⟨min (a*c) b,lt_min (mul_pos ha hc) hb,d⁻¹,inv_pos.mpr hd,?_⟩
  intro n hn
  simp only [LFall,if_neg hβ.ne']
  let L := LF β s f n
  let scale := (n:ℝ)^(-phase β)
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 := zero_lt_one.trans_le hn1
  have hp : 0 < scale := Real.rpow_pos_of_pos hn0 _
  have hs1 : scale ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos hn1
    unfold phase
    split_ifs <;> norm_num
  let r := min (a*c) b * scale
  have hr : 0 < r := mul_pos (lt_min (mul_pos ha hc) hb) hp
  have hcold := coh n hn
  have eq := ((eq_27 f hf s hs β hβ.le n hn (LC β f n) (by simp)).2.2.2.2 hcold.1).2
  have vEq : gibbsVar β (Stot n 2) = kmsNormSq β (Stot n 2) := by
    simp [gibbsVar,magnetization_estimates.1 β n hβ.le hn]
  have vpos : 0 < gibbsVar β (Stot n 2) := by
    rw [vEq]
    exact (mul_pos hd (Real.rpow_pos_of_pos hn0 _)).trans_le (mag n hn)
  have hZ : Stot n 2 ∈ Pn n := by
    apply (Interchange.fixedSpace _).mpr
    rw [commSn,Submodule.mem_iInf]
    intro π
    exact sub_eq_zero.mpr (SpinSymmetry.permU_commutes_Stot π 2).eq
  obtain ⟨hOut,hIn⟩ := sector n hn
  have inside : a * (c * scale) ≤ sectorGap β L (Pn n) :=
    (mul_le_mul_of_nonneg_left
      (restrict_positive_sector_bound β _ (Pn n) (mul_pos hc hp) (eq ▸ hcold.2.1)
        ⟨_,hZ,vpos⟩) ha.le).trans hIn
  have sym : ∀ X Y, kmsInner β X (L Y) = kmsInner β (L X) Y :=
    (eq_27 f hf s hs β hβ.le n hn L (by simp [L, LFall, hβ.ne'])).2.1
  have inv (X : Op n) (hX : X ∈ Pn n) : L X ∈ Pn n := by
    apply (Interchange.fixedSpace _).mpr
    apply SpinSymmetry.covariant_preserves_commSn n L _ ((Interchange.fixedSpace _).mp hX)
    intro π Y
    exact LinearMap.congr_fun (((lemma_20_corollary_5 f hf.1 s hs β hβ.le n hn).2.2.2 L (by simp [L, LFall, hβ.ne']) 1 π).1) Y
  have hin : r ≤ a*(c*scale) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) hp.le
  have hout : r ≤ b :=
    (mul_le_of_le_one_right (lt_min (mul_pos ha hc) hb).le hs1).trans (min_le_right _ _)
  have h1 : (1 : Op n) ∈ Pn n := by intro i j _; simp
  have combined := centered_coercivity_of_permutation_sectors β L sym inv
    (a:=r) (b:=r)
    (fun _ hX h0 => sector_centered_energy_of_positive_gap β L _ hr (hin.trans inside) hX h0)
    (fun X hX => sector_centered_energy_of_positive_gap β L _ hr (hout.trans hOut) hX
      ((Interchange.orthogonal β X).mpr hX 1 h1))
  have one : L 1 = 0 := by simp [L,LF,lindbladOf,← two_smul ℂ,smul_smul]
  obtain ⟨kernel,lower⟩ := gap_of_centered_coercivity (by omega) β L
    (fun hk => ((eq_27 f hf s hs β hβ.le n hn L (by simp [L, LFall, hβ.ne'])).2.2.2.2 hk).1)
    (by intro hz; simp [hz,gibbsVar,kmsNormSq,kmsInner] at vpos)
    (magnetization_estimates.1 β n hβ.le hn) one sym hr
    (by simpa only [min_self] using combined)
  refine ⟨kernel,lower,((proposition_6 f hf β hβ s hs n hn).2).trans ?_⟩
  rw [vEq]
  exact main_trial_scale hn0 hd (mag n hn)
end PhaseDiagram
open MFHeisGibbs PhaseDiagram
theorem solution : ∀ f : ℝ → ℂ, IsKMSFilter f → ∀ s : ℝ, 0 < s → ∀ β : ℝ, 0 ≤ β → GapOrder (LFall β s f) (phase β) := by
  intro f hf s hs β hβ
  rcases hβ.eq_or_lt with h | hp
  · subst β
    exact gaussian_hot_gap_order s f hs hf (finite_temperature_coherent_gap_order fM metropolis_KMS 0 le_rfl)
  · apply gaussian_order_of_corollary_six β s hp hs f hf (finite_temperature_coherent_gap_order f hf β hβ)
    intro n hn
    have h := corollary_6 f hf β hp s hs n hn
    exact ⟨h.2.1,h.2.2 _ (by simp)⟩
