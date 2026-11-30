-- Prove2me | solution 1 for LefebvreVariations.sphere_packing_constant_dim5_lower
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T15:15:29.787044+00:00
-- url     : https://prove2.me/submissions/ebac8fd8-24ff-4c68-a4ca-7a7f1e4c524d

import Definitions.hex_e7.hex_0f.Def_TenChallenges_SpherePacking
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

open scoped BigOperators ENNReal
open Module MeasureTheory Metric Filter Topology

set_option autoImplicit false

/-
The lattice-counting method follows Secousses's proof of D4_density on Prove2Me,
submission ef3cb91c-a210-49c6-aa62-04ce8e92e0ce. The argument below uses only the
lower sandwich inequality and applies it to a basis of the five-dimensional lattice.
-/

private theorem density_at_least_of_basis
    (n : ℕ) (hn : 0 < n) (b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (hP : IsUnitPacking (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin n)))) :
    ENNReal.ofReal (volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) /
      ZLattice.covolume (Submodule.span ℤ (Set.range b))) ≤ spherePackingConstant n := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let L : Submodule ℤ E := Submodule.span ℤ (Set.range b)
  let V : ℝ≥0∞ := volume (ball (0 : E) 1)
  let d : ℝ := volume.real (closedBall (0 : E) 1) / ZLattice.covolume L
  let K (c : ℝ) : ℕ := Nat.card ({x ∈ (Set.univ : Set E) | ‖x‖ ^ n ≤ c} ∩ L : Set E)
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have set_eq (r : ℝ) (hr : 0 ≤ r) :
      {x ∈ (Set.univ : Set E) | ‖x‖ ^ n ≤ r ^ n} = closedBall (0 : E) r := by
    ext x
    simp [pow_le_pow_iff_left₀ (norm_nonneg x) hr hn0]
  have one_set : {x ∈ (Set.univ : Set E) | ‖x‖ ^ n ≤ 1} = closedBall (0 : E) 1 := by
    simpa using set_eq 1 zero_le_one
  have hK : Tendsto (fun c : ℝ => (K c : ℝ) / c) atTop (𝓝 d) := by
    have hk := ZLattice.covolume.tendsto_card_le_div' L (X := Set.univ)
      (F := fun x : E => ‖x‖ ^ n) (fun _ _ _ _ => Set.mem_univ _)
      (fun x r hr => by
        dsimp [E]
        simp only [finrank_euclideanSpace_fin, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, mul_pow])
      (by rw [one_set]; exact isBounded_closedBall)
      (by rw [one_set]; exact measurableSet_closedBall)
      (by rw [one_set, frontier_closedBall _ one_ne_zero]; exact Measure.addHaar_sphere _ _ _)
    simpa only [one_set] using hk
  have hshift : Tendsto (fun R : ℝ => (R - 1) ^ n) atTop atTop :=
    (tendsto_pow_atTop hn0).comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  have hrel : Tendsto (fun R : ℝ => (1 - R⁻¹) ^ n) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero).pow n
  have hlimit : Tendsto (fun R : ℝ => (K ((R - 1) ^ n) : ℝ) / R ^ n) atTop (𝓝 d) := by
    have hprod := (hK.comp hshift).mul hrel
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
    have h₁ : R ≠ 0 := by linarith
    have h₂ : R - 1 ≠ 0 := by linarith
    simp only [Function.comp_apply]
    have hh : 1 - R⁻¹ = (R - 1) / R := by field_simp
    rw [hh, div_pow]
    field_simp

  have packing_bound : ∀ᶠ R : ℝ in atTop,
      ENNReal.ofReal ((K ((R - 1) ^ n) : ℝ) / R ^ n)
        ≤ volume ((⋃ x ∈ (L : Set E), ball x 1) ∩ ball 0 R) / volume (ball (0 : E) R) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with R hR
    have hr : 0 ≤ R - 1 := by linarith
    have hRpos : 0 < R := by linarith
    have hV0 : V ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
    have hVfin : V ≠ ⊤ := measure_ball_lt_top.ne
    have hfin : (closedBall (0 : E) (R - 1) ∩ L).Finite :=
      ZSpan.setFinite_inter b isBounded_closedBall
    let S := hfin.toFinset
    have hcard : K ((R - 1) ^ n) = S.card := by
      change Nat.card ({x ∈ (Set.univ : Set E) | ‖x‖ ^ n ≤ (R - 1) ^ n} ∩ L : Set E) = S.card
      rw [set_eq _ hr, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hfin]
    have hsub : (⋃ x ∈ S, ball x 1) ⊆ (⋃ x ∈ (L : Set E), ball x 1) ∩ ball 0 R := by
      intro y hy
      simp only [Set.mem_iUnion] at hy
      obtain ⟨x, hx, hyx⟩ := hy
      have hx' := hfin.mem_toFinset.mp hx
      refine ⟨Set.mem_biUnion hx'.2 hyx, ?_⟩
      rw [mem_ball_zero_iff]
      have hxR : ‖x‖ ≤ R - 1 := mem_closedBall_zero_iff.mp hx'.1
      have hxy : ‖y - x‖ < 1 := (dist_eq_norm y x) ▸ (show dist y x < 1 from hyx)
      linarith [norm_le_norm_sub_add y x]
    have hdisj : (S : Set E).PairwiseDisjoint (fun x => ball x 1) := by
      intro x hx y hy hxy
      apply ball_disjoint_ball
      have hx' := (hfin.mem_toFinset.mp (Finset.mem_coe.mp hx)).2
      have hy' := (hfin.mem_toFinset.mp (Finset.mem_coe.mp hy)).2
      linarith [hP hx' hy' hxy]
    have hμ : (K ((R - 1) ^ n) : ℝ≥0∞) * V ≤
        volume ((⋃ x ∈ (L : Set E), ball x 1) ∩ ball 0 R) := by
      rw [hcard]
      calc
        (S.card : ℝ≥0∞) * V = ∑ x ∈ S, volume (ball x 1) := by
          simp [Measure.addHaar_ball_center volume _ (1 : ℝ), V]
        _ = volume (⋃ x ∈ S, ball x 1) :=
          (measure_biUnion_finset hdisj fun _ _ => measurableSet_ball).symm
        _ ≤ _ := measure_mono hsub
    calc
      ENNReal.ofReal ((K ((R - 1) ^ n) : ℝ) / R ^ n)
          = ((K ((R - 1) ^ n) : ℝ≥0∞) * V) / volume (ball (0 : E) R) := by
        symm
        rw [Measure.addHaar_ball_of_pos volume _ hRpos, finrank_euclideanSpace_fin]
        change ((K ((R - 1) ^ n) : ℝ≥0∞) * V) / (ENNReal.ofReal (R ^ n) * V) = _
        rw [ENNReal.mul_div_mul_right _ _ hV0 hVfin,
          ENNReal.ofReal_div_of_pos (pow_pos hRpos _), ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.div_le_div_right hμ _

  have hlim : ENNReal.ofReal d ≤ upperDensity (L : Set E) := by
    unfold upperDensity
    rw [← (ENNReal.tendsto_ofReal hlimit).limsup_eq]
    exact limsup_le_limsup packing_bound
  exact hlim.trans (le_iSup_of_le (L : Set E) (le_iSup_of_le hP le_rfl))

private def basisRows : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, -1, 0, 0, 0;
     0, 1, -1, 0, 0;
     0, 0, 1, -1, 0;
     0, 0, 0, 1, -1;
     0, 0, 0, 1, 1]

private noncomputable def basisVector (i : Fin 5) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 (fun j => Real.sqrt 2 * (basisRows i j : ℝ))

private theorem basis_determinant :
    (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis.det basisVector = 8 * Real.sqrt 2 := by
  have hA : (basisRows.map (Int.cast : ℤ → ℝ)).det = 2 := by
    have hi : basisRows.det = 2 := by decide +kernel
    have hR : (basisRows.det : ℝ) = 2 := by rw [hi]; norm_num
    simpa only [Int.cast_det] using hR
  rw [Basis.det_apply]
  have hmat : (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis.toMatrix basisVector =
      (Real.sqrt 2 • basisRows.map (Int.cast : ℤ → ℝ)).transpose := by
    ext i j
    simp [Basis.toMatrix_apply, basisVector]
  rw [hmat, Matrix.det_transpose, Matrix.det_smul, hA, Fintype.card_fin,
    show (5 : ℕ) = 2 * 2 + 1 by decide, pow_succ, pow_mul, Real.sq_sqrt (by norm_num)]
  ring

private noncomputable def basis5 : Basis (Fin 5) ℝ (EuclideanSpace ℝ (Fin 5)) :=
  basisOfLinearIndependentOfCardEqFinrank
    ((Module.Basis.is_basis_iff_det (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis
       (v := basisVector)).mpr (by rw [basis_determinant]; exact isUnit_iff_ne_zero.mpr (by positivity))).1
    (by simp)

private noncomputable abbrev D5lattice : Submodule ℤ (EuclideanSpace ℝ (Fin 5)) :=
  Submodule.span ℤ (Set.range basis5)

private theorem basis5_coe : ⇑basis5 = basisVector := by simp [basis5]

private theorem d5_covolume : ZLattice.covolume D5lattice = 8 * Real.sqrt 2 := by
  classical
  rw [ZLattice.covolume_eq_det_mul_measureReal D5lattice volume (basis5.restrictScalars ℤ)
    (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis]
  have h : ((↑) ∘ (basis5.restrictScalars ℤ) : Fin 5 → EuclideanSpace ℝ (Fin 5)) = basisVector := by
    ext1 i
    simp [Basis.restrictScalars_apply, basis5_coe]
  rw [h, basis_determinant, abs_of_nonneg (by positivity),
    measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ volume),
    measureReal_def, OrthonormalBasis.coe_toBasis, (EuclideanSpace.basisFun (Fin 5) ℝ).volume_parallelepiped]
  simp

private theorem d5_scaled_coordinates (x : EuclideanSpace ℝ (Fin 5)) (hx : x ∈ D5lattice) :
    ∃ z : Fin 5 → ℤ, (∀ j, x j = Real.sqrt 2 * (z j : ℝ)) ∧ Even (∑ j, z j) := by
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    rw [basis5_coe]
    refine ⟨basisRows i, fun j => by simp [basisVector], ?_⟩
    fin_cases i <;> norm_num [basisRows, Fin.sum_univ_succ]
  | zero =>
    exact ⟨0, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, hpa⟩ := hx
    obtain ⟨b, hb, hpb⟩ := hy
    refine ⟨a + b, fun j => ?_, ?_⟩
    · simp [ha, hb, mul_add]
    · simpa only [Pi.add_apply, Finset.sum_add_distrib] using hpa.add hpb
  | smul k x _ hx =>
    obtain ⟨a, ha, hpa⟩ := hx
    refine ⟨k • a, fun j => ?_, ?_⟩
    · simp [ha, mul_left_comm]
    · simpa only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] using hpa.mul_left k

private theorem d5_packing : IsUnitPacking (D5lattice : Set (EuclideanSpace ℝ (Fin 5))) := by
  intro x hx y hy hxy
  obtain ⟨w, hw, hsum⟩ := d5_scaled_coordinates (x - y) (sub_mem hx hy)
  have hne : ∃ j, w j ≠ 0 := by
    by_contra! hc
    apply hxy
    apply sub_eq_zero.mp
    ext j
    simp [hw, hc]
  have hpar : Even (∑ j, w j ^ 2) := by
    have hcc : (∑ j, w j ^ 2) = (∑ j, w j) + ∑ j, w j * (w j - 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hcc]
    exact hsum.add (Finset.even_sum _ fun j _ => Int.even_mul_pred_self (w j))
  obtain ⟨i, hi⟩ := hne
  have hP : 0 < ∑ j, w j ^ 2 :=
    Finset.sum_pos' (fun j _ => sq_nonneg (w j)) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  have htwo : (2 : ℤ) ≤ ∑ j, w j ^ 2 := by
    obtain ⟨k, hk⟩ := hpar
    omega
  have htwoR : (2 : ℝ) ≤ ∑ j, (w j : ℝ) ^ 2 := by exact_mod_cast htwo
  have hnorm : ‖x - y‖ ^ 2 = 2 * ∑ j, (w j : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Real.norm_eq_abs, sq_abs, hw, mul_pow, Real.sq_sqrt (by norm_num)]
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (x - y)]

private theorem d5_ball_volume :
    volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 5)) 1) = 8 * Real.pi ^ 2 / 15 := by
  rw [measureReal_def, EuclideanSpace.volume_closedBall, Fintype.card_fin]
  have hg : Real.Gamma ((5 : ℝ) / 2 + 1) = (15 / 8) * Real.sqrt Real.pi := by
    rw [show (5 : ℝ) / 2 + 1 = 5 / 2 + 1 by rfl, Real.Gamma_add_one (by norm_num),
      show (5 : ℝ) / 2 = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hs : Real.sqrt Real.pi ^ 5 = Real.pi ^ 2 * Real.sqrt Real.pi := by
    rw [show (5 : ℕ) = 2 * 2 + 1 by decide, pow_succ, pow_mul, Real.sq_sqrt Real.pi_pos.le]
  norm_num only [Nat.cast_ofNat]
  have hg' : Real.Gamma (7 / 2) = (15 / 8) * Real.sqrt Real.pi := by
    simpa only [show (5 : ℝ) / 2 + 1 = 7 / 2 by norm_num] using hg
  rw [hg', hs]
  simp only [ENNReal.ofReal_one, one_pow, one_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  have hroot : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  field_simp

theorem solution :
    ENNReal.ofReal (Real.pi ^ 2 / (15 * Real.sqrt 2)) ≤ spherePackingConstant 5 := by
  have h := density_at_least_of_basis 5 (by decide) basis5 d5_packing
  rw [d5_ball_volume, show Submodule.span ℤ (Set.range basis5) = D5lattice by rfl, d5_covolume] at h
  convert h using 2
  have hs : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
