-- Prove2me | solution 1 for GPhNGIDiffusion.OccupationCLT.proposition_3_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:11:33.328385+00:00
-- url     : https://prove2.me/submissions/069a4587-402b-4f03-a868-73104bef39c0

import Mathlib
import Definitions.hex_71.hex_b3.Def_GPhNGIDiffusion_OccupationCLT_Mollified
import Definitions.hex_49.hex_30.Def_GPhNGIDiffusion_OccupationCLT_Occupation
import Definitions.hex_98.hex_a1.Def_EthierKurtz_HasBrownianItoIntegral
import Theorems.hex_0e.hex_dd.Thm_GPhNGIDiffusion_OccupationCLT_solution_moments
import Theorems.hex_3c.hex_ae.Thm_GPhNGIDiffusion_OccupationCLT_brownian_past_indep_future
import Theorems.hex_48.hex_69.Thm_GPhNGIDiffusion_OccupationCLT_solution_adapted
import Theorems.hex_ef.hex_4f.Thm_GPhNGIDiffusion_OccupationCLT_drift_lipschitz
import Theorems.hex_8a.hex_15.Thm_ManyServerQED_Scheduling_brownian_ito_formula_for_given_filtration

open MeasureTheory Filter Topology
open scoped NNReal

namespace GPhNGIDiffusion.OccupationCLT.P37

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ}


/-- The derivative of the mollifier `ρ_ε`. -/
noncomputable def rhoD (ε y : ℝ) : ℝ :=
  if y < -ε then 0
  else if ε < y then 1
  else -(y ^ 3) / (4 * ε ^ 3) + 3 * y / (4 * ε) + 1 / 2

/-- The middle polynomial piece of `ρ_ε`. -/
noncomputable def rhoP (ε y : ℝ) : ℝ := 3 * ε / 16 - y ^ 4 / (16 * ε ^ 3) + 3 * y ^ 2 / (8 * ε) + y / 2

noncomputable def rhoPD (ε y : ℝ) : ℝ := -(y ^ 3) / (4 * ε ^ 3) + 3 * y / (4 * ε) + 1 / 2

lemma hasDerivAt_rhoP (ε y : ℝ) : HasDerivAt (rhoP ε) (rhoPD ε y) y := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ 4 / (16 * ε ^ 3)) ((4 * y ^ 3) / (16 * ε ^ 3)) y := by
    have := (hasDerivAt_pow 4 y).div_const (16 * ε ^ 3)
    simpa using this
  have h2 : HasDerivAt (fun y : ℝ => 3 * y ^ 2 / (8 * ε)) (3 * (2 * y) / (8 * ε)) y := by
    have := ((hasDerivAt_pow 2 y).const_mul 3).div_const (8 * ε)
    simpa using this
  have h3 : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) y := (hasDerivAt_id y).div_const 2
  have := (((hasDerivAt_const y (3 * ε / 16)).sub h1).add h2).add h3
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  · simp only [rhoPD]
    by_cases hε : ε = 0
    · subst hε; simp
    · field_simp; ring
  · simp [rhoP]

lemma rho_eq_rhoP (ε y : ℝ) (h1 : -ε ≤ y) (h2 : y ≤ ε) : rho ε y = rhoP ε y := by
  unfold rho rhoP
  rw [if_neg (by linarith), if_neg (by linarith)]

lemma rhoP_neg (ε : ℝ) (hε : 0 < ε) : rhoP ε (-ε) = 0 := by
  unfold rhoP; field_simp; ring

lemma rhoP_pos (ε : ℝ) (hε : 0 < ε) : rhoP ε ε = ε := by
  unfold rhoP; field_simp; ring

lemma rhoPD_neg (ε : ℝ) (hε : 0 < ε) : rhoPD ε (-ε) = 0 := by
  unfold rhoPD; field_simp; ring

lemma rhoPD_pos (ε : ℝ) (hε : 0 < ε) : rhoPD ε ε = 1 := by
  unfold rhoPD; field_simp; ring

/-- `ρ_ε` is differentiable with derivative `rhoD ε`. -/
lemma hasDerivAt_rho (ε : ℝ) (hε : 0 < ε) (y : ℝ) : HasDerivAt (rho ε) (rhoD ε y) y := by
  rcases lt_trichotomy y (-ε) with hy | hy | hy
  · -- left region
    have hev : rho ε =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hy] with z hz
      simp [rho, show z < -ε from hz]
    rw [show rhoD ε y = 0 by simp [rhoD, hy]]
    exact (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq hev
  · -- junction at -ε
    subst hy
    have hD : rhoD ε (-ε) = 0 := by
      simp only [rhoD, lt_irrefl, if_false]
      rw [if_neg (by linarith)]
      have := rhoPD_neg ε hε; simpa [rhoPD] using this
    rw [hD]
    have hleft : HasDerivWithinAt (rho ε) 0 (Set.Iic (-ε)) (-ε) := by
      have : HasDerivWithinAt (fun _ : ℝ => (0:ℝ)) 0 (Set.Iic (-ε)) (-ε) :=
        (hasDerivAt_const _ _).hasDerivWithinAt
      refine this.congr (fun z hz => ?_) ?_
      · rcases lt_or_eq_of_le (Set.mem_Iic.1 hz) with h | h
        · simp [rho, h]
        · subst h; rw [rho_eq_rhoP ε (-ε) le_rfl (by linarith), rhoP_neg ε hε]
      · rw [rho_eq_rhoP ε (-ε) le_rfl (by linarith), rhoP_neg ε hε]
    have hright : HasDerivWithinAt (rho ε) 0 (Set.Ici (-ε)) (-ε) := by
      have h0 := (hasDerivAt_rhoP ε (-ε)).hasDerivWithinAt (s := Set.Ici (-ε))
      rw [rhoPD_neg ε hε] at h0
      refine h0.congr_of_eventuallyEq ?_ (rho_eq_rhoP ε (-ε) le_rfl (by linarith))
      have : Set.Ico (-ε) ε ∈ 𝓝[Set.Ici (-ε)] (-ε) :=
        Ico_mem_nhdsGE (by linarith)
      filter_upwards [this] with z hz
      exact rho_eq_rhoP ε z hz.1 hz.2.le
    have := hleft.union hright
    rw [Set.Iic_union_Ici] at this
    exact this.hasDerivAt Filter.univ_mem
  · rcases lt_trichotomy y ε with hy2 | hy2 | hy2
    · -- middle region
      have hev : rho ε =ᶠ[𝓝 y] rhoP ε := by
        filter_upwards [Ioo_mem_nhds hy hy2] with z hz
        exact rho_eq_rhoP ε z hz.1.le hz.2.le
      have hD : rhoD ε y = rhoPD ε y := by
        simp only [rhoD, rhoPD]; rw [if_neg (by linarith), if_neg (by linarith)]
      rw [hD]
      exact (hasDerivAt_rhoP ε y).congr_of_eventuallyEq hev
    · -- junction at ε
      subst hy2
      have hD : rhoD y y = 1 := by
        simp only [rhoD, lt_irrefl, if_false]
        rw [if_neg (by linarith)]
        have := rhoPD_pos y hε; simpa [rhoPD] using this
      rw [hD]
      have hright : HasDerivWithinAt (rho y) 1 (Set.Ici y) y := by
        have : HasDerivWithinAt (fun z : ℝ => z) 1 (Set.Ici y) y :=
          (hasDerivAt_id y).hasDerivWithinAt
        have hyy : rho y y = y := by rw [rho_eq_rhoP y y (by linarith) le_rfl, rhoP_pos y hε]
        refine this.congr (fun z hz => ?_) hyy
        rcases lt_or_eq_of_le (Set.mem_Ici.1 hz) with h | h
        · simp only [rho]; rw [if_neg (by linarith), if_pos h]
        · rw [← h]; exact hyy
      have hleft : HasDerivWithinAt (rho y) 1 (Set.Iic y) y := by
        have h0 := (hasDerivAt_rhoP y y).hasDerivWithinAt (s := Set.Iic y)
        rw [rhoPD_pos y hε] at h0
        refine h0.congr_of_eventuallyEq ?_ (rho_eq_rhoP y y (by linarith) le_rfl)
        have : Set.Ioc (-y) y ∈ 𝓝[Set.Iic y] y :=
          Ioc_mem_nhdsLE (by linarith)
        filter_upwards [this] with z hz
        exact rho_eq_rhoP y z hz.1.le hz.2
      have := hleft.union hright
      rw [Set.Iic_union_Ici] at this
      exact this.hasDerivAt Filter.univ_mem
    · -- right region
      have hev : rho ε =ᶠ[𝓝 y] fun z => z := by
        filter_upwards [Ioi_mem_nhds hy2] with z hz
        have hz' : ε < z := hz
        simp only [rho]; rw [if_neg (by linarith), if_pos hz']
      rw [show rhoD ε y = 1 by simp only [rhoD]; rw [if_neg (by linarith), if_pos hy2]]
      exact (hasDerivAt_id y).congr_of_eventuallyEq hev

/-- `0 ≤ ρ̇_ε ≤ 1`. -/
lemma rhoD_mem (ε : ℝ) (hε : 0 < ε) (y : ℝ) : 0 ≤ rhoD ε y ∧ rhoD ε y ≤ 1 := by
  unfold rhoD
  split_ifs with h1 h2
  · simp
  · simp
  · push Not at h1 h2
    set z := y / ε with hz
    have hy : y = z * ε := by rw [hz]; field_simp
    have hz1 : -1 ≤ z := by rw [hz, le_div_iff₀ hε]; linarith
    have hz2 : z ≤ 1 := by rw [hz, div_le_iff₀ hε]; linarith
    have heq : -(y ^ 3) / (4 * ε ^ 3) + 3 * y / (4 * ε) + 1 / 2 = (2 - z) * (z + 1) ^ 2 / 4 := by
      rw [hy]; field_simp; ring
    rw [heq]
    constructor
    · have : 0 ≤ 2 - z := by linarith
      positivity
    · rw [div_le_iff₀ (by norm_num)]
      nlinarith [sq_nonneg (z - 1), sq_nonneg (z + 1)]


/-- The weight `w_ε(y) = (1 − y²/ε²) 1{|y| ≤ ε}` of the occupation time. -/
noncomputable def wt (ε y : ℝ) : ℝ := if |y| ≤ ε then -y ^ 2 / ε ^ 2 + 1 else 0

lemma wt_eq_max (ε : ℝ) (hε : 0 < ε) (y : ℝ) : wt ε y = max (-y ^ 2 / ε ^ 2 + 1) 0 := by
  unfold wt
  have hn : -y ^ 2 / ε ^ 2 = -(y ^ 2 / ε ^ 2) := neg_div _ _
  split_ifs with h
  · symm; apply max_eq_left
    have : y ^ 2 ≤ ε ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have : y ^ 2 / ε ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact this
    linarith
  · symm; apply max_eq_right
    push Not at h
    have : ε ^ 2 < y ^ 2 := by
      rw [← sq_abs y]; exact pow_lt_pow_left₀ h hε.le (by norm_num)
    have : 1 < y ^ 2 / ε ^ 2 := by rw [one_lt_div (by positivity)]; exact this
    linarith

lemma wt_cont (ε : ℝ) (hε : 0 < ε) : Continuous (wt ε) := by
  have : wt ε = fun y => max (-y ^ 2 / ε ^ 2 + 1) 0 := funext (wt_eq_max ε hε)
  rw [this]; fun_prop

lemma wt_mem (ε : ℝ) (hε : 0 < ε) (y : ℝ) : 0 ≤ wt ε y ∧ wt ε y ≤ 1 := by
  rw [wt_eq_max ε hε]
  refine ⟨le_max_right _ _, max_le ?_ zero_le_one⟩
  have : 0 ≤ y ^ 2 / ε ^ 2 := by positivity
  have hn : -y ^ 2 / ε ^ 2 = -(y ^ 2 / ε ^ 2) := neg_div _ _
  linarith

/-- The second derivative of `ρ_ε`. -/
noncomputable def rhoDD (ε y : ℝ) : ℝ := 3 / (4 * ε) * wt ε y

noncomputable def rhoPDD (ε y : ℝ) : ℝ := -(3 * y ^ 2) / (4 * ε ^ 3) + 3 / (4 * ε)

lemma hasDerivAt_rhoPD (ε y : ℝ) : HasDerivAt (rhoPD ε) (rhoPDD ε y) y := by
  have h1 : HasDerivAt (fun y : ℝ => -(y ^ 3) / (4 * ε ^ 3)) (-(3 * y ^ 2) / (4 * ε ^ 3)) y := by
    have := ((hasDerivAt_pow 3 y).neg).div_const (4 * ε ^ 3)
    simpa using this
  have h2 : HasDerivAt (fun y : ℝ => 3 * y / (4 * ε)) (3 / (4 * ε)) y := by
    have := ((hasDerivAt_id y).const_mul 3).div_const (4 * ε)
    simpa using this
  have := (h1.add h2).add (hasDerivAt_const y (1 / 2 : ℝ))
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  · simp [rhoPDD]
  · simp [rhoPD]

lemma rhoPDD_eq (ε : ℝ) (hε : 0 < ε) (y : ℝ) (h1 : -ε ≤ y) (h2 : y ≤ ε) :
    rhoPDD ε y = rhoDD ε y := by
  have hy : |y| ≤ ε := abs_le.2 ⟨h1, h2⟩
  simp only [rhoPDD, rhoDD, wt, if_pos hy]
  field_simp

lemma rhoD_eq_rhoPD (ε y : ℝ) (h1 : -ε ≤ y) (h2 : y ≤ ε) : rhoD ε y = rhoPD ε y := by
  unfold rhoD rhoPD
  rw [if_neg (by linarith), if_neg (by linarith)]

lemma rhoDD_out (ε : ℝ) (y : ℝ) (h : ε < |y|) : rhoDD ε y = 0 := by
  simp [rhoDD, wt, not_le.2 h]

lemma hasDerivAt_rhoD (ε : ℝ) (hε : 0 < ε) (y : ℝ) : HasDerivAt (rhoD ε) (rhoDD ε y) y := by
  rcases lt_trichotomy y (-ε) with hy | hy | hy
  · have hev : rhoD ε =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hy] with z hz
      simp [rhoD, show z < -ε from hz]
    rw [rhoDD_out ε y (by rw [abs_of_neg (by linarith)]; linarith)]
    exact (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq hev
  · subst hy
    have hD : rhoDD ε (-ε) = 0 := by
      rw [← rhoPDD_eq ε hε (-ε) le_rfl (by linarith)]; simp only [rhoPDD]; field_simp; ring
    rw [hD]
    have hv : rhoD ε (-ε) = 0 := by
      rw [rhoD_eq_rhoPD ε (-ε) le_rfl (by linarith)]; exact rhoPD_neg ε hε
    have hleft : HasDerivWithinAt (rhoD ε) 0 (Set.Iic (-ε)) (-ε) := by
      have : HasDerivWithinAt (fun _ : ℝ => (0:ℝ)) 0 (Set.Iic (-ε)) (-ε) :=
        (hasDerivAt_const _ _).hasDerivWithinAt
      refine this.congr (fun z hz => ?_) hv
      rcases lt_or_eq_of_le (Set.mem_Iic.1 hz) with h | h
      · simp [rhoD, h]
      · rw [h]; exact hv
    have hright : HasDerivWithinAt (rhoD ε) 0 (Set.Ici (-ε)) (-ε) := by
      have h0 := (hasDerivAt_rhoPD ε (-ε)).hasDerivWithinAt (s := Set.Ici (-ε))
      rw [rhoPDD_eq ε hε (-ε) le_rfl (by linarith), hD] at h0
      refine h0.congr_of_eventuallyEq ?_ (rhoD_eq_rhoPD ε (-ε) le_rfl (by linarith))
      have : Set.Ico (-ε) ε ∈ 𝓝[Set.Ici (-ε)] (-ε) := Ico_mem_nhdsGE (by linarith)
      filter_upwards [this] with z hz
      exact rhoD_eq_rhoPD ε z hz.1 hz.2.le
    have := hleft.union hright
    rw [Set.Iic_union_Ici] at this
    exact this.hasDerivAt Filter.univ_mem
  · rcases lt_trichotomy y ε with hy2 | hy2 | hy2
    · have hev : rhoD ε =ᶠ[𝓝 y] rhoPD ε := by
        filter_upwards [Ioo_mem_nhds hy hy2] with z hz
        exact rhoD_eq_rhoPD ε z hz.1.le hz.2.le
      rw [← rhoPDD_eq ε hε y hy.le hy2.le]
      exact (hasDerivAt_rhoPD ε y).congr_of_eventuallyEq hev
    · subst hy2
      have hD : rhoDD y y = 0 := by
        rw [← rhoPDD_eq y hε y (by linarith) le_rfl]; simp only [rhoPDD]; field_simp; ring
      rw [hD]
      have hv : rhoD y y = 1 := by
        rw [rhoD_eq_rhoPD y y (by linarith) le_rfl]; exact rhoPD_pos y hε
      have hright : HasDerivWithinAt (rhoD y) 0 (Set.Ici y) y := by
        have : HasDerivWithinAt (fun _ : ℝ => (1:ℝ)) 0 (Set.Ici y) y :=
          (hasDerivAt_const _ _).hasDerivWithinAt
        refine this.congr (fun z hz => ?_) hv
        rcases lt_or_eq_of_le (Set.mem_Ici.1 hz) with h | h
        · simp only [rhoD]; rw [if_neg (by linarith), if_pos h]
        · rw [← h]; exact hv
      have hleft : HasDerivWithinAt (rhoD y) 0 (Set.Iic y) y := by
        have h0 := (hasDerivAt_rhoPD y y).hasDerivWithinAt (s := Set.Iic y)
        rw [rhoPDD_eq y hε y (by linarith) le_rfl, hD] at h0
        refine h0.congr_of_eventuallyEq ?_ (rhoD_eq_rhoPD y y (by linarith) le_rfl)
        have : Set.Ioc (-y) y ∈ 𝓝[Set.Iic y] y := Ioc_mem_nhdsLE (by linarith)
        filter_upwards [this] with z hz
        exact rhoD_eq_rhoPD y z hz.1.le hz.2
      have := hleft.union hright
      rw [Set.Iic_union_Ici] at this
      exact this.hasDerivAt Filter.univ_mem
    · have hev : rhoD ε =ᶠ[𝓝 y] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds hy2] with z hz
        have hz' : ε < z := hz
        simp only [rhoD]; rw [if_neg (by linarith), if_pos hz']
      rw [rhoDD_out ε y (by rw [abs_of_pos (by linarith)]; exact hy2)]
      exact (hasDerivAt_const y (1:ℝ)).congr_of_eventuallyEq hev

lemma rhoDD_cont (ε : ℝ) (hε : 0 < ε) : Continuous (rhoDD ε) :=
  continuous_const.mul (wt_cont ε hε)

lemma deriv_rho (ε : ℝ) (hε : 0 < ε) : deriv (rho ε) = rhoD ε :=
  funext fun y => (hasDerivAt_rho ε hε y).deriv

lemma deriv_rhoD (ε : ℝ) (hε : 0 < ε) : deriv (rhoD ε) = rhoDD ε :=
  funext fun y => (hasDerivAt_rhoD ε hε y).deriv

lemma contDiff_rho (ε : ℝ) (hε : 0 < ε) : ContDiff ℝ 2 (rho ε) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun y => (hasDerivAt_rho ε hε y).differentiableAt, by simp, ?_⟩
  rw [deriv_rho ε hε, contDiff_one_iff_deriv]
  refine ⟨fun y => (hasDerivAt_rhoD ε hε y).differentiableAt, ?_⟩
  rw [deriv_rhoD ε hε]; exact rhoDD_cont ε hε

/-- `e′x` as a continuous linear functional. -/
noncomputable def eDotCLM (d : ℕ) : E d →L[ℝ] ℝ := ∑ i : Fin d, EuclideanSpace.proj i

lemma eDotCLM_apply (x : E d) : eDotCLM d x = eDot x := by
  simp [eDotCLM, eDot]

lemma eDot_single (i : Fin d) : eDot (EuclideanSpace.single i (1:ℝ) : E d) = 1 := by
  simp [eDot, PiLp.single_apply]

/-- The test function `F(y) = (4ε/3) ρ_ε(e′y)`. -/
noncomputable def F (ε : ℝ) (y : E d) : ℝ := 4 * ε / 3 * rho ε (eDot y)

lemma hasFDerivAt_F (ε : ℝ) (hε : 0 < ε) (y : E d) :
    HasFDerivAt (F ε) ((4 * ε / 3 * rhoD ε (eDot y)) • eDotCLM d) y := by
  have h1 : HasFDerivAt (fun y : E d => eDot y) (eDotCLM d) y := by
    have := (eDotCLM d).hasFDerivAt (x := y)
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun z => (eDotCLM_apply z).symm)
  have h2 := ((hasDerivAt_rho ε hε (eDot y)).comp_hasFDerivAt y h1).const_mul (4 * ε / 3)
  refine h2.congr_fderiv ?_
  rw [smul_smul]

lemma fderiv_F (ε : ℝ) (hε : 0 < ε) :
    fderiv ℝ (F ε) = fun y : E d => (4 * ε / 3 * rhoD ε (eDot y)) • eDotCLM d :=
  funext fun y => (hasFDerivAt_F ε hε y).fderiv

lemma fderiv_F_apply (ε : ℝ) (hε : 0 < ε) (y v : E d) :
    fderiv ℝ (F ε) y v = 4 * ε / 3 * rhoD ε (eDot y) * eDot v := by
  rw [fderiv_F ε hε]; simp [eDotCLM_apply]

lemma hasFDerivAt_fderiv_F (ε : ℝ) (hε : 0 < ε) (y : E d) :
    HasFDerivAt (fderiv ℝ (F ε))
      (((4 * ε / 3 * rhoDD ε (eDot y)) • eDotCLM d).smulRight (eDotCLM d)) y := by
  rw [fderiv_F ε hε]
  have h1 : HasFDerivAt (fun y : E d => eDot y) (eDotCLM d) y := by
    have := (eDotCLM d).hasFDerivAt (x := y)
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun z => (eDotCLM_apply z).symm)
  have h2 := ((hasDerivAt_rhoD ε hε (eDot y)).comp_hasFDerivAt y h1).const_mul (4 * ε / 3)
  have h3 := h2.smul_const (eDotCLM d)
  refine h3.congr_fderiv ?_
  rw [smul_smul]

lemma fderiv2_F_apply (ε : ℝ) (hε : 0 < ε) (y v w : E d) :
    fderiv ℝ (fderiv ℝ (F ε)) y v w = wt ε (eDot y) * eDot v * eDot w := by
  rw [(hasFDerivAt_fderiv_F ε hε y).fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
    eDotCLM_apply, smul_eq_mul, rhoDD]
  field_simp

lemma contDiff_F (ε : ℝ) (hε : 0 < ε) : ContDiff ℝ 2 (F ε : E d → ℝ) := by
  have h1 : ContDiff ℝ 2 (fun y : E d => eDot y) := by
    have : (fun y : E d => eDot y) = ⇑(eDotCLM d) := funext fun z => (eDotCLM_apply z).symm
    rw [this]; exact (eDotCLM d).contDiff
  exact contDiff_const.mul ((contDiff_rho ε hε).comp h1)

lemma rhoD_cont (ε : ℝ) (hε : 0 < ε) : Continuous (rhoD ε) :=
  continuous_iff_continuousAt.2 fun y => (hasDerivAt_rhoD ε hε y).continuousAt

end GPhNGIDiffusion.OccupationCLT.P37


open MeasureTheory Filter Topology
open scoped NNReal

namespace GPhNGIDiffusion.OccupationCLT.P37

lemma sum_ite_Ioc (f : ℕ → ℝ) (hf : Monotone f) (c u : ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range N, if f k < u ∧ u ≤ f (k + 1) then c else 0) =
      if f 0 < u ∧ u ≤ f N then c else 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 := hf (Nat.zero_le N)
    have h2 := hf (Nat.le_succ N)
    by_cases ha : f 0 < u ∧ u ≤ f N
    · rw [if_pos ha, if_neg (by intro h; linarith [h.1, ha.2]), if_pos ⟨ha.1, ha.2.trans h2⟩]
      simp
    · rw [if_neg ha, zero_add]
      by_cases hb : f N < u ∧ u ≤ f (N + 1)
      · rw [if_pos hb, if_pos ⟨lt_of_le_of_lt h1 hb.1, hb.2⟩]
      · rw [if_neg hb, if_neg]
        rintro ⟨h3, h4⟩
        by_cases h5 : u ≤ f N
        · exact ha ⟨h3, h5⟩
        · exact hb ⟨lt_of_not_ge h5, h4⟩

lemma itoStepValue_const {Ω : Type*} (t : ℝ≥0) (n : ℕ) (c : ℝ) (u : ℝ) (ω : Ω)
    (hu : u ∈ Set.Ioc 0 (t : ℝ)) :
    EthierKurtz.itoStepValue t n (fun _ _ => c) u ω = c := by
  unfold EthierKurtz.itoStepValue
  have hmono : Monotone (fun k : ℕ => (k : ℝ) * t.val / (2 : ℝ) ^ n) := by
    intro a b hab
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    have ht : (0:ℝ) ≤ t.val := t.2
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this ht) (by positivity)
  have h := sum_ite_Ioc (fun k : ℕ => (k : ℝ) * t.val / (2 : ℝ) ^ n) hmono c u (2 ^ n)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, zero_div, Nat.cast_pow,
    Nat.cast_ofNat] at h
  rw [h, if_pos]
  refine ⟨hu.1, ?_⟩
  rw [mul_div_cancel_left₀ _ (by positivity)]
  exact hu.2

lemma itoStepSum_const {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (n : ℕ) (c : ℝ) (ω : Ω) :
    EthierKurtz.itoStepSum W t n (fun _ _ => c) ω = c * (W t ω - W 0 ω) := by
  unfold EthierKurtz.itoStepSum
  rw [← Finset.mul_sum]
  congr 1
  have h := Finset.sum_range_sub (fun k : ℕ => W ((k : ℝ≥0) * t / (2 : ℝ≥0) ^ n) ω) (2 ^ n)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_mul, zero_div, Nat.cast_pow,
    Nat.cast_ofNat] at h
  rw [h, mul_div_cancel_left₀ _ (by positivity)]

lemma tendstoInMeasure_self {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (g : Ω → ℝ) :
    TendstoInMeasure P (fun (_ : ℕ) => g) atTop g := by
  intro ε hε
  have : {x | ε ≤ edist (g x) (g x)} = ∅ := by
    ext x; simp only [edist_self, Set.mem_empty_iff_false, iff_false]
    exact not_le.2 hε
  simp only [this, measure_empty]
  exact tendsto_const_nhds

/-- The Itô integral of a constant integrand is the scaled increment. -/
lemma ito_const {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ℱ : ℝ≥0 → MeasurableSpace Ω) (W : ℝ≥0 → Ω → ℝ) (c : ℝ) :
    EthierKurtz.HasBrownianItoIntegral P ℱ W (fun _ _ => c) (fun s ω => c * (W s ω - W 0 ω)) := by
  refine ⟨fun t ω => intervalIntegrable_const, fun t => ⟨fun _ _ _ => c, ?_, ?_, ?_, ?_⟩⟩
  · intro n k _; exact measurable_const
  · intro n; exact ⟨|c|, fun _ _ _ => le_refl _⟩
  · have h0 : (fun n ω => ∫ u in (0 : ℝ)..t.val,
        (EthierKurtz.itoStepValue t n (fun (_ : ℕ) (_ : Ω) => c) u ω - c) ^ 2) = fun _ _ => (0:ℝ) := by
      funext n ω
      rw [intervalIntegral.integral_of_le t.2]
      rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (0:ℝ)) ?_]
      · simp
      · intro u hu
        simp only
        rw [itoStepValue_const t n c u ω hu]; ring
    rw [h0]
    exact tendstoInMeasure_self P _
  · have h0 : (fun n => EthierKurtz.itoStepSum W t n (fun (_ : ℕ) (_ : Ω) => c)) =
        fun _ ω => c * (W t ω - W 0 ω) := by
      funext n ω; exact itoStepSum_const W t n c ω
    rw [h0]
    exact tendstoInMeasure_self P _

end GPhNGIDiffusion.OccupationCLT.P37


open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.P37

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ}

lemma rho_bounds (ε : ℝ) (hε : 0 < ε) (y : ℝ) : 0 ≤ rho ε y ∧ rho ε y ≤ |y| + ε := by
  unfold rho
  split_ifs with h1 h2
  · exact ⟨le_rfl, by positivity⟩
  · exact ⟨by linarith, by linarith [le_abs_self y]⟩
  · push Not at h1 h2
    set z := y / ε with hz
    have hy : y = z * ε := by rw [hz]; field_simp
    have hz1 : -1 ≤ z := by rw [hz, le_div_iff₀ hε]; linarith
    have hz2 : z ≤ 1 := by rw [hz, div_le_iff₀ hε]; linarith
    have heq : 3 * ε / 16 - y ^ 4 / (16 * ε ^ 3) + 3 * y ^ 2 / (8 * ε) + y / 2 =
        ε * ((z + 1) ^ 3 * (3 - z)) / 16 := by
      rw [hy]; field_simp; ring
    rw [heq]
    constructor
    · have : 0 ≤ 3 - z := by linarith
      have : 0 ≤ z + 1 := by linarith
      positivity
    · have hq : (z + 1) ^ 3 * (3 - z) ≤ 16 := by
        have h16 : 16 - (z + 1) ^ 3 * (3 - z) = (1 - z) * (16 - (1 - z) ^ 2 * (z + 3)) := by ring
        have ha : 0 ≤ 1 - z := by linarith
        have hb : (1 - z) ^ 2 ≤ 4 := by nlinarith
        have hc : (1 - z) ^ 2 * (z + 3) ≤ 16 := by
          have : 0 ≤ (1 - z) ^ 2 := sq_nonneg _
          nlinarith
        nlinarith
      have : ε * ((z + 1) ^ 3 * (3 - z)) / 16 ≤ ε := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith
      linarith [abs_nonneg y]

lemma abs_eDot_le (x : E d) : |eDot x| ≤ d * ‖x‖ := by
  unfold eDot
  calc |∑ i, x i| ≤ ∑ i, |x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, ‖x‖ := by
        gcongr with i
        exact (Real.norm_eq_abs (x i)).symm ▸ PiLp.norm_apply_le x i
    _ = d * ‖x‖ := by simp

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- First moment from a second-moment bound. -/
lemma moment_one [IsProbabilityMeasure P] (Y : Ω → E d) (hY : Measurable Y) (A lam : ℝ)
    (hA : 0 ≤ A) (hlam : 0 < lam) (h : ∫⁻ ω, ‖Y ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal A) :
    Integrable (fun ω => ‖Y ω‖) P ∧ ∫ ω, ‖Y ω‖ ∂P ≤ A / (2 * lam) + lam / 2 := by
  have hsq : Integrable (fun ω => ‖Y ω‖ ^ 2) P := by
    refine ⟨(hY.norm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have : (fun ω => ‖‖Y ω‖ ^ 2‖ₑ) = fun ω => ‖Y ω‖ₑ ^ 2 := by
      funext ω; rw [enorm_pow, enorm_norm]
    rw [this]
    exact lt_of_le_of_lt h ENNReal.ofReal_lt_top
  have hmem : MemLp Y 2 P := (memLp_two_iff_integrable_sq_norm hY.aestronglyMeasurable).2 hsq
  have h1 : Integrable (fun ω => ‖Y ω‖) P := (hmem.integrable one_le_two).norm
  have hsqint : ∫ ω, ‖Y ω‖ ^ 2 ∂P ≤ A := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => by positivity)
      hsq.1]
    have : ∫⁻ ω, ENNReal.ofReal (‖Y ω‖ ^ 2) ∂P = ∫⁻ ω, ‖Y ω‖ₑ ^ 2 ∂P := by
      congr 1; funext ω
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [this]
    exact ENNReal.toReal_le_of_le_ofReal hA h
  refine ⟨h1, ?_⟩
  have hpt : ∀ ω, ‖Y ω‖ ≤ ‖Y ω‖ ^ 2 / (2 * lam) + lam / 2 := by
    intro ω
    rw [div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (‖Y ω‖ - lam)]
  calc ∫ ω, ‖Y ω‖ ∂P ≤ ∫ ω, (‖Y ω‖ ^ 2 / (2 * lam) + lam / 2) ∂P :=
        integral_mono h1 ((hsq.div_const _).add (integrable_const _)) hpt
    _ = (∫ ω, ‖Y ω‖ ^ 2 ∂P) / (2 * lam) + lam / 2 := by
        rw [integral_add (hsq.div_const _) (integrable_const _), integral_div]
        simp
    _ ≤ A / (2 * lam) + lam / 2 := by gcongr

/-- `E|X_t| ≤ e^{Ct}(1 + |x|)` from the second moment bound. -/
lemma moment_one' [IsProbabilityMeasure P] (Y : Ω → E d) (hY : Measurable Y) (C t : ℝ)
    (hC : 0 ≤ C * t) (x : E d)
    (h : ∫⁻ ω, ‖Y ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (Real.exp (C * t) * (‖x‖ ^ 2 + 1))) :
    Integrable (fun ω => ‖Y ω‖) P ∧ ∫ ω, ‖Y ω‖ ∂P ≤ Real.exp (C * t) * (1 + ‖x‖) := by
  set lam := Real.exp (C * t) * (1 + ‖x‖) with hlam
  have hl : 0 < lam := by positivity
  obtain ⟨h1, h2⟩ := moment_one Y hY _ lam (by positivity) hl h
  refine ⟨h1, h2.trans ?_⟩
  have hx : ‖x‖ ^ 2 + 1 ≤ (1 + ‖x‖) ^ 2 := by nlinarith [norm_nonneg x]
  have he : 0 < Real.exp (C * t) := Real.exp_pos _
  have : Real.exp (C * t) * (‖x‖ ^ 2 + 1) / (2 * lam) ≤ lam / 2 := by
    rw [div_le_iff₀ (by positivity), hlam]
    have h1x : 0 < 1 + ‖x‖ := by positivity
    have : Real.exp (C * t) ≤ Real.exp (C * t) * Real.exp (C * t) := by
      have : 1 ≤ Real.exp (C * t) := Real.one_le_exp hC
      nlinarith
    calc Real.exp (C * t) * (‖x‖ ^ 2 + 1) ≤ Real.exp (C * t) * (1 + ‖x‖) ^ 2 := by gcongr
      _ ≤ (Real.exp (C * t) * Real.exp (C * t)) * (1 + ‖x‖) ^ 2 := by gcongr
      _ = Real.exp (C * t) * (1 + ‖x‖) / 2 * (2 * (Real.exp (C * t) * (1 + ‖x‖))) := by ring
  linarith

lemma time_integral_bound [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → E d)
    (hZm : ∀ s, Measurable (Z s)) (hZc : ∀ ω, Continuous fun s => Z s ω) (T : ℝ) (hT : 0 ≤ T)
    (K : ℝ) (hK : 0 ≤ K)
    (hmom : ∀ s : ℝ≥0, (s : ℝ) ≤ T → Integrable (fun ω => ‖Z s ω‖) P ∧ ∫ ω, ‖Z s ω‖ ∂P ≤ K) :
    Integrable (fun ω => ∫ u in (0 : ℝ)..T, ‖Z u.toNNReal ω‖) P ∧
      ∫ ω, (∫ u in (0 : ℝ)..T, ‖Z u.toNNReal ω‖) ∂P ≤ T * K := by
  have hc : ∀ ω, Continuous fun u : ℝ => ‖Z u.toNNReal ω‖ :=
    fun ω => continuous_norm.comp ((hZc ω).comp continuous_real_toNNReal)
  have hjm : Measurable (fun q : Ω × ℝ => ‖Z q.2.toNNReal q.1‖) := by
    have h : Measurable (Function.uncurry fun (u : ℝ) (ω : Ω) => ‖Z u.toNNReal ω‖) :=
      measurable_uncurry_of_continuous_of_measurable hc
        (fun u => (hZm u.toNNReal).norm)
    have h2 := h.comp (measurable_swap (α := Ω) (β := ℝ))
    exact h2
  have hmeas : Measurable (fun ω => ∫ u in (0 : ℝ)..T, ‖Z u.toNNReal ω‖) := by
    have h := hjm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc 0 T))
    have : (fun ω => ∫ u in (0 : ℝ)..T, ‖Z u.toNNReal ω‖) =
        fun ω => ∫ u in Set.Ioc 0 T, ‖Z u.toNNReal ω‖ := by
      ext ω; rw [intervalIntegral.integral_of_le hT]
    rw [this]; exact h.measurable
  have hofr : ∀ ω, ENNReal.ofReal (∫ u in (0 : ℝ)..T, ‖Z u.toNNReal ω‖)
      = ∫⁻ u in Set.Ioc 0 T, ENNReal.ofReal ‖Z u.toNNReal ω‖ := by
    intro ω
    rw [intervalIntegral.integral_of_le hT, ofReal_integral_eq_lintegral_ofReal]
    · exact ((hc ω).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    · exact Eventually.of_forall fun s => norm_nonneg _
  have hlin : ∫⁻ ω, ENNReal.ofReal (∫ u in (0 : ℝ)..T, ‖Z u.toNNReal ω‖) ∂P
      ≤ ENNReal.ofReal (T * K) := by
    simp_rw [hofr]
    rw [lintegral_lintegral_swap]
    · calc ∫⁻ u in Set.Ioc 0 T, ∫⁻ ω, ENNReal.ofReal ‖Z u.toNNReal ω‖ ∂P
          ≤ ∫⁻ u in Set.Ioc 0 T, ENNReal.ofReal K := by
            refine setLIntegral_mono measurable_const fun u hu => ?_
            have hm := hmom u.toNNReal (by rw [Real.coe_toNNReal _ hu.1.le]; exact hu.2)
            rw [← ofReal_integral_eq_lintegral_ofReal hm.1
              (Eventually.of_forall fun ω => norm_nonneg _)]
            exact ENNReal.ofReal_le_ofReal hm.2
        _ = ENNReal.ofReal (T * K) := by
            rw [setLIntegral_const, Real.volume_Ioc, sub_zero,
              ← ENNReal.ofReal_mul hK, mul_comm]
    · exact (ENNReal.measurable_ofReal.comp hjm).aemeasurable
  have hnn : 0 ≤ᵐ[P] (fun ω => ∫ u in (0 : ℝ)..T, ‖Z u.toNNReal ω‖) :=
    Eventually.of_forall fun ω => intervalIntegral.integral_nonneg hT (fun s _ => norm_nonneg _)
  have hint : Integrable (fun ω => ∫ u in (0 : ℝ)..T, ‖Z u.toNNReal ω‖) P :=
    ⟨hmeas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnn).2 (lt_of_le_of_lt hlin ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn hint.1]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlin

end GPhNGIDiffusion.OccupationCLT.P37


open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.P37

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The natural filtration `F_s = σ(B_r : r ≤ s)`. -/
def natFilt (B : ℝ≥0 → Ω → E d) (hB : ∀ t, Measurable (B t)) : Filtration ℝ≥0 mΩ where
  seq s := ⨆ r : Set.Iic s, MeasurableSpace.comap (B r.1) inferInstance
  mono' s s' h := iSup_le fun r =>
    le_iSup_of_le (⟨r.1, le_trans r.2 h⟩ : Set.Iic s') le_rfl
  le' s := iSup_le fun r => (hB r.1).comap_le

lemma natFilt_B (B : ℝ≥0 → Ω → E d) (hB : ∀ t, Measurable (B t)) (s : ℝ≥0) :
    Measurable[natFilt B hB s] (B s) :=
  Measurable.of_comap_le
    (le_iSup (fun r : Set.Iic s => MeasurableSpace.comap (B r.1) inferInstance) ⟨s, Set.mem_Iic.2 le_rfl⟩)

lemma mat_apply (A : Matrix (Fin d) (Fin d) ℝ) (v : E d) (i : Fin d) :
    mat A v i = ∑ j, A i j * v j := by
  simp [mat, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]

lemma eDot_cont : Continuous (eDot : E d → ℝ) := by
  have : (eDot : E d → ℝ) = ⇑(eDotCLM d) := funext fun z => (eDotCLM_apply z).symm
  rw [this]; exact (eDotCLM d).continuous

lemma coord_le (v : E d) (i : Fin d) : |v i| ≤ ‖v‖ := by
  have := PiLp.norm_apply_le v i
  rwa [Real.norm_eq_abs] at this

lemma Cop_nonneg (M : Model d) : 0 ≤ M.Cop := by unfold Model.Cop; positivity

lemma g_growth (M : Model d) (y : E d) : ‖M.g y‖ ≤ ‖M.g 0‖ + M.Cop * ‖y‖ := by
  have h := (drift_lipschitz M).1.norm_sub_le y 0
  rw [Real.coe_toNNReal _ (Cop_nonneg M), sub_zero] at h
  have := norm_sub_norm_le (M.g y) (M.g 0)
  linarith

/-- `a = |σ′e|² = ∑_{i,i',j} σ_{ij} σ_{i'j}`. -/
noncomputable def sigA (M : Model d) : ℝ := ∑ i, ∑ i', ∑ j, M.σ i j * M.σ i' j

lemma ae_ineq (M : Model d) (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → E d)
    (hB : EthierKurtz.IsStandardBrownian P B) (X : E d → ℝ≥0 → Ω → E d)
    (hsol : IsSolution M.g M.σ B X) (ε : ℝ) (hε : 0 < ε) (x : E d) (t : ℝ≥0) :
    ∃ K : Fin d → Fin d → Ω → ℝ, (∀ i j, Integrable (K i j) P ∧ ∫ ω, K i j ω ∂P = 0) ∧
      ∀ᵐ ω ∂P, sigA M / 2 * weightedOcc X ε x t ω ≤
        F ε (X x t ω) - ∑ i, ∑ j, K i j ω +
          d * (4 * ε / 3) * (‖M.g 0‖ * t.val + M.Cop * ∫ u in (0 : ℝ)..t.val, ‖X x u.toNNReal ω‖) := by
  set Fl := natFilt B hB.1 with hFl
  have hWF : ∀ s : ℝ≥0, Indep (Fl s)
      (MeasurableSpace.comap (fun ω (p : ℝ≥0 × Fin d) => B (s + p.1) ω p.2 - B s ω p.2)
        inferInstance) P := fun s => brownian_past_indep_future P B hB s
  have hFA : ∀ s : ℝ≥0, Measurable[Fl s] (B s) := natFilt_B B hB.1
  obtain ⟨ito1, ito2, ito3⟩ :=
    ManyServerQED.Scheduling.brownian_ito_formula_for_given_filtration hB Fl hWF hFA
  have hlip := (drift_lipschitz M).1
  obtain ⟨had, hmeasX, -⟩ := solution_adapted M.g M.Cop.toNNReal hlip M.σ B hB.1 X hsol x
  have hadF : ∀ s, Measurable[Fl s] (X x s) := had
  have hXc : ∀ ω, Continuous fun s => X x s ω := fun ω => (hsol x ω).1
  -- integrands of the Itô integrals of `∇F`
  set H' : Fin d → Fin d → ℝ≥0 → Ω → ℝ := fun i j s ω =>
    fderiv ℝ (F ε) (X x s ω) (EuclideanSpace.single i 1) * M.σ i j with hH'
  have hH'eq : ∀ i j s ω, H' i j s ω = 4 * ε / 3 * rhoD ε (eDot (X x s ω)) * M.σ i j := by
    intro i j s ω
    simp only [hH', fderiv_F_apply ε hε, eDot_single, mul_one]
  have hφc : ∀ i j, Continuous fun y : E d => 4 * ε / 3 * rhoD ε (eDot y) * M.σ i j :=
    fun i j => (continuous_const.mul ((rhoD_cont ε hε).comp eDot_cont)).mul continuous_const
  have hH'cont : ∀ i j ω, Continuous fun s => H' i j s ω := by
    intro i j ω
    simp_rw [hH'eq]
    exact (hφc i j).comp (hXc ω)
  have hH'meas : ∀ i j s, Measurable[Fl s] (H' i j s) := by
    intro i j s
    have : H' i j s = (fun y : E d => 4 * ε / 3 * rhoD ε (eDot y) * M.σ i j) ∘ X x s :=
      funext fun ω => hH'eq i j s ω
    rw [this]
    exact (hφc i j).measurable.comp (hadF s)
  choose K hK using fun i j => ito1 j (H' i j) (hH'meas i j) (hH'cont i j)
  have hKbd : ∀ i j s ω, |H' i j s ω| ≤ 4 * ε / 3 * |M.σ i j| := by
    intro i j s ω
    rw [hH'eq, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 4 * ε / 3)]
    have h1 := rhoD_mem ε hε (eDot (X x s ω))
    rw [abs_of_nonneg h1.1]
    have h2 : 4 * ε / 3 * rhoD ε (eDot (X x s ω)) ≤ 4 * ε / 3 :=
      mul_le_of_le_one_right (by positivity) h1.2
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have hKint : ∀ i j, Integrable (K i j t) P ∧ ∫ ω, K i j t ω ∂P = 0 := by
    intro i j
    obtain ⟨h1, -, h3⟩ := ito2 j (H' i j) (K i j) (hH'meas i j) (hH'cont i j) _ (hKbd i j)
      (hK i j) t
    exact ⟨h1.integrable one_le_two, h3⟩
  -- the semimartingale decomposition of `X` coordinatewise
  set H : Fin d → Fin d → ℝ≥0 → Ω → ℝ := fun i j _ _ => M.σ i j with hH
  set J : Fin d → Fin d → ℝ≥0 → Ω → ℝ := fun i j s ω => M.σ i j * (B s ω j - B 0 ω j) with hJ
  set b : Fin d → ℝ≥0 → Ω → ℝ := fun i s ω => M.g (X x s ω) i with hb
  have hgc : Continuous M.g := hlip.continuous
  have hbc : ∀ i ω, Continuous fun s => b i s ω := fun i ω =>
    (continuous_apply i |>.comp (PiLp.continuous_ofLp 2 _)).comp (hgc.comp (hXc ω))
  have hbm : ∀ i s, Measurable[Fl s] (b i s) := by
    intro i s
    have : b i s = (fun y : E d => M.g y i) ∘ X x s := rfl
    rw [this]
    exact ((continuous_apply i |>.comp (PiLp.continuous_ofLp 2 _)).comp hgc).measurable.comp
      (hadF s)
  have hJ' : ∀ i j, EthierKurtz.HasBrownianItoIntegral P Fl (fun s ω => B s ω j) (H i j) (J i j) :=
    fun i j => ito_const P Fl (fun s ω => B s ω j) (M.σ i j)
  have hrep : ∀ᵐ ω ∂P, ∀ (s : ℝ≥0) (i : Fin d), X x s ω i = X x 0 ω i + (∑ j, J i j s ω) +
      ∫ u in (0 : ℝ)..s.val, b i u.toNNReal ω := by
    refine Eventually.of_forall fun ω s i => ?_
    have hs := (hsol x ω).2 s
    have h0 := (hsol x ω).2 0
    have hint : IntervalIntegrable (fun u : ℝ => M.g (X x u.toNNReal ω)) volume 0 s.val :=
      (hgc.comp ((hXc ω).comp continuous_real_toNNReal)).intervalIntegrable _ _
    have hcomm : ∫ u in (0 : ℝ)..s.val, M.g (X x u.toNNReal ω) i =
        (∫ u in (0 : ℝ)..s.val, M.g (X x u.toNNReal ω)) i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm hint
    rw [hs, h0]
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero, hJ, hb]
    rw [PiLp.add_apply, PiLp.add_apply, PiLp.add_apply, mat_apply, mat_apply, hcomm]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring_nf
    exact add_right_comm _ _ _
  have hito := ito3 d (fun s => X x s) hmeasX hXc hadF H J b (fun _ _ _ => measurable_const)
    (fun _ _ _ => continuous_const) hJ' hbm hbc hrep (F ε) (contDiff_F ε hε) K hK t
  refine ⟨fun i j => K i j t, hKint, ?_⟩
  filter_upwards [hito] with ω hω
  beta_reduce at hω
  have hcX : Continuous fun u : ℝ => X x u.toNNReal ω := (hXc ω).comp continuous_real_toNNReal
  set G := ∫ u in (0 : ℝ)..t.val, ‖X x u.toNNReal ω‖ with hG
  have hQ : (∑ i, ∑ i', ∑ j, ∫ u in (0 : ℝ)..t.val,
      fderiv ℝ (fderiv ℝ (F ε)) (X x u.toNNReal ω) (EuclideanSpace.single i 1)
        (EuclideanSpace.single i' 1) * H i j u.toNNReal ω * H i' j u.toNNReal ω) =
      sigA M * weightedOcc X ε x t ω := by
    have h1 : ∀ i i' j, (∫ u in (0 : ℝ)..t.val,
        fderiv ℝ (fderiv ℝ (F ε)) (X x u.toNNReal ω) (EuclideanSpace.single i 1)
          (EuclideanSpace.single i' 1) * H i j u.toNNReal ω * H i' j u.toNNReal ω) =
        weightedOcc X ε x t ω * (M.σ i j * M.σ i' j) := by
      intro i i' j
      simp only [hH, fderiv2_F_apply ε hε, eDot_single, mul_one]
      simp_rw [mul_assoc]
      rw [intervalIntegral.integral_mul_const]
      rfl
    simp_rw [h1]
    rw [sigA, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hDi : ∀ i, |∫ u in (0 : ℝ)..t.val,
      fderiv ℝ (F ε) (X x u.toNNReal ω) (EuclideanSpace.single i 1) * b i u.toNNReal ω| ≤
      4 * ε / 3 * (‖M.g 0‖ * t.val + M.Cop * G) := by
    intro i
    simp only [hb, fderiv_F_apply ε hε, eDot_single, mul_one]
    refine (intervalIntegral.abs_integral_le_integral_abs t.2).trans ?_
    have hc1 : Continuous fun u : ℝ =>
        |4 * ε / 3 * rhoD ε (eDot (X x u.toNNReal ω)) * M.g (X x u.toNNReal ω) i| := by
      refine continuous_abs.comp ?_
      refine ((continuous_const.mul ((rhoD_cont ε hε).comp (eDot_cont.comp hcX)))).mul ?_
      exact (continuous_apply i |>.comp (PiLp.continuous_ofLp 2 _)).comp (hgc.comp hcX)
    have hc2 : Continuous fun u : ℝ => 4 * ε / 3 * (‖M.g 0‖ + M.Cop * ‖X x u.toNNReal ω‖) :=
      continuous_const.mul (continuous_const.add (continuous_const.mul (continuous_norm.comp hcX)))
    calc (∫ u in (0 : ℝ)..t.val,
          |4 * ε / 3 * rhoD ε (eDot (X x u.toNNReal ω)) * M.g (X x u.toNNReal ω) i|)
        ≤ ∫ u in (0 : ℝ)..t.val, 4 * ε / 3 * (‖M.g 0‖ + M.Cop * ‖X x u.toNNReal ω‖) := by
          refine intervalIntegral.integral_mono_on t.2 (hc1.intervalIntegrable _ _)
            (hc2.intervalIntegrable _ _) fun u _ => ?_
          set y := X x u.toNNReal ω
          have h1 := rhoD_mem ε hε (eDot y)
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 4 * ε / 3),
            abs_of_nonneg h1.1]
          have h2 : |M.g y i| ≤ ‖M.g 0‖ + M.Cop * ‖y‖ := (coord_le _ i).trans (g_growth M y)
          have h3 : 4 * ε / 3 * rhoD ε (eDot y) ≤ 4 * ε / 3 :=
            mul_le_of_le_one_right (by positivity) h1.2
          have h4 : 0 ≤ 4 * ε / 3 * rhoD ε (eDot y) := mul_nonneg (by positivity) h1.1
          calc 4 * ε / 3 * rhoD ε (eDot y) * |M.g y i|
              ≤ 4 * ε / 3 * rhoD ε (eDot y) * (‖M.g 0‖ + M.Cop * ‖y‖) :=
                mul_le_mul_of_nonneg_left h2 h4
            _ ≤ 4 * ε / 3 * (‖M.g 0‖ + M.Cop * ‖y‖) :=
                mul_le_mul_of_nonneg_right h3 (by
                  have := Cop_nonneg M; positivity)
      _ = 4 * ε / 3 * (‖M.g 0‖ * t.val + M.Cop * G) := by
          have hi2 : IntervalIntegrable (fun u : ℝ => M.Cop * ‖X x u.toNNReal ω‖) volume 0 t.val :=
            (continuous_const.mul (continuous_norm.comp hcX)).intervalIntegrable _ _
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
            intervalIntegrable_const hi2,
            intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hG]
          simp only [sub_zero, smul_eq_mul]
          ring
  have hD : |∑ i, ∫ u in (0 : ℝ)..t.val,
      fderiv ℝ (F ε) (X x u.toNNReal ω) (EuclideanSpace.single i 1) * b i u.toNNReal ω| ≤
      d * (4 * ε / 3) * (‖M.g 0‖ * t.val + M.Cop * G) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => hDi i).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring_nf; rfl
  have hF0 : 0 ≤ F ε (X x 0 ω) :=
    mul_nonneg (by positivity) (rho_bounds ε hε _).1
  rw [hQ] at hω
  have := abs_le.1 hD
  linarith

lemma sigA_pos (M : Model d) : 0 < sigA M := by
  obtain ⟨c0, hc0, hell⟩ := M.elliptic
  have h := hell (fun _ => 1)
  have h1 : (fun _ : Fin d => (1:ℝ)) ⬝ᵥ (fun _ => 1) = d := by simp [dotProduct]
  have h2 : (fun _ : Fin d => (1:ℝ)) ⬝ᵥ (Matrix.mulVec (M.σ * M.σ.transpose) fun _ => 1) = sigA M := by
    simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, sigA]
  rw [h1, h2] at h
  have hd : (1:ℝ) ≤ d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0; have := M.p_sum; simp at this
    · exact_mod_cast h0
  nlinarith

lemma wocc_le (X : E d → ℝ≥0 → Ω → E d) (hXc : ∀ x ω, Continuous fun s => X x s ω)
    (ε : ℝ) (hε : 0 < ε) (x : E d) (t : ℝ≥0) (ω : Ω) :
    weightedOcc X ε x t ω ≤ t := by
  have hcX : Continuous fun u : ℝ => X x u.toNNReal ω := (hXc x ω).comp continuous_real_toNNReal
  show (∫ u in (0 : ℝ)..(t : ℝ), wt ε (eDot (X x u.toNNReal ω))) ≤ t
  calc (∫ u in (0 : ℝ)..(t : ℝ), wt ε (eDot (X x u.toNNReal ω)))
      ≤ ∫ u in (0 : ℝ)..(t : ℝ), (1 : ℝ) :=
        intervalIntegral.integral_mono_on t.2
          (((wt_cont ε hε).comp (eDot_cont.comp hcX)).intervalIntegrable _ _)
          intervalIntegrable_const fun u _ => (wt_mem ε hε _).2
    _ = t := by simp

lemma case_small (M : Model d) (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → E d) (hB : EthierKurtz.IsStandardBrownian P B) (X : E d → ℝ≥0 → Ω → E d)
    (hsol : IsSolution M.g M.σ B X) (Cm : ℝ) (hCm : 0 < Cm)
    (hmom : ∀ (x : E d) (t : ℝ≥0),
      ∫⁻ ω, ‖X x t ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (Real.exp (Cm * t) * (‖x‖ ^ 2 + 1)))
    (ϵ : ℝ) (hϵ : 0 < ϵ) (t : ℝ≥0) (x : E d)
    (hLi : Integrable (fun ω => weightedOcc X ϵ x t ω) P) :
    sigA M / 2 * ∫ ω, weightedOcc X ϵ x t ω ∂P ≤
      4 * ϵ / 3 * (d * (Real.exp (Cm * t) * (1 + ‖x‖)) + ϵ) + d * (4 * ϵ / 3) *
        (‖M.g 0‖ * t + M.Cop * (t * (Real.exp (Cm * t) * (1 + ‖x‖)))) := by
  have hCop := Cop_nonneg M
  have hXc : ∀ x ω, Continuous fun s => X x s ω := fun x ω => (hsol x ω).1
  set Λ := Real.exp (Cm * t) * (1 + ‖x‖) with hΛ
  set a := sigA M with ha_def
  obtain ⟨K, hK, hae⟩ := ae_ineq M P B hB X hsol ϵ hϵ x t
  have hlip := (drift_lipschitz M).1
  obtain ⟨-, hmeasX, -⟩ := solution_adapted M.g M.Cop.toNNReal hlip M.σ B hB.1 X hsol x
  -- first moments
  have hm1 : ∀ s : ℝ≥0, (s : ℝ) ≤ t →
      Integrable (fun ω => ‖X x s ω‖) P ∧ ∫ ω, ‖X x s ω‖ ∂P ≤ Λ := by
    intro s hs
    obtain ⟨h1, h2⟩ := moment_one' (X x s) (hmeasX s) Cm s (by positivity) x (hmom x s)
    refine ⟨h1, h2.trans ?_⟩
    rw [hΛ]
    gcongr
  obtain ⟨hGi, hGb⟩ := time_integral_bound (fun s => X x s) hmeasX (hXc x) (t : ℝ) t.2 Λ
    (by positivity) hm1
  obtain ⟨hXti, hXtb⟩ := hm1 t le_rfl
  -- integrability of `F(X_t)`
  have hFc : Continuous (F ϵ : E d → ℝ) := (contDiff_F ϵ hϵ).continuous
  have hFb : ∀ ω, ‖F ϵ (X x t ω)‖ ≤ 4 * ϵ / 3 * (d * ‖X x t ω‖ + ϵ) := by
    intro ω
    have hr := rho_bounds ϵ hϵ (eDot (X x t ω))
    have he := abs_eDot_le (X x t ω)
    rw [Real.norm_eq_abs, F, abs_of_nonneg (mul_nonneg (by positivity) hr.1)]
    have : rho ϵ (eDot (X x t ω)) ≤ d * ‖X x t ω‖ + ϵ := by linarith [hr.2]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hFi : Integrable (fun ω => F ϵ (X x t ω)) P :=
    Integrable.mono' (((hXti.const_mul (d : ℝ)).add (integrable_const ϵ)).const_mul (4 * ϵ / 3))
      (hFc.measurable.comp (hmeasX t)).aestronglyMeasurable (Eventually.of_forall hFb)
  have hFint : ∫ ω, F ϵ (X x t ω) ∂P ≤ 4 * ϵ / 3 * (d * Λ + ϵ) := by
    calc ∫ ω, F ϵ (X x t ω) ∂P ≤ ∫ ω, 4 * ϵ / 3 * (d * ‖X x t ω‖ + ϵ) ∂P :=
          integral_mono hFi (((hXti.const_mul (d : ℝ)).add (integrable_const ϵ)).const_mul _)
            fun ω => (le_abs_self _).trans (hFb ω)
      _ = 4 * ϵ / 3 * (d * ∫ ω, ‖X x t ω‖ ∂P + ϵ) := by
          rw [integral_const_mul, integral_add (hXti.const_mul _) (integrable_const _),
            integral_const_mul]
          simp
      _ ≤ 4 * ϵ / 3 * (d * Λ + ϵ) := by gcongr
  -- the martingale terms
  have hSi : Integrable (fun ω => ∑ i, ∑ j, K i j ω) P :=
    integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => (hK i j).1
  have hS0 : ∫ ω, ∑ i, ∑ j, K i j ω ∂P = 0 := by
    rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => (hK i j).1]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_finset_sum _ fun j _ => (hK i j).1]
    exact Finset.sum_eq_zero fun j _ => (hK i j).2
  set G : Ω → ℝ := fun ω => ∫ u in (0 : ℝ)..t.val, ‖X x u.toNNReal ω‖ with hG
  have hTi : Integrable (fun ω => d * (4 * ϵ / 3) * (‖M.g 0‖ * t.val + M.Cop * G ω)) P :=
    ((integrable_const _).add (hGi.const_mul _)).const_mul _
  have hRi := (hFi.sub hSi).add hTi
  have hmain : a / 2 * ∫ ω, weightedOcc X ϵ x t ω ∂P ≤
      4 * ϵ / 3 * (d * Λ + ϵ) + d * (4 * ϵ / 3) * (‖M.g 0‖ * t + M.Cop * (t * Λ)) := by
    rw [← integral_const_mul]
    calc ∫ ω, a / 2 * weightedOcc X ϵ x t ω ∂P
        ≤ ∫ ω, (F ϵ (X x t ω) - ∑ i, ∑ j, K i j ω +
            d * (4 * ϵ / 3) * (‖M.g 0‖ * t.val + M.Cop * G ω)) ∂P :=
          integral_mono_ae (hLi.const_mul _) hRi hae
      _ = ∫ ω, F ϵ (X x t ω) ∂P - 0 +
            d * (4 * ϵ / 3) * (‖M.g 0‖ * t + M.Cop * ∫ ω, G ω ∂P) := by
          have hFSi : Integrable (fun ω => F ϵ (X x t ω) - ∑ i, ∑ j, K i j ω) P := hFi.sub hSi
          have hT2 : Integrable (fun ω => M.Cop * G ω) P := hGi.const_mul _
          rw [integral_add hFSi hTi, integral_sub hFi hSi, hS0, integral_const_mul,
            integral_add (integrable_const _) hT2, integral_const, integral_const_mul]
          simp
      _ ≤ 4 * ϵ / 3 * (d * Λ + ϵ) - 0 +
            d * (4 * ϵ / 3) * (‖M.g 0‖ * t + M.Cop * (t * Λ)) := by
          have hGb' : ∫ ω, G ω ∂P ≤ t * Λ := hGb
          have : 0 ≤ (d : ℝ) * (4 * ϵ / 3) := by positivity
          have h2 : ‖M.g 0‖ * t + M.Cop * ∫ ω, G ω ∂P ≤ ‖M.g 0‖ * t + M.Cop * (t * Λ) := by
            linarith [mul_le_mul_of_nonneg_left hGb' hCop]
          exact add_le_add (sub_le_sub_right hFint 0) (mul_le_mul_of_nonneg_left h2 this)
      _ = 4 * ϵ / 3 * (d * Λ + ϵ) + d * (4 * ϵ / 3) * (‖M.g 0‖ * t + M.Cop * (t * Λ)) := by
          rw [sub_zero]
  exact hmain

lemma arith_final (a ϵ Λ t K0 dd g0 Cop : ℝ) (ha : 0 < a) (hϵ : 0 < ϵ) (hsmall : ϵ < 1)
    (hΛ1 : 1 ≤ Λ) (ht : 0 ≤ t) (hd0 : 0 ≤ dd) (hg0 : 0 ≤ g0) (hCop : 0 ≤ Cop)
    (hK0def : K0 = 1 + dd + dd * g0 + dd * Cop) (W : ℝ)
    (hmain : a / 2 * W ≤ 4 * ϵ / 3 * (dd * Λ + ϵ) + dd * (4 * ϵ / 3) * (g0 * t + Cop * (t * Λ))) :
    W ≤ (8 / (3 * a) * K0 + 1) * ϵ * Λ * (1 + t) := by
  have hkey : dd * Λ + ϵ + dd * (g0 * t + Cop * (t * Λ)) ≤ K0 * Λ * (1 + t) := by
    rw [hK0def]
    have e1 : ϵ ≤ Λ * (1 + t) := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ Λ) ht]
    have e2 : dd * Λ ≤ dd * Λ * (1 + t) := by
      nlinarith [mul_nonneg (mul_nonneg hd0 (by linarith : (0:ℝ) ≤ Λ)) ht]
    have e3 : dd * (g0 * t) ≤ dd * g0 * Λ * (1 + t) := by
      have : t ≤ Λ * (1 + t) := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ Λ - 1) ht]
      have : 0 ≤ dd * g0 := by positivity
      nlinarith
    have e4 : dd * (Cop * (t * Λ)) ≤ dd * Cop * Λ * (1 + t) := by
      have : 0 ≤ dd * Cop * Λ := by
        have : 0 ≤ Λ := by linarith
        positivity
      nlinarith
    nlinarith
  have hK0 : 0 ≤ K0 := by rw [hK0def]; positivity
  have h1 : a / 2 * W ≤ 4 * ϵ / 3 * (K0 * Λ * (1 + t)) := by
    calc a / 2 * W
        ≤ 4 * ϵ / 3 * (dd * Λ + ϵ) + dd * (4 * ϵ / 3) * (g0 * t + Cop * (t * Λ)) := hmain
      _ = 4 * ϵ / 3 * (dd * Λ + ϵ + dd * (g0 * t + Cop * (t * Λ))) := by ring
      _ ≤ 4 * ϵ / 3 * (K0 * Λ * (1 + t)) := mul_le_mul_of_nonneg_left hkey (by positivity)
  have hW : W = (2 / a) * (a / 2 * W) := by
    rw [← mul_assoc, show 2 / a * (a / 2) = 1 by field_simp, one_mul]
  have hL : W ≤ 8 * ϵ / (3 * a) * (K0 * Λ * (1 + t)) := by
    rw [hW]
    calc 2 / a * (a / 2 * W) ≤ 2 / a * (4 * ϵ / 3 * (K0 * Λ * (1 + t))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 8 * ϵ / (3 * a) * (K0 * Λ * (1 + t)) := by ring
  have : 0 ≤ ϵ * Λ * (1 + t) := by
    have : 0 ≤ Λ := by linarith
    positivity
  have : 8 * ϵ / (3 * a) * (K0 * Λ * (1 + t)) = 8 / (3 * a) * K0 * (ϵ * Λ * (1 + t)) := by ring
  nlinarith

theorem prop37 (M : Model d) (P : Measure Ω)
    (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ ϵ : ℝ, 0 < ϵ → ∀ (t : ℝ≥0) (x : E d),
      ∫ ω, weightedOcc X ϵ x t ω ∂P ≤ C * ϵ * Real.exp (c * t) * (1 + ‖x‖) * (1 + t) := by
  obtain ⟨hP, hB, hsol⟩ := hX
  have ha := sigA_pos M
  have hCop := Cop_nonneg M
  obtain ⟨Cm, hCm, hmom⟩ := solution_moments P B hB M.g ‖M.g 0‖ M.Cop (norm_nonneg _) hCop
    (g_growth M) M.σ X hsol 2 le_rfl
  set K0 : ℝ := 1 + d + d * ‖M.g 0‖ + d * M.Cop with hK0def
  have hK0 : 0 ≤ K0 := by positivity
  refine ⟨8 / (3 * sigA M) * K0 + 1, Cm, by positivity, hCm, fun ϵ hϵ t x => ?_⟩
  have hXc : ∀ x ω, Continuous fun s => X x s ω := fun x ω => (hsol x ω).1
  have hΛ1 : 1 ≤ Real.exp (Cm * t) * (1 + ‖x‖) := by
    have : 1 ≤ Real.exp (Cm * t) := Real.one_le_exp (by positivity)
    have : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
    nlinarith
  have hRHS0 : 0 ≤ (8 / (3 * sigA M) * K0 + 1) * ϵ * Real.exp (Cm * t) * (1 + ‖x‖) * (1 + t) := by
    have : (0:ℝ) ≤ t := t.2
    positivity
  by_cases hLi : Integrable (fun ω => weightedOcc X ϵ x t ω) P
  swap
  · rw [integral_undef hLi]; exact hRHS0
  by_cases h1 : 1 ≤ ϵ
  · have hA : 1 ≤ 8 / (3 * sigA M) * K0 + 1 := by
      have : 0 ≤ 8 / (3 * sigA M) * K0 := by positivity
      linarith
    have h2 : 1 ≤ (8 / (3 * sigA M) * K0 + 1) * ϵ := one_le_mul_of_one_le_of_one_le hA h1
    have h3 : 1 ≤ (8 / (3 * sigA M) * K0 + 1) * ϵ * Real.exp (Cm * t) * (1 + ‖x‖) := by
      rw [mul_assoc _ (Real.exp _)]
      exact one_le_mul_of_one_le_of_one_le h2 hΛ1
    have ht : (0:ℝ) ≤ t := t.2
    calc ∫ ω, weightedOcc X ϵ x t ω ∂P ≤ ∫ _ω, (t : ℝ) ∂P :=
          integral_mono hLi (integrable_const _) fun ω => wocc_le X hXc ϵ hϵ x t ω
      _ = t := by simp
      _ ≤ _ := by nlinarith
  · have hmain := case_small M P B hB X hsol Cm hCm hmom ϵ hϵ t x hLi
    have := arith_final (sigA M) ϵ (Real.exp (Cm * t) * (1 + ‖x‖)) t K0 d ‖M.g 0‖ M.Cop ha hϵ
      (by linarith) hΛ1 t.2 (Nat.cast_nonneg d) (norm_nonneg _) hCop hK0def _ hmain
    calc _ ≤ _ := this
      _ = _ := by ring

end GPhNGIDiffusion.OccupationCLT.P37

open MeasureTheory
open scoped NNReal
open GPhNGIDiffusion.OccupationCLT

theorem solution {d : ℕ} (M : Model d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ ϵ : ℝ, 0 < ϵ → ∀ (t : ℝ≥0) (x : E d),
      ∫ ω, weightedOcc X ϵ x t ω ∂P ≤ C * ϵ * Real.exp (c * t) * (1 + ‖x‖) * (1 + t) :=
  GPhNGIDiffusion.OccupationCLT.P37.prop37 M P B X hX
