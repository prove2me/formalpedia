-- Prove2me | solution 2 for MFHeisGibbs.corollary_6
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T05:31:54.11403+00:00
-- url     : https://prove2.me/submissions/71c59b5a-4dfb-4cc9-8cfd-f7dda3b6a235

import Definitions.hex_ed.hex_66.Def_MFHeisGibbs_Generators
import Definitions.hex_f8.hex_e2.Def_MFHeisGibbs_KMS
import Definitions.hex_40.hex_c1.Def_MFHeisGibbs_Supplement_Transfer
import Theorems.hex_0d.hex_73.Thm_MFHeisGibbs_theorem_2
import Theorems.hex_47.hex_df.Thm_MFHeisGibbs_Supplement_theorem_4
import Theorems.hex_90.hex_43.Thm_DaviesMFHeis_corollary_C_4
import Theorems.hex_35.hex_e3.Thm_MFHeisGibbs_lemma_20_corollary_5
import Theorems.hex_fe.hex_d8.Thm_MFHeisGibbs_lemma_1
import Theorems.hex_43.hex_69.Thm_MFHeisGibbs_proposition_1
import Theorems.hex_5f.hex_c7.Thm_MFHeisGibbs_lemma_3
import Theorems.hex_cc.hex_ea.Thm_MFHeisGibbs_lemma_13
import Theorems.hex_c0.hex_78.Thm_MFHeisGibbs_lemma_14
import Theorems.hex_6f.hex_c4.Thm_MFHeisGibbs_oft_filter_comparison
import Theorems.hex_be.hex_4e.Thm_MFHeisGibbs_coherent_band_comparison
import Theorems.hex_68.hex_8f.Thm_MFHeisGibbs_oft_Rn_invariance
section

open Matrix MFHeisGibbs MFHeisGibbs.Supplement MeasureTheory
open scoped ComplexConjugate ComplexOrder

namespace PnAux

variable {n : ℕ}

/-! ### Nonnegativity of the KMS norm -/

/-- `e^{−rH_n}`. -/
noncomputable def expH (n : ℕ) (r : ℝ) : Op n := NormedSpace.exp ((-(r : ℂ)) • Hn n)

theorem smulH_herm (r : ℝ) : ((-(r : ℂ)) • Hn n).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_smul, (Hn_isHermitian n).eq]
  simp

theorem expH_herm (r : ℝ) : (expH n r).IsHermitian := (smulH_herm r).exp

theorem expH_mul (a b : ℝ) : expH n a * expH n b = expH n (a + b) := by
  unfold expH
  rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl (Hn n)).smul_left _ |>.smul_right _)]
  congr 1
  push_cast
  rw [neg_add, add_smul]

theorem trace_expH_pos (r : ℝ) : 0 < trace (expH n r) := by
  have hsplit : expH n r = (expH n (r / 2))ᴴ * expH n (r / 2) := by
    rw [(expH_herm (r / 2)).eq, expH_mul]; congr 1; ring
  rw [hsplit]
  refine lt_of_le_of_ne (posSemidef_conjTranspose_mul_self _).trace_nonneg ?_
  intro h
  have h0 := trace_conjTranspose_mul_self_eq_zero_iff.mp h.symm
  have hu : IsUnit (expH n (r / 2)) := Matrix.isUnit_exp _
  have : Nonempty (Fin n → Bool) := ⟨fun _ => false⟩
  exact hu.ne_zero h0

theorem partition_pos (β : ℝ) : 0 < partition β n :=
  (Complex.pos_iff.mp (trace_expH_pos (n := n) β)).1

theorem trace_expH_eq (β : ℝ) : trace (expH n β) = (partition β n : ℂ) := by
  have h := Complex.pos_iff.mp (trace_expH_pos (n := n) β)
  apply Complex.ext
  · rfl
  · simp [← h.2]

theorem rhoPow_eq (β a : ℝ) :
    rhoPow β a n = ((partition β n ^ (-a) : ℝ) : ℂ) • expH n (a * β) := rfl

theorem rhoPow_herm (β a : ℝ) : (rhoPow β a n).IsHermitian := by
  rw [rhoPow_eq]
  unfold Matrix.IsHermitian
  rw [conjTranspose_smul, (expH_herm _).eq]
  simp

theorem rhoPow_mul (β a b : ℝ) : rhoPow β a n * rhoPow β b n = rhoPow β (a + b) n := by
  rw [rhoPow_eq, rhoPow_eq, rhoPow_eq, smul_mul_smul_comm, expH_mul, ← Complex.ofReal_mul,
    ← Real.rpow_add (partition_pos β)]
  congr 2
  · ring_nf
  · ring

theorem trace_rho (β : ℝ) : trace (rhoPow β 1 n) = 1 := by
  rw [rhoPow_eq, trace_smul, one_mul, trace_expH_eq, smul_eq_mul, ← Complex.ofReal_mul,
    Real.rpow_neg_one, inv_mul_cancel₀ (partition_pos β).ne']
  simp

theorem kmsNormSq_nonneg (β : ℝ) (X : Op n) : 0 ≤ kmsNormSq β X := by
  set R := rhoPow β (1 / 4) n
  have hR : Rᴴ = R := (rhoPow_herm β (1 / 4)).eq
  have hP : rhoPow β (1 / 2) n = R * R := by rw [rhoPow_mul]; norm_num
  have key : kmsInner β X X = trace ((R * X * R)ᴴ * (R * X * R)) := by
    rw [kmsInner, hP, conjTranspose_mul, conjTranspose_mul, hR]
    rw [show R * R * Xᴴ * (R * R) * X = R * (R * Xᴴ * R * (R * X)) by simp only [Matrix.mul_assoc],
      trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h := (posSemidef_conjTranspose_mul_self (R * X * R)).trace_nonneg
  rw [← key] at h
  exact (Complex.nonneg_iff.mp h).1

end PnAux

open MFHeisGibbs PnAux

theorem MFHeisGibbs.coherent_Pn_perp_bound (h : ℝ → ℂ) (hh : KMSRel h) (β : ℝ) (hβ : 0 ≤ β)
    (hm : 0 < mf β h) (n : ℕ) (hn : 2 ≤ n) (X : Op n) (hX : X ∈ hsPerp (Pn n)) :
    mf β h ^ 4 / (54 * Nf β h ^ 2) * kmsNormSq β X ≤ dirichlet β (LC β h n) X := by
  obtain ⟨h1, h2, -, -⟩ := theorem_2 h hh β hβ hm n hn
  exact (mul_le_mul_of_nonneg_right h2 (kmsNormSq_nonneg β X)).trans (h1 X hX)
end


open Matrix MFHeisGibbs MFHeisGibbs.Supplement
open scoped ComplexOrder

namespace Cor6Aux


variable {n : ℕ}

theorem specProj_eq_cfc {H : Op n} (hH : H.IsHermitian) (E : ℝ) :
    specProj hH E = cfc (Set.indicator {E} (1 : ℝ → ℝ)) H := by
  classical
  rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, specProj]
  have hd : (fun i => if hH.eigenvalues i = E then (1 : ℂ) else 0) =
      RCLike.ofReal ∘ (Set.indicator {E} (1 : ℝ → ℝ)) ∘ hH.eigenvalues := by
    funext i
    by_cases h : hH.eigenvalues i = E <;> simp [h, Function.comp_def]
  rw [hd]
  rfl

theorem herm_mul_cfc {H : Op n} (hH : H.IsHermitian) (f : ℝ → ℝ) :
    H * cfc f H = cfc (fun x ↦ x * f x) H := by
  rw [_root_.cfc_mul _ _ _ (H.finite_real_spectrum.continuousOn _)
    (H.finite_real_spectrum.continuousOn _), cfc_id' ℝ H hH.isSelfAdjoint]

theorem herm_cfc_mul {H : Op n} (hH : H.IsHermitian) (f : ℝ → ℝ) :
    cfc f H * H = cfc (fun x ↦ f x * x) H := by
  rw [_root_.cfc_mul _ _ _ (H.finite_real_spectrum.continuousOn _)
    (H.finite_real_spectrum.continuousOn _), cfc_id' ℝ H hH.isSelfAdjoint]

theorem mul_specProj {H : Op n} (hH : H.IsHermitian) (E : ℝ) :
    H * specProj hH E = (E : ℂ) • specProj hH E := by
  rw [specProj_eq_cfc, herm_mul_cfc hH, Complex.coe_smul,
    ← cfc_smul E _ H (H.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = E <;> simp [hx]

theorem specProj_mul {H : Op n} (hH : H.IsHermitian) (E : ℝ) :
    specProj hH E * H = (E : ℂ) • specProj hH E := by
  rw [specProj_eq_cfc, herm_cfc_mul hH, Complex.coe_smul,
    ← cfc_smul E _ H (H.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = E <;> simp [hx]

theorem proj_sandwich_eq_zero {H D : Op n} (hH : H.IsHermitian) (hD : H * D = D * H)
    {E' E : ℝ} (hne : E' ≠ E) : specProj hH E' * D * specProj hH E = 0 := by
  have key : (E' : ℂ) • (specProj hH E' * D * specProj hH E) =
      (E : ℂ) • (specProj hH E' * D * specProj hH E) := by
    calc (E' : ℂ) • (specProj hH E' * D * specProj hH E)
        = specProj hH E' * H * D * specProj hH E := by
          rw [specProj_mul, smul_mul_assoc, smul_mul_assoc]
      _ = specProj hH E' * D * (H * specProj hH E) := by
          rw [Matrix.mul_assoc (specProj hH E') H D, hD, ← Matrix.mul_assoc, Matrix.mul_assoc]
      _ = (E : ℂ) • (specProj hH E' * D * specProj hH E) := by
          rw [mul_specProj, Matrix.mul_smul]
  have h2 : ((E' : ℂ) - E) • (specProj hH E' * D * specProj hH E) = 0 := by
    rw [sub_smul, key, sub_self]
  have h3 : ((E' : ℂ) - E) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast hne
  exact (smul_eq_zero.mp h2).resolve_left h3

theorem bohrComp_eq_zero_of_comm {H D : Op n} (hH : H.IsHermitian) (hD : H * D = D * H)
    {ξ : ℝ} (hξ : ξ ≠ 0) : bohrComp hH D ξ = 0 := by
  unfold bohrComp
  refine Finset.sum_eq_zero fun E' _ => Finset.sum_eq_zero fun E _ => ?_
  split_ifs with h
  · exact proj_sandwich_eq_zero hH hD (by intro e; apply hξ; rw [← h, e, sub_self])
  · rfl

theorem cohCorr_eq_zero {H D : Op n} (hH : H.IsHermitian) (hD : H * D = D * H) (β : ℝ) :
    cohCorr hH β D = 0 := by
  unfold cohCorr
  refine Finset.sum_eq_zero fun ξ _ => ?_
  by_cases hξ : ξ = 0
  · simp [hξ]
  · rw [bohrComp_eq_zero_of_comm hH hD hξ, smul_zero]

theorem genT_eq_lindbladOf {H : Op n} (hH : H.IsHermitian) (β : ℝ) (T : Op n →ₗ[ℂ] Op n)
    (hT : H * T 1 = T 1 * H) : genT hH β T = lindbladOf T := by
  rw [genT, cohCorr_eq_zero hH hT, lindbladOf]
  ext1 X
  simp


noncomputable def bohrPart {H : Op n} (hH : H.IsHermitian) (ξ : ℝ) : Op n →ₗ[ℂ] Op n where
  toFun A := bohrComp hH A ξ
  map_add' A B := by
    classical
    simp only [bohrComp, mul_add, add_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    split <;> simp_all
  map_smul' c A := by
    classical
    simp only [bohrComp, Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    split <;> simp_all

noncomputable def correctionMap {H : Op n} (hH : H.IsHermitian) (β : ℝ) : Op n →ₗ[ℂ] Op n :=
  ∑ ξ ∈ bohrFreqs hH, ((Complex.I / 2) * (Real.tanh (β * ξ / 4) : ℂ)) • bohrPart hH ξ

theorem correction_eval {H : Op n} (hH : H.IsHermitian) (β : ℝ) (A : Op n) :
    correctionMap hH β A = cohCorr hH β A := by
  simp [correctionMap, cohCorr, bohrPart, LinearMap.sum_apply]

/-- `genT` is linear in the transition map. -/
noncomputable def genTMap {H : Op n} (hH : H.IsHermitian) (β : ℝ) :
    Module.End ℂ (Op n) →ₗ[ℂ] Module.End ℂ (Op n) where
  toFun := genT hH β
  map_add' T U := by
    ext1 X
    simp only [genT, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, ← correction_eval hH β, map_add,
      add_mul, mul_add, smul_add]
    module
  map_smul' c T := by
    ext1 X
    simp only [genT, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply, ← correction_eval hH β, map_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_add, smul_comm c, RingHom.id_apply]

/-- The single-site Pauli jumps, indexed by `(i, α)`. -/
def paulis (n : ℕ) : Fin n × Fin 3 → Op n := fun a => pauliAt a.1 a.2

theorem paulis_herm (n : ℕ) (a : Fin n × Fin 3) : (paulis n a).IsHermitian :=
  pauliAt_isHermitian a.1 a.2

theorem LFfam_eq (β s : ℝ) (f : ℝ → ℂ) (hc : comm (Hn n) (transF β s f n 1) = 0) :
    LFfam (Hn_isHermitian n) β s f (paulis n) = LF β s f n := by
  have hsum : ∑ a, transFK (Hn_isHermitian n) β s f (paulis n a) = transF β s f n := by
    rw [Fintype.sum_prod_type]; rfl
  have h1 : LFfam (Hn_isHermitian n) β s f (paulis n) =
      genTMap (Hn_isHermitian n) β (∑ a, transFK (Hn_isHermitian n) β s f (paulis n a)) := by
    rw [map_sum]; rfl
  rw [h1, hsum]
  exact genT_eq_lindbladOf _ β _ (sub_eq_zero.mp hc)

theorem LCh_eq (β : ℝ) (h : ℝ → ℂ) (hc : comm (Hn n) (transC (fun ν => h (β * ν)) n 1) = 0) :
    LCh (Hn_isHermitian n) β h (paulis n) = LC β h n := by
  have hsum : ∑ a, sandwich (filtJump (Hn_isHermitian n) β h (paulis n a)) =
      transC (fun ν => h (β * ν)) n := by
    rw [Fintype.sum_prod_type]; rfl
  have h1 : LCh (Hn_isHermitian n) β h (paulis n) =
      genTMap (Hn_isHermitian n) β
        (∑ a, sandwich (filtJump (Hn_isHermitian n) β h (paulis n a))) := by
    rw [map_sum]; rfl
  rw [h1, hsum]
  exact genT_eq_lindbladOf _ β _ (sub_eq_zero.mp hc)



theorem fM_eq : fM = fun ν : ℝ => ((Real.exp (-(max ν 0) / 2) : ℝ) : ℂ) := by
  funext ν
  unfold fM
  split_ifs with h
  · simp [max_eq_right h]
  · simp [max_eq_left (le_of_not_ge h)]

theorem fM_KMSRel : KMSRel fM := by
  rw [fM_eq]
  refine ⟨by fun_prop, fun ν => ?_⟩
  simp only [Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  rcases le_total ν 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

theorem fM_isKMSFilter : IsKMSFilter fM := by
  refine ⟨fM_KMSRel, fun ν => ?_, ?_⟩
  · rw [fM_eq]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by have := le_max_right ν 0; linarith)
  · have : ((fun ν => ‖fM ν‖ ^ 2) '' Set.Iic 0) = {1} := by
      ext y; simp only [Set.mem_image, Set.mem_Iic, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩; simp [fM, hx]
      · rintro rfl; exact ⟨0, le_rfl, by simp [fM]⟩
    rw [cStar, this, csInf_singleton]; norm_num

/-- `0 ≤ min_{[−Λ,0]} |h|²`. -/
theorem minSqOn_nonneg (Λ : ℝ) (h : ℝ → ℂ) : 0 ≤ minSqOn Λ h :=
  Real.sInf_nonneg (by rintro _ ⟨x, _, rfl⟩; positivity)

theorem minSqOn_le (Λ : ℝ) (h : ℝ → ℂ) {x : ℝ} (hx : x ∈ Set.Icc (-Λ) 0) :
    minSqOn Λ h ≤ ‖h x‖ ^ 2 :=
  csInf_le ⟨0, by rintro _ ⟨y, _, rfl⟩; positivity⟩ ⟨x, hx, rfl⟩

/-! ### The Gibbs state: positivity, the KMS norm and the variance -/

/-- `e^{−rH_n}`. -/
noncomputable def expH (n : ℕ) (r : ℝ) : Op n := NormedSpace.exp ((-(r : ℂ)) • Hn n)

theorem smulH_herm (r : ℝ) : ((-(r : ℂ)) • Hn n).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_smul, (Hn_isHermitian n).eq]
  simp

theorem expH_herm (r : ℝ) : (expH n r).IsHermitian := (smulH_herm r).exp

theorem expH_mul (a b : ℝ) : expH n a * expH n b = expH n (a + b) := by
  unfold expH
  rw [← Matrix.exp_add_of_commute _ _ ((Commute.refl (Hn n)).smul_left _ |>.smul_right _)]
  congr 1
  push_cast
  rw [neg_add, add_smul]

theorem trace_expH_pos (r : ℝ) : 0 < trace (expH n r) := by
  have hsplit : expH n r = (expH n (r / 2))ᴴ * expH n (r / 2) := by
    rw [(expH_herm (r / 2)).eq, expH_mul]; congr 1; ring
  rw [hsplit]
  refine lt_of_le_of_ne (posSemidef_conjTranspose_mul_self _).trace_nonneg ?_
  intro h
  have h0 := trace_conjTranspose_mul_self_eq_zero_iff.mp h.symm
  have hu : IsUnit (expH n (r / 2)) := Matrix.isUnit_exp _
  have : Nonempty (Fin n → Bool) := ⟨fun _ => false⟩
  exact hu.ne_zero h0

theorem partition_pos (β : ℝ) : 0 < partition β n :=
  (Complex.pos_iff.mp (trace_expH_pos (n := n) β)).1

theorem trace_expH_eq (β : ℝ) : trace (expH n β) = (partition β n : ℂ) := by
  have h := Complex.pos_iff.mp (trace_expH_pos (n := n) β)
  apply Complex.ext
  · rfl
  · simp [← h.2]

theorem rhoPow_eq (β a : ℝ) :
    rhoPow β a n = ((partition β n ^ (-a) : ℝ) : ℂ) • expH n (a * β) := rfl

theorem rhoPow_herm (β a : ℝ) : (rhoPow β a n).IsHermitian := by
  rw [rhoPow_eq]
  unfold Matrix.IsHermitian
  rw [conjTranspose_smul, (expH_herm _).eq]
  simp

theorem rhoPow_mul (β a b : ℝ) : rhoPow β a n * rhoPow β b n = rhoPow β (a + b) n := by
  rw [rhoPow_eq, rhoPow_eq, rhoPow_eq, smul_mul_smul_comm, expH_mul, ← Complex.ofReal_mul,
    ← Real.rpow_add (partition_pos β)]
  congr 2
  · ring_nf
  · ring

theorem trace_rho (β : ℝ) : trace (rhoPow β 1 n) = 1 := by
  rw [rhoPow_eq, trace_smul, one_mul, trace_expH_eq, smul_eq_mul, ← Complex.ofReal_mul,
    Real.rpow_neg_one, inv_mul_cancel₀ (partition_pos β).ne']
  simp

theorem kmsNormSq_nonneg (β : ℝ) (X : Op n) : 0 ≤ kmsNormSq β X := by
  set R := rhoPow β (1 / 4) n
  have hR : Rᴴ = R := (rhoPow_herm β (1 / 4)).eq
  have hP : rhoPow β (1 / 2) n = R * R := by rw [rhoPow_mul]; norm_num
  have key : kmsInner β X X = trace ((R * X * R)ᴴ * (R * X * R)) := by
    rw [kmsInner, hP, conjTranspose_mul, conjTranspose_mul, hR]
    rw [show R * R * Xᴴ * (R * R) * X = R * (R * Xᴴ * R * (R * X)) by simp only [Matrix.mul_assoc],
      trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h := (posSemidef_conjTranspose_mul_self (R * X * R)).trace_nonneg
  rw [← key] at h
  exact (Complex.nonneg_iff.mp h).1

theorem gibbsVar_eq (β : ℝ) (X : Op n) :
    gibbsVar β X = kmsNormSq β X - Complex.normSq (trace (rhoPow β 1 n * X)) := by
  set t := trace (rhoPow β 1 n * X)
  set P := rhoPow β (1 / 2) n
  have hPP : P * P = rhoPow β 1 n := by rw [rhoPow_mul]; norm_num
  have hρ : (rhoPow β 1 n)ᴴ = rhoPow β 1 n := (rhoPow_herm β 1).eq
  have h1 : trace (P * P * X) = t := by rw [hPP]
  have h2 : trace (P * Xᴴ * P) = star t := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hPP, ← trace_conjTranspose, conjTranspose_mul, hρ,
      trace_mul_comm]
  have h3 : trace (P * P) = 1 := by rw [hPP, trace_rho]
  have hexp : kmsInner β (X - t • (1 : Op n)) (X - t • (1 : Op n)) =
      kmsInner β X X - star t * t := by
    simp only [kmsInner, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, trace_sub, trace_smul]
    rw [h1, h2, h3]
    simp only [smul_eq_mul]
    ring
  rw [gibbsVar, kmsNormSq, hexp, Complex.sub_re, kmsNormSq]
  congr 1
  rw [Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring


theorem rhoPow_zero (β : ℝ) : rhoPow β 0 n = 1 := by
  rw [rhoPow_eq, expH]; simp

theorem kmsInner_one_left (β : ℝ) (X : Op n) : kmsInner β 1 X = trace (rhoPow β 1 n * X) := by
  rw [kmsInner, conjTranspose_one, Matrix.mul_one, rhoPow_mul]; norm_num

theorem kmsNormSq_pos (β : ℝ) {X : Op n} (hX : X ≠ 0) : 0 < kmsNormSq β X := by
  set R := rhoPow β (1 / 4) n
  have hR : Rᴴ = R := (rhoPow_herm β (1 / 4)).eq
  have hP : rhoPow β (1 / 2) n = R * R := by rw [rhoPow_mul]; norm_num
  have key : kmsInner β X X = trace ((R * X * R)ᴴ * (R * X * R)) := by
    rw [kmsInner, hP, conjTranspose_mul, conjTranspose_mul, hR]
    rw [show R * R * Xᴴ * (R * R) * X = R * (R * Xᴴ * R * (R * X)) by simp only [Matrix.mul_assoc],
      trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h0 := (posSemidef_conjTranspose_mul_self (R * X * R)).trace_nonneg
  have hne : trace ((R * X * R)ᴴ * (R * X * R)) ≠ 0 := by
    intro h
    have h1 := trace_conjTranspose_mul_self_eq_zero_iff.mp h
    have hinv : rhoPow β (-(1 / 4)) n * R = 1 := by rw [rhoPow_mul]; norm_num [rhoPow_zero]
    have hinv' : R * rhoPow β (-(1 / 4)) n = 1 := by rw [rhoPow_mul]; norm_num [rhoPow_zero]
    apply hX
    calc X = rhoPow β (-(1 / 4)) n * R * X * (R * rhoPow β (-(1 / 4)) n) := by
          rw [hinv, hinv', Matrix.one_mul, Matrix.mul_one]
      _ = rhoPow β (-(1 / 4)) n * (R * X * R) * rhoPow β (-(1 / 4)) n := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h1]; simp
  have hpos : 0 < trace ((R * X * R)ᴴ * (R * X * R)) := lt_of_le_of_ne h0 (Ne.symm hne)
  rw [kmsNormSq, key]
  exact (Complex.pos_iff.mp hpos).1

/-- At `β = 0` the KMS inner product is a positive multiple of the Hilbert–Schmidt one. -/
theorem kmsInner_zero (Y X : Op n) :
    kmsInner 0 Y X = (((partition 0 n ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) ^ 2 * trace (Yᴴ * X) := by
  have h : rhoPow 0 (1 / 2) n = (((partition 0 n ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) • (1 : Op n) := by
    rw [rhoPow_eq, expH]; simp
  rw [kmsInner, h]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, trace_smul,
    smul_eq_mul]
  ring

theorem trace_eq_zero_of_kmsInner_zero {Y X : Op n} (h : kmsInner 0 Y X = 0) :
    trace (Yᴴ * X) = 0 := by
  rw [kmsInner_zero] at h
  have hc : (((partition 0 n ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) ^ 2 ≠ 0 := by
    have := Real.rpow_pos_of_pos (partition_pos (n := n) 0) (-(1 / 2 : ℝ))
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr this.ne')
  exact (mul_eq_zero.mp h).resolve_left hc

/-! ### `R_n^⊥` and `P_n^⊥` -/

/-- `R_n^⊥` is KMS-orthogonal to `I`: `C_ad` is invertible on `R_n^⊥` and kills `I`. -/
theorem Rperp_kms_one {β : ℝ} (hβ : 0 ≤ β) (hn : 2 ≤ n) (X : Op n) (hX : X ∈ hsPerp (Rn n)) :
    kmsInner β 1 X = 0 := by
  have L14 := lemma_14 β hβ n hn
  let W : Submodule ℂ (Op n) :=
    { carrier := hsPerp (Rn n)
      add_mem' := fun {X Z} hX hZ Y hY => by
        rw [Matrix.mul_add, trace_add, hX Y hY, hZ Y hY, add_zero]
      zero_mem' := fun Y _ => by simp
      smul_mem' := fun c X hX Y hY => by rw [Matrix.mul_smul, trace_smul, hX Y hY, smul_zero] }
  let C : W →ₗ[ℂ] W := (Cad n).restrict (p := W) (q := W) (fun X hX => L14.2.2.2.2.2.1 X hX)
  have hinj : Function.Injective C := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro Z hZ
    have h1 : Cad n Z = 0 := congrArg Subtype.val hZ
    have hR : (Z : Op n) ∈ Rn n := (L14.2.2.2.1 Z).mp h1
    have h2 : trace ((Z : Op n)ᴴ * (Z : Op n)) = 0 := Z.2 Z hR
    exact Subtype.ext (trace_conjTranspose_mul_self_eq_zero_iff.mp h2)
  obtain ⟨Z, hZ⟩ := (LinearMap.injective_iff_surjective.mp hinj) ⟨X, hX⟩
  have hXZ : X = Cad n Z := (congrArg Subtype.val hZ).symm
  have h1 : Cad n 1 = 0 := (L14.2.2.2.1 1).mpr (fun α => by simp)
  rw [hXZ, L14.1, h1]
  simp [kmsInner]

theorem gibbsVar_of_kms_one {β : ℝ} {X : Op n} (h : kmsInner β 1 X = 0) :
    gibbsVar β X = kmsNormSq β X := by
  rw [gibbsVar_eq, ← kmsInner_one_left, h]; simp

theorem Stot_two_diag (n : ℕ) (x : Fin n → Bool) :
    Stot n 2 x x = (1 / 2 : ℂ) * ∑ i : Fin n, (if x i then -1 else 1) := by
  simp only [Stot, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, pauliAt, Matrix.of_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [if_pos (fun _ _ => trivial)]
  cases x i <;> simp [pauli]

theorem Rperp_witness {β : ℝ} (hβ : 0 ≤ β) (hn : 2 ≤ n) :
    ∃ X ∈ hsPerp (Rn n), 0 < gibbsVar β X := by
  have L14 := lemma_14 0 le_rfl n hn
  let x0 : Fin n → Bool := fun _ => false
  let x1 : Fin n → Bool := fun _ => true
  let Y : Op n := Matrix.single x0 x1 1
  have hY : Y ∉ Rn n := by
    intro hY
    have hc : Commute (Matrix.single x0 x1 (1 : ℂ)) (Stot n 2) := hY 2
    have := diag_eq_of_commute_single hc
    rw [Stot_two_diag, Stot_two_diag] at this
    simp only [x0, x1, Bool.false_eq_true, if_false, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, mul_neg] at this
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have : (n : ℂ) = 0 := by linear_combination this
    exact hn' this
  refine ⟨Cad n Y, fun Y' hY' => ?_, ?_⟩
  · apply trace_eq_zero_of_kmsInner_zero
    rw [L14.1, (L14.2.2.2.1 Y').mpr hY']
    simp [kmsInner]
  · have hX : Cad n Y ∈ hsPerp (Rn n) := fun Y' hY' => by
      apply trace_eq_zero_of_kmsInner_zero
      rw [L14.1, (L14.2.2.2.1 Y').mpr hY']
      simp [kmsInner]
    rw [gibbsVar_of_kms_one (Rperp_kms_one hβ hn _ hX)]
    exact kmsNormSq_pos β (fun h => hY ((L14.2.2.2.1 Y).mp h))

theorem Pperp_witness {β : ℝ} (hβ : 0 ≤ β) (hn : 2 ≤ n) :
    ∃ X ∈ hsPerp (Pn n), 0 < gibbsVar β X := by
  have L3 := lemma_3 β hβ n hn
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 < i1 := by simp [i0, i1, Fin.lt_def]
  let a : Fin n → Bool := fun _ => false
  let b : Fin n → Bool := fun k => decide (k = i0)
  let Y : Op n := Matrix.single a b 1
  have hY : Y ∉ Pn n := by
    intro hY
    have hc : Commute (Matrix.single a b (1 : ℂ)) (swapOp i0 i1) := hY i0 i1 h01
    have := diag_eq_of_commute_single hc
    simp only [swapOp, permU, Matrix.of_apply] at this
    rw [if_pos (fun k => by simp [a]), if_neg] at this
    · exact one_ne_zero this
    · intro h
      have := h i0
      simp [b, Equiv.swap_inv, Equiv.swap_apply_left, i0, i1] at this
  have hX : LIP n Y ∈ hsPerp (Pn n) := by
    refine (L3.2.2.2.1 _).mp fun Y' hY' => ?_
    rw [L3.1, (L3.2.1 Y').mpr hY']
    simp [kmsInner]
  refine ⟨LIP n Y, hX, ?_⟩
  have h1 : kmsInner β 1 (LIP n Y) = 0 := (L3.2.2.2.1 _).mpr hX 1 (fun i j _ => by simp)
  rw [gibbsVar_of_kms_one h1]
  exact kmsNormSq_pos β (fun h => hY ((L3.2.1 Y).mp h))


theorem gibbsVar_nonneg (β : ℝ) (X : Op n) : 0 ≤ gibbsVar β X := kmsNormSq_nonneg β _

theorem gibbsVar_le (β : ℝ) (X : Op n) : gibbsVar β X ≤ kmsNormSq β X := by
  rw [gibbsVar_eq]; linarith [Complex.normSq_nonneg (trace (rhoPow β 1 n * X))]

/-- Coherent Dirichlet forms of KMS filters are nonnegative (Lemma 1). -/
theorem coherent_nonneg (h : ℝ → ℂ) (hh : KMSRel h) {β : ℝ} (hβ : 0 < β) (hn : 2 ≤ n)
    (X : Op n) : 0 ≤ dirichlet β (LC β h n) X := by
  rw [(lemma_1 h hh n hn).1 β hβ X]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun α _ => ?_
  refine MeasureTheory.integral_nonneg fun t => mul_nonneg (kmsNormSq_nonneg β _) ?_
  have : 0 < Real.cosh (2 * Real.pi * t / β) := Real.cosh_pos _
  positivity

/-! ### Sector gaps -/

theorem sectorGap_ge {β c : ℝ} {L : Module.End ℂ (Op n)} {V : Set (Op n)}
    (hne : ∃ X ∈ V, 0 < gibbsVar β X)
    (hb : ∀ X ∈ V, 0 < gibbsVar β X → c * gibbsVar β X ≤ dirichlet β L X) :
    c ≤ sectorGap β L V := by
  obtain ⟨X, hX, hv⟩ := hne
  refine le_csInf ⟨_, X, hX, hv, rfl⟩ ?_
  rintro _ ⟨Y, hY, hvY, rfl⟩
  rw [le_div_iff₀ hvY]
  exact hb Y hY hvY

theorem le_dirichlet_of_sectorGap {β : ℝ} {L : Module.End ℂ (Op n)} {V : Set (Op n)}
    (hnn : ∀ X ∈ V, 0 ≤ dirichlet β L X) {X : Op n} (hX : X ∈ V) (hv : 0 < gibbsVar β X) :
    sectorGap β L V * gibbsVar β X ≤ dirichlet β L X := by
  have hle : sectorGap β L V ≤ dirichlet β L X / gibbsVar β X := by
    refine csInf_le ⟨0, ?_⟩ ⟨X, hX, hv, rfl⟩
    rintro _ ⟨Y, hY, hvY, rfl⟩
    exact div_nonneg (hnn Y hY) hvY.le
  rwa [le_div_iff₀ hv] at hle

theorem sectorGap_nonneg {β : ℝ} {L : Module.End ℂ (Op n)} {V : Set (Op n)}
    (hnn : ∀ X ∈ V, 0 ≤ dirichlet β L X) : 0 ≤ sectorGap β L V := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨Y, hY, hvY, rfl⟩
  exact div_nonneg (hnn Y hY) hvY.le

theorem sectorGap_of_empty {β : ℝ} (L : Module.End ℂ (Op n)) {V : Set (Op n)}
    (hne : ¬ ∃ X ∈ V, 0 < gibbsVar β X) : sectorGap β L V = 0 := by
  have : {r : ℝ | ∃ X ∈ V, 0 < gibbsVar β X ∧ r = dirichlet β L X / gibbsVar β X} = ∅ := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨X, hX, hv, -⟩; exact hne ⟨X, hX, hv⟩
  rw [sectorGap, this, Real.sInf_empty]

/-! ### Theorem 4 specialised to `H_n` and the single-site Paulis -/

theorem pauli_band (n : ℕ) (hn : 1 ≤ n) (a : Fin n × Fin 3) {ν : ℝ} (hν : 1 < ν) :
    bohrComp (Hn_isHermitian n) (paulis n a) ν = 0 := by
  have hs : bohrComp (Hn_isHermitian n) (DaviesMFHeis.spinAt a.1 a.2) ν = 0 := by
    by_contra h
    have := DaviesMFHeis.corollary_C_4 n hn a.1 a.2 ν h
    linarith [le_abs_self ν]
  have hp : paulis n a = (2 : ℂ) • DaviesMFHeis.spinAt a.1 a.2 := by
    ext x y
    simp only [paulis, DaviesMFHeis.spinAt, DaviesMFHeis.siteOp, pauliAt, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul]
    split_ifs <;> simp
  change bohrPart (Hn_isHermitian n) ν (paulis n a) = 0
  rw [hp, map_smul]
  change (2 : ℂ) • bohrComp (Hn_isHermitian n) (DaviesMFHeis.spinAt a.1 a.2) ν = 0
  rw [hs, smul_zero]

theorem band_paulis {β : ℝ} (hβ : 0 < β) (hn : 2 ≤ n) :
    ∀ a, ∀ ν : ℝ, β / β < ν → bohrComp (Hn_isHermitian n) (paulis n a) ν = 0 :=
  fun a ν hν => pauli_band n (by omega) a (by rwa [div_self hβ.ne'] at hν)

theorem hOm_KMSRel {β : ℝ} (hβ : 0 < β) {s : ℝ} (hs : 0 < s) (hn : 2 ≤ n) (ω : ℝ) (pm : Bool) :
    KMSRel (hOm β s ω pm) :=
  (theorem_4 (Hn n) (Hn_isHermitian n) β hβ s hs (paulis n) (paulis_herm n) β hβ.le
    (band_paulis hβ hn)).1 ω pm

theorem LC_hOm_eq {β : ℝ} (hβ : 0 < β) {s : ℝ} (hs : 0 < s) (hn : 2 ≤ n) (ω : ℝ) (pm : Bool) :
    LCh (Hn_isHermitian n) β (hOm β s ω pm) (paulis n) = LC β (hOm β s ω pm) n :=
  LCh_eq β _ (lemma_20_corollary_5 _ (hOm_KMSRel hβ hs hn ω pm) s hs β hβ.le n hn).1

theorem LF_fM_eq {β : ℝ} (hβ : 0 < β) {s : ℝ} (hs : 0 < s) (hn : 2 ≤ n) :
    LFfam (Hn_isHermitian n) β s fM (paulis n) = LF β s fM n :=
  LFfam_eq β s fM (lemma_20_corollary_5 _ fM_KMSRel s hs β hβ.le n hn).2.2.1

/-- Theorem 4 (d) for `H_n`, the Pauli jumps, the Metropolis OFT generator and `Λ = β`. -/
theorem thm4_gap {β : ℝ} (hβ : 0 < β) {s : ℝ} (hs : 0 < s) (hn : 2 ≤ n)
    (V : Submodule ℂ (Op n)) (ωt : ENNReal) (κ : ℝ)
    (hinv : ∀ X ∈ V, LF β s fM n X ∈ V)
    (hone : (1 : Op n) ∈ V ∨ ∀ X ∈ V, kmsInner β 1 X = 0)
    (hne : ∃ O ∈ V, 0 < gibbsVar β O) (hωt : 0 < ωt) (hκ : 0 < κ)
    (hcoh : ∀ O ∈ V, ∀ ω : ℝ, ENNReal.ofReal |ω| ≤ ωt → ∀ pm : Bool,
      κ * minSqOn β (hOm β s ω pm) * gibbsVar β O ≤ dirichlet β (LC β (hOm β s ω pm) n) O) :
    κ * ceff β s β ωt ≤ sectorGap β (LF β s fM n) (V : Set (Op n)) := by
  have h := (theorem_4 (Hn n) (Hn_isHermitian n) β hβ s hs (paulis n) (paulis_herm n) β hβ.le
    (band_paulis hβ hn)).2.2.2.1 V ωt κ
  rw [LF_fM_eq hβ hs hn] at h
  refine h hinv hone hne hωt hκ fun O hO ω hω pm => ?_
  rw [LC_hOm_eq hβ hs hn]
  exact hcoh O hO ω hω pm

/-! ### Gaussian estimates for the filters `h_{ω,±}` -/

/-- The two phases remove the mixed term in the squared Gaussian filter. -/
theorem kOm_norm_square (β s ω x : ℝ) (pm : Bool) :
    ‖kOm β s ω pm x‖ ^ 2 = (gHat β s (ω - x / β) ^ 2 + gHat β s (ω + x / β) ^ 2) / 2 := by
  have calc_norm (a b : ℝ) :
      ‖((Real.sqrt 2)⁻¹ : ℝ) * (Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) * (a : ℂ) +
        Complex.exp (-(Complex.I * (Real.pi / 4 : ℝ))) * (b : ℂ))‖ ^ 2 = (a ^ 2 + b ^ 2) / 2 := by
    rw [mul_comm Complex.I, ← neg_mul, ← Complex.ofReal_neg, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg,
      Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four, zero_mul, add_zero, mul_zero,
      sub_zero, zero_add]
    field_simp
    ring
  cases pm
  · simpa only [kOm, pmPhase, Bool.false_eq_true, ↓reduceIte, neg_neg, add_comm] using
      calc_norm (gHat β s (ω + x / β)) (gHat β s (ω - x / β))
  · exact calc_norm _ _

theorem hOm_norm_square (β s ω x : ℝ) (pm : Bool) :
    ‖hOm β s ω pm x‖ ^ 2 = Real.exp (-x / 2) * ‖kOm β s ω pm x‖ ^ 2 := by
  rw [hOm, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), pow_two (Real.exp _), ← Real.exp_add]
  congr 2; ring

theorem fTilde_hOm (β s ω x : ℝ) (pm : Bool) : fTilde (hOm β s ω pm) x = kOm β s ω pm x := by
  rw [fTilde, hOm, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  simp [show x / 4 + -x / 4 = 0 by ring]

/-- The Gaussian prefactor `G = β/(σ√(2π))`. -/
noncomputable def Gc (β s : ℝ) : ℝ := β / (s * Real.sqrt (2 * Real.pi))

theorem Gc_pos {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) : 0 < Gc β s := by
  unfold Gc; have := Real.pi_pos; positivity

theorem gHat_sq {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) (z : ℝ) :
    gHat β s z ^ 2 = Gc β s * Real.exp (-(β ^ 2 * z ^ 2) / (2 * s ^ 2)) := by
  have h0 : (0 : ℝ) ≤ β / (s * Real.sqrt (2 * Real.pi)) := (Gc_pos hβ hs).le
  rw [gHat, mul_pow, Real.sq_sqrt h0, pow_two (Real.exp _), ← Real.exp_add, Gc]
  congr 2; field_simp; ring

theorem gHat_sq_le {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) (z : ℝ) : gHat β s z ^ 2 ≤ Gc β s := by
  rw [gHat_sq hβ hs]
  have : Real.exp (-(β ^ 2 * z ^ 2) / (2 * s ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (β * z)])
      (by positivity))
  nlinarith [Gc_pos hβ hs]

theorem gHat_sq_ge {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) {z : ℝ} (hz : |z| ≤ 2) :
    Gc β s * Real.exp (-2 * β ^ 2 / s ^ 2) ≤ gHat β s z ^ 2 := by
  rw [gHat_sq hβ hs]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Gc_pos hβ hs).le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hz2 : z ^ 2 ≤ 4 := by nlinarith [abs_nonneg z, sq_abs z]
  nlinarith [sq_nonneg β, sq_nonneg s, mul_le_mul_of_nonneg_left hz2 (sq_nonneg β),
    mul_pos (sq_pos_of_pos hβ) (sq_pos_of_pos hs)]

theorem kOm_sq_le {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) (ω x : ℝ) (pm : Bool) :
    ‖kOm β s ω pm x‖ ^ 2 ≤ Gc β s := by
  rw [kOm_norm_square]; linarith [gHat_sq_le hβ hs (ω - x / β), gHat_sq_le hβ hs (ω + x / β)]

theorem kOm_sq_ge {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) {ω x : ℝ} (hω : |ω| ≤ 1)
    (hx : |x| ≤ β) (pm : Bool) :
    Gc β s * Real.exp (-2 * β ^ 2 / s ^ 2) ≤ ‖kOm β s ω pm x‖ ^ 2 := by
  have hxb : |x / β| ≤ 1 := by rw [abs_div, abs_of_pos hβ, div_le_one hβ]; exact hx
  have h1 : |ω - x / β| ≤ 2 := (abs_sub _ _).trans (by linarith)
  have h2 : |ω + x / β| ≤ 2 := (abs_add_le _ _).trans (by linarith)
  rw [kOm_norm_square]; linarith [gHat_sq_ge hβ hs h1, gHat_sq_ge hβ hs h2]

theorem kOm_norm_neg (β s ω x : ℝ) (pm : Bool) :
    ‖kOm β s ω pm (-x)‖ = ‖kOm β s ω pm x‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [kOm_norm_square, kOm_norm_square, neg_div, sub_neg_eq_add, ← sub_eq_add_neg, add_comm]

/-- The Gaussian estimate behind (131): for `|ω| ≤ 1`, `m_h > 0` and
`e^{−β−2β²/σ²} min_{[−β,0]} |h|² ≤ m_h⁴/N_h²` for `h = h_{ω,±}`. -/
theorem gauss_est {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) {ω : ℝ} (hω : |ω| ≤ 1) (pm : Bool) :
    0 < mf β (hOm β s ω pm) ∧
      Real.exp (-β - 2 * β ^ 2 / s ^ 2) * minSqOn β (hOm β s ω pm) ≤
        mf β (hOm β s ω pm) ^ 4 / Nf β (hOm β s ω pm) ^ 2 := by
  set h := hOm β s ω pm
  set G := Gc β s
  have hG := Gc_pos hβ hs
  set B := G * Real.exp (-2 * β ^ 2 / s ^ 2)
  have hB : 0 < B := by positivity
  set A := minSqOn β h * Real.exp (-β / 2)
  have hne : (Set.Icc (-β) β).Nonempty := ⟨0, by constructor <;> linarith⟩
  -- lower bounds on `m_h`
  have hmB : Real.sqrt B ≤ mf β h := by
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    show Real.sqrt B ≤ ‖fTilde (hOm β s ω pm) x‖
    rw [fTilde_hOm, ← Real.sqrt_sq (norm_nonneg (kOm β s ω pm x))]
    exact Real.sqrt_le_sqrt (kOm_sq_ge hβ hs hω (abs_le.mpr hx) pm)
  have hmA : Real.sqrt A ≤ mf β h := by
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    show Real.sqrt A ≤ ‖fTilde (hOm β s ω pm) x‖
    rw [fTilde_hOm, ← Real.sqrt_sq (norm_nonneg (kOm β s ω pm x))]
    refine Real.sqrt_le_sqrt ?_
    have hy : -|x| ∈ Set.Icc (-β) 0 := ⟨by linarith [abs_le.mpr hx], by linarith [abs_nonneg x]⟩
    have h1 := minSqOn_le β h hy
    rw [hOm_norm_square] at h1
    have hk : ‖kOm β s ω pm (-|x|)‖ = ‖kOm β s ω pm x‖ := by
      rcases abs_choice x with h' | h' <;> rw [h']
      · exact kOm_norm_neg β s ω x pm
      · rw [neg_neg]
    rw [hk] at h1
    have he : Real.exp (-(-|x|) / 2) ≤ Real.exp (β / 2) :=
      Real.exp_le_exp.mpr (by linarith [abs_le.mpr hx])
    have : minSqOn β h ≤ Real.exp (β / 2) * ‖kOm β s ω pm x‖ ^ 2 :=
      h1.trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))
    calc A = minSqOn β h * Real.exp (-β / 2) := rfl
      _ ≤ Real.exp (β / 2) * ‖kOm β s ω pm x‖ ^ 2 * Real.exp (-β / 2) :=
          mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = ‖kOm β s ω pm x‖ ^ 2 := by
          rw [mul_comm, ← mul_assoc, ← Real.exp_add]; simp [show -β / 2 + β / 2 = 0 by ring]
  have hm0 : 0 < mf β h := (Real.sqrt_pos.mpr hB).trans_le hmB
  -- upper and lower bounds on `N_h`
  have hbdd : ∀ x ∈ Set.Icc (-β) β, ‖h x‖ ^ 2 ≤ Real.exp (β / 2) * G := by
    intro x hx
    rw [hOm_norm_square]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [hx.1])) (kOm_sq_le hβ hs ω x pm)
      (sq_nonneg _) (Real.exp_pos _).le
  have hNle : Nf β h ≤ Real.sqrt (Real.exp (β / 2) * G) := by
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    show ‖h x‖ ≤ _
    rw [← Real.sqrt_sq (norm_nonneg (h x))]
    exact Real.sqrt_le_sqrt (hbdd x hx)
  have h0 : (0 : ℝ) ∈ Set.Icc (-β) β := ⟨by linarith, hβ.le⟩
  have hNge : ‖h 0‖ ≤ Nf β h := by
    refine le_csSup ⟨Real.sqrt (Real.exp (β / 2) * G), ?_⟩ ⟨0, h0, rfl⟩
    rintro _ ⟨x, hx, rfl⟩
    show ‖h x‖ ≤ _
    rw [← Real.sqrt_sq (norm_nonneg (h x))]
    exact Real.sqrt_le_sqrt (hbdd x hx)
  have hh0 : 0 < ‖h 0‖ := by
    have := kOm_sq_ge hβ hs hω (x := 0) (by simp [hβ.le]) pm
    have h2 : 0 < ‖h 0‖ ^ 2 := by
      rw [hOm_norm_square]; exact mul_pos (Real.exp_pos _) (lt_of_lt_of_le hB this)
    by_contra hc
    have e : ‖h 0‖ = 0 := le_antisymm (not_lt.mp hc) (norm_nonneg _)
    rw [e] at h2; simp at h2
  have hN0 : 0 < Nf β h := hh0.trans_le hNge
  have hN2 : Nf β h ^ 2 ≤ Real.exp (β / 2) * G := by
    calc Nf β h ^ 2 ≤ Real.sqrt (Real.exp (β / 2) * G) ^ 2 :=
          pow_le_pow_left₀ hN0.le hNle 2
      _ = _ := Real.sq_sqrt (by positivity)
  have hA0 : 0 ≤ A := mul_nonneg (minSqOn_nonneg β h) (Real.exp_pos _).le
  have hm2A : A ≤ mf β h ^ 2 := by
    calc A = Real.sqrt A ^ 2 := (Real.sq_sqrt hA0).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hmA 2
  have hm2B : B ≤ mf β h ^ 2 := by
    calc B = Real.sqrt B ^ 2 := (Real.sq_sqrt hB.le).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hmB 2
  refine ⟨hm0, ?_⟩
  have hAB : A * B ≤ mf β h ^ 4 := by
    calc A * B ≤ mf β h ^ 2 * mf β h ^ 2 := mul_le_mul hm2A hm2B hB.le (sq_nonneg _)
      _ = _ := by ring
  have key : Real.exp (-β - 2 * β ^ 2 / s ^ 2) * minSqOn β h = A * B / (Real.exp (β / 2) * G) := by
    rw [eq_div_iff (by positivity)]
    have he : Real.exp (-β - 2 * β ^ 2 / s ^ 2) * Real.exp (β / 2) =
        Real.exp (-β / 2) * Real.exp (-2 * β ^ 2 / s ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    simp only [A, B]
    linear_combination minSqOn β h * G * he
  rw [key]
  calc A * B / (Real.exp (β / 2) * G) ≤ A * B / Nf β h ^ 2 :=
        div_le_div_of_nonneg_left (mul_nonneg hA0 hB.le) (by positivity) hN2
    _ ≤ _ := div_le_div_of_nonneg_right hAB (by positivity)

/-! ### Invariance of `P_n` and `P_n^⊥` (Corollary 5) -/

theorem tensorPow_one : tensorPow n (1 : Matrix Bool Bool ℂ) = 1 := by
  ext x y
  simp only [tensorPow, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨k, hk⟩ : ∃ k, x k ≠ y k := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

theorem swapOp_apply (i j : Fin n) (x y : Fin n → Bool) :
    swapOp i j x y = if ∀ k, x k = y (Equiv.swap i j k) then 1 else 0 := by
  unfold swapOp permU
  rw [Matrix.of_apply]
  by_cases h : ∀ k, x k = y (Equiv.swap i j k)
  · rw [if_pos h, if_pos]; simpa [Equiv.swap_inv] using h
  · rw [if_neg h, if_neg]; simpa [Equiv.swap_inv] using h

theorem swapOp_conjTranspose (i j : Fin n) : (swapOp i j)ᴴ = swapOp i j := by
  ext x y
  rw [conjTranspose_apply, swapOp_apply, swapOp_apply]
  have : (∀ k, y k = x (Equiv.swap i j k)) ↔ (∀ k, x k = y (Equiv.swap i j k)) := by
    constructor
    · intro h k; rw [h (Equiv.swap i j k), Equiv.swap_apply_self]
    · intro h k; rw [h (Equiv.swap i j k), Equiv.swap_apply_self]
  by_cases h : ∀ k, x k = y (Equiv.swap i j k)
  · rw [if_pos (this.mpr h), if_pos h]; simp
  · rw [if_neg (fun h' => h (this.mp h')), if_neg h]; simp

theorem swapOp_mul_self (i j : Fin n) : swapOp i j * swapOp i j = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (fun k => y (Equiv.swap i j k))]
  · rw [swapOp_apply, swapOp_apply]
    simp only [Equiv.swap_apply_self, implies_true, if_true, mul_one]
    by_cases h : x = y
    · subst h; simp
    · rw [if_neg h, if_neg]
      intro h'; exact h (funext h')
  · intro z _ hz
    rw [swapOp_apply i j z y, if_neg, mul_zero]
    intro h; exact hz (funext h)
  · intro h; exact absurd (Finset.mem_univ _) h

theorem Delta_one_swap (i j : Fin n) (X : Op n) :
    Delta (1 : Matrix Bool Bool ℂ) (Equiv.swap i j) X = swapOp i j * X * swapOp i j := by
  simp only [Delta, conjMap, LinearMap.coe_mk, AddHom.coe_mk, tensorPow_one, Matrix.one_mul]
  rw [← swapOp, swapOp_conjTranspose]

/-- `X ↦ S X S` fixes exactly the observables commuting with the swap `S`. -/
theorem comm_swap_iff (i j : Fin n) (X : Op n) :
    X * swapOp i j = swapOp i j * X ↔ swapOp i j * X * swapOp i j = X := by
  constructor
  · intro h; rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, swapOp_mul_self, Matrix.one_mul]
  · intro h
    calc X * swapOp i j = swapOp i j * X * swapOp i j * swapOp i j := by rw [h]
      _ = swapOp i j * X := by rw [Matrix.mul_assoc, swapOp_mul_self, Matrix.mul_one]

/-- A superoperator commuting with every `∆_{1,(ij)}` preserves `P_n`. -/
theorem preserves_Pn (L : Module.End ℂ (Op n))
    (hL : ∀ i j : Fin n, L ∘ₗ Delta (1 : Matrix Bool Bool ℂ) (Equiv.swap i j) =
      Delta (1 : Matrix Bool Bool ℂ) (Equiv.swap i j) ∘ₗ L) :
    ∀ X ∈ Pn n, L X ∈ Pn n := by
  intro X hX i j hij
  have h1 := (comm_swap_iff i j X).mp (hX i j hij)
  have h2 := congrArg (fun T => T X) (hL i j)
  simp only [LinearMap.comp_apply, Delta_one_swap, h1] at h2
  exact (comm_swap_iff i j (L X)).mpr h2.symm

/-- `Tr(Y† L[X]) = Tr((L†[Y])† X)`. -/
theorem trace_hsAdjoint (L : Module.End ℂ (Op n)) (X Y : Op n) :
    trace (Yᴴ * L X) = trace ((hsAdjoint L Y)ᴴ * X) := by
  have hX : X = ∑ a, ∑ b, X a b • Matrix.single a b (1 : ℂ) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
  have hl : trace (Yᴴ * L X) = ∑ a, ∑ b, X a b * trace (Yᴴ * L (Matrix.single a b 1)) := by
    conv_lhs => rw [hX]
    simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.mul_smul, trace_sum, trace_smul,
      smul_eq_mul]
  have hct : ∀ A B : Op n, trace (Aᴴ * B) = ∑ c, ∑ b, star (A b c) * B b c := by
    intro A B; simp [Matrix.trace, Matrix.mul_apply]
  have hst : ∀ A : Op n, star (trace (Aᴴ * Y)) = trace (Yᴴ * A) := by
    intro A; rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  have hr : trace ((hsAdjoint L Y)ᴴ * X) =
      ∑ c, ∑ b, trace (Yᴴ * L (Matrix.single b c 1)) * X b c := by
    rw [hct]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← hst]
    rfl
  rw [hl, hr, Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => mul_comm _ _

/-! ### `P_n ⊆ comm({H_n})` -/

theorem pauliAt_apply (i : Fin n) (a : Fin 3) (x y : Fin n → Bool) :
    pauliAt i a x y = if ∀ k, k ≠ i → x k = y k then pauli a (x i) (y i) else 0 := rfl

theorem pauliAt_mul_ne {i j : Fin n} (hij : i ≠ j) (a b : Fin 3) (x y : Fin n → Bool) :
    (pauliAt i a * pauliAt j b) x y =
      if ∀ k, k ≠ i → k ≠ j → x k = y k then pauli a (x i) (y i) * pauli b (x j) (y j) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update x i (y i))]
  · rw [pauliAt_apply, pauliAt_apply, if_pos (fun k hk => by rw [Function.update_of_ne hk]),
      Function.update_self, Function.update_of_ne hij.symm]
    by_cases hC : ∀ k, k ≠ i → k ≠ j → x k = y k
    · rw [if_pos hC, if_pos]
      intro k hk
      by_cases hki : k = i
      · subst hki; simp
      · rw [Function.update_of_ne hki]; exact hC k hki hk
    · rw [if_neg hC, if_neg, mul_zero]
      intro h; apply hC; intro k hki hkj
      have := h k hkj
      rwa [Function.update_of_ne hki] at this
  · intro z _ hz
    rw [pauliAt_apply, pauliAt_apply]
    by_cases h1 : ∀ k, k ≠ i → x k = z k
    · by_cases h2 : ∀ k, k ≠ j → z k = y k
      · exfalso; apply hz; funext k
        by_cases hki : k = i
        · subst hki; simp [h2 k hij]
        · rw [Function.update_of_ne hki]; exact (h1 k hki).symm
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem pauliAt_mul_self (i : Fin n) (a : Fin 3) : pauliAt i a * pauliAt i a = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsub : ∀ z, z ∉ ({Function.update x i false, Function.update x i true} : Finset _) →
      pauliAt i a x z * pauliAt i a z y = 0 := by
    intro z hz
    rw [pauliAt_apply, if_neg, zero_mul]
    intro h; apply hz
    have : z = Function.update x i (z i) := by
      funext k; by_cases hk : k = i
      · subst hk; simp
      · rw [Function.update_of_ne hk]; exact (h k hk).symm
    cases hzi : z i <;> rw [hzi] at this <;> simp [this]
  rw [← Finset.sum_subset (Finset.subset_univ _) (fun z _ hz => hsub z hz)]
  rw [Finset.sum_pair (by intro h; have := congrFun h i; simp at this)]
  have hx : ∀ b, ∀ k, k ≠ i → x k = Function.update x i b k := fun b k hk => by
    rw [Function.update_of_ne hk]
  rw [pauliAt_apply, pauliAt_apply, pauliAt_apply, pauliAt_apply, if_pos (hx false),
    if_pos (hx true), Function.update_self, Function.update_self]
  have hy : ∀ b, (∀ k, k ≠ i → Function.update x i b k = y k) ↔ (∀ k, k ≠ i → x k = y k) :=
    fun b => forall₂_congr fun k hk => by rw [Function.update_of_ne hk]
  simp only [hy]
  by_cases hC : ∀ k, k ≠ i → x k = y k
  · simp only [if_pos hC]
    have hxy : x = y ↔ x i = y i := by
      constructor
      · rintro rfl; rfl
      · intro h; funext k; by_cases hk : k = i
        · subst hk; exact h
        · exact hC k hk
    by_cases he : x = y
    · rw [if_pos he]; rw [hxy] at he
      rw [← he]
      fin_cases a <;> cases x i <;> simp [pauli]
    · rw [if_neg he]; rw [hxy] at he
      fin_cases a <;> cases hxi : x i <;> cases hyi : y i <;> simp_all [pauli]
  · simp only [if_neg hC]
    rw [if_neg]; · simp
    rintro rfl; exact hC (fun _ _ => rfl)

theorem pauli_sum (a b c d : Bool) :
    ∑ α : Fin 3, pauli α a b * pauli α c d =
      2 * (if a = d ∧ c = b then (1 : ℂ) else 0) - (if a = b ∧ c = d then (1 : ℂ) else 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [Fin.sum_univ_three, pauli] <;> ring_nf

/-- `∑_α σ^(i,α) σ^(j,α) = 2 U_(ij) − I` for `i ≠ j`. -/
theorem pauli_dot_ne {i j : Fin n} (hij : i ≠ j) :
    ∑ α : Fin 3, pauliAt i α * pauliAt j α = (2 : ℂ) • swapOp i j - 1 := by
  ext x y
  rw [Matrix.sum_apply, Matrix.sub_apply, Matrix.smul_apply, swapOp_apply, Matrix.one_apply,
    smul_eq_mul]
  simp only [pauliAt_mul_ne hij]
  by_cases hC : ∀ k, k ≠ i → k ≠ j → x k = y k
  · simp only [if_pos hC]
    rw [pauli_sum]
    have h1 : (∀ k, x k = y (Equiv.swap i j k)) ↔ (x i = y j ∧ x j = y i) := by
      constructor
      · intro h; exact ⟨by simpa using h i, by simpa using h j⟩
      · rintro ⟨h1, h2⟩ k
        by_cases hki : k = i
        · subst hki; simpa using h1
        · by_cases hkj : k = j
          · subst hkj; simpa using h2
          · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]; exact hC k hki hkj
    have h2 : x = y ↔ (x i = y i ∧ x j = y j) := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩; funext k
        by_cases hki : k = i
        · subst hki; exact h1
        · by_cases hkj : k = j
          · subst hkj; exact h2
          · exact hC k hki hkj
    have e1 : (if x i = y j ∧ x j = y i then (1 : ℂ) else 0) =
        if ∀ k, x k = y (Equiv.swap i j k) then 1 else 0 := by
      by_cases h : x i = y j ∧ x j = y i
      · rw [if_pos h, if_pos (h1.mpr h)]
      · rw [if_neg h, if_neg (fun h' => h (h1.mp h'))]
    have e2 : (if x i = y i ∧ x j = y j then (1 : ℂ) else 0) = if x = y then 1 else 0 := by
      by_cases h : x i = y i ∧ x j = y j
      · rw [if_pos h, if_pos (h2.mpr h)]
      · rw [if_neg h, if_neg (fun h' => h (h2.mp h'))]
    rw [e1, e2]
  · simp only [if_neg hC, Finset.sum_const_zero]
    obtain ⟨k, hki, hkj, hk⟩ : ∃ k, k ≠ i ∧ k ≠ j ∧ x k ≠ y k := by
      by_contra hc; push Not at hc; exact hC fun k h1 h2 => hc k h1 h2
    rw [if_neg (fun h => hk (by simpa [Equiv.swap_apply_of_ne_of_ne hki hkj] using h k)),
      if_neg (fun h => hk (by rw [h]))]
    ring

theorem swapOp_comm (i j : Fin n) : swapOp i j = swapOp j i := by
  unfold swapOp; rw [Equiv.swap_comm]

theorem Pn_commH (n : ℕ) : Pn n ⊆ commH n := by
  intro X hX
  have hM : ∀ i j : Fin n, Commute X (∑ α : Fin 3, pauliAt i α * pauliAt j α) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · rw [pauli_dot_ne h.ne]
      have hc : Commute X (swapOp i j) := hX i j h
      exact (hc.smul_right _).sub_right (Commute.one_right X)
    · simp only [pauliAt_mul_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      exact (Commute.one_right X).smul_right _
    · rw [pauli_dot_ne h.ne', swapOp_comm]
      have hc : Commute X (swapOp j i) := hX j i h
      exact (hc.smul_right _).sub_right (Commute.one_right X)
  have hS : ∑ α : Fin 3, Stot n α * Stot n α =
      (1 / 4 : ℂ) • ∑ i : Fin n, ∑ j : Fin n, ∑ α : Fin 3, pauliAt i α * pauliAt j α := by
    simp only [Stot, smul_mul_smul_comm, Finset.sum_mul_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    norm_num
  have hc : Commute X (∑ α : Fin 3, Stot n α * Stot n α) := by
    rw [hS]
    exact (Commute.sum_right _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => hM i j).smul_right _
  show X * Hn n = Hn n * X
  exact (hc.smul_right (-(n : ℂ)⁻¹)).eq

theorem LF_covariant_swap (f : ℝ → ℂ) (hf : KMSRel f) {β : ℝ} (hβ : 0 < β) {s : ℝ} (hs : 0 < s)
    (hn : 2 ≤ n) (i j : Fin n) :
    LF β s f n ∘ₗ Delta (1 : Matrix Bool Bool ℂ) (Equiv.swap i j) =
        Delta (1 : Matrix Bool Bool ℂ) (Equiv.swap i j) ∘ₗ LF β s f n ∧
      hsAdjoint (LF β s f n) ∘ₗ Delta (1 : Matrix Bool Bool ℂ) (Equiv.swap i j) =
        Delta (1 : Matrix Bool Bool ℂ) (Equiv.swap i j) ∘ₗ hsAdjoint (LF β s f n) := by
  have h := (lemma_20_corollary_5 f hf s hs β hβ.le n hn).2.2.2 (LFall β s f n) (by simp) 1
    (Equiv.swap i j)
  rwa [LFall, if_neg hβ.ne'] at h

theorem LF_preserves_Pn (f : ℝ → ℂ) (hf : KMSRel f) {β : ℝ} (hβ : 0 < β) {s : ℝ}
    (hs : 0 < s) (hn : 2 ≤ n) : ∀ X ∈ Pn n, LF β s f n X ∈ Pn n :=
  preserves_Pn _ fun i j => (LF_covariant_swap f hf hβ hs hn i j).1

theorem LF_preserves_Pperp (f : ℝ → ℂ) (hf : KMSRel f) {β : ℝ} (hβ : 0 < β) {s : ℝ}
    (hs : 0 < s) (hn : 2 ≤ n) : ∀ X ∈ hsPerp (Pn n), LF β s f n X ∈ hsPerp (Pn n) := by
  intro X hX Y hY
  rw [trace_hsAdjoint]
  exact hX _ (preserves_Pn _ (fun i j => (LF_covariant_swap f hf hβ hs hn i j).2) Y hY)

/-! ### The sectors as submodules -/

/-- `P_n` as a subspace. -/
def subP (n : ℕ) : Submodule ℂ (Op n) where
  carrier := Pn n
  add_mem' {X Y} hX hY i j hij := by rw [add_mul, mul_add, hX i j hij, hY i j hij]
  zero_mem' i j _ := by simp
  smul_mem' c X hX i j hij := by rw [smul_mul_assoc, mul_smul_comm, hX i j hij]

/-- `R_n` as a subspace. -/
noncomputable def subR (n : ℕ) : Submodule ℂ (Op n) where
  carrier := Rn n
  add_mem' {X Y} hX hY α := by rw [add_mul, mul_add, hX α, hY α]
  zero_mem' α := by simp
  smul_mem' c X hX α := by rw [smul_mul_assoc, mul_smul_comm, hX α]

/-- A Hilbert–Schmidt orthogonal complement as a subspace. -/
def subPerp (V : Set (Op n)) : Submodule ℂ (Op n) where
  carrier := hsPerp V
  add_mem' {X Z} hX hZ Y hY := by rw [Matrix.mul_add, trace_add, hX Y hY, hZ Y hY, add_zero]
  zero_mem' Y _ := by simp
  smul_mem' c X hX Y hY := by rw [Matrix.mul_smul, trace_smul, hX Y hY, smul_zero]

theorem one_mem_Pn : (1 : Op n) ∈ Pn n := fun i j _ => by simp

theorem one_mem_Rn : (1 : Op n) ∈ Rn n := fun α => by simp

theorem Rn_sub_commH : Rn n ⊆ commH n := by
  intro X hX
  show X * Hn n = Hn n * X
  simp only [Hn, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Matrix.mul_assoc, hX α, Matrix.mul_assoc, hX α, Matrix.mul_assoc]

/-! ### From the Metropolis OFT generator to a general filter -/

theorem LF_nonneg (f : ℝ → ℂ) (hf : IsKMSFilter f) {β : ℝ} (hβ : 0 < β) {s : ℝ} (hs : 0 < s)
    (hn : 2 ≤ n) (X : Op n) : 0 ≤ dirichlet β (LF β s f n) X := by
  have h := oft_filter_comparison f hf β hβ s hs n hn X
  exact (mul_nonneg hf.2.2.le h.1).trans h.2

theorem gap_transfer (f : ℝ → ℂ) (hf : IsKMSFilter f) {β : ℝ} (hβ : 0 < β) {s : ℝ}
    (hs : 0 < s) (hn : 2 ≤ n) {V : Set (Op n)} (hne : ∃ X ∈ V, 0 < gibbsVar β X) {g : ℝ}
    (hg : g ≤ sectorGap β (LF β s fM n) V) : cStar f * g ≤ sectorGap β (LF β s f n) V := by
  refine sectorGap_ge hne fun X hX hv => ?_
  have h1 := le_dirichlet_of_sectorGap
    (fun Y _ => (oft_filter_comparison f hf β hβ s hs n hn Y).1) hX hv
  have h2 := (oft_filter_comparison f hf β hβ s hs n hn X).2
  have hc : 0 ≤ cStar f := hf.2.2.le
  calc cStar f * g * gibbsVar β X = cStar f * (g * gibbsVar β X) := by ring
    _ ≤ cStar f * (sectorGap β (LF β s fM n) V * gibbsVar β X) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg hv.le) hc
    _ ≤ cStar f * dirichlet β (LF β s fM n) X := mul_le_mul_of_nonneg_left h1 hc
    _ ≤ _ := h2

theorem one_sub_normalCdf_nonneg (x : ℝ) : 0 ≤ 1 - normalCdf x :=
  sub_nonneg.mpr (ProbabilityTheory.cdf_le_one _ _)

/-! ### Clause (132): the comparison on `P_n` and `R_n` -/

theorem clause_comparison (f : ℝ → ℂ) (hf : IsKMSFilter f) {β : ℝ} (hβ : 0 < β) {s : ℝ}
    (hs : 0 < s) (hn : 2 ≤ n) (V : Submodule ℂ (Op n)) (hVc : (V : Set (Op n)) ⊆ commH n)
    (hone : (1 : Op n) ∈ V) (hinv : ∀ X ∈ V, LF β s fM n X ∈ V) :
    cStar f * (1 - normalCdf (max (s / 2) (β / (2 * s)))) * sectorGap β (LC β f n) V ≤
      sectorGap β (LF β s f n) V := by
  by_cases hne : ∃ X ∈ (V : Set (Op n)), 0 < gibbsVar β X
  swap
  · rw [sectorGap_of_empty _ hne, sectorGap_of_empty _ hne, mul_zero]
  have hcohf : ∀ X : Op n, 0 ≤ dirichlet β (LC β f n) X := coherent_nonneg f hf.1 hβ hn
  have hΦ := one_sub_normalCdf_nonneg (max (s / 2) (β / (2 * s)))
  have hc : 0 ≤ cStar f := hf.2.2.le
  set κ := sectorGap β (LC β f n) V
  by_cases hκ : 0 < κ
  swap
  · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hc hΦ) (not_lt.mp hκ)).trans
      (sectorGap_nonneg fun X _ => LF_nonneg f hf hβ hs hn X)
  have h4 := thm4_gap hβ hs hn V ⊤ κ hinv (Or.inl hone) hne (by simp) hκ
    (fun O hO ω _ pm => by
      have hh := hOm_KMSRel hβ hs hn ω pm
      have hOc : O ∈ commH n := hVc hO
      have hP1 := ((proposition_1 f hf β hβ.le n hn).1 O hOc).2
      have hB : minSqOn β (hOm β s ω pm) * dirichlet β (LDM β n) O ≤
          dirichlet β (LC β (hOm β s ω pm) n) O :=
        coherent_band_comparison _ hh β hβ n hn O hOc
      have hm := minSqOn_nonneg β (hOm β s ω pm)
      by_cases hv : 0 < gibbsVar β O
      · have hk := le_dirichlet_of_sectorGap (fun Y _ => hcohf Y) hO hv
        calc κ * minSqOn β (hOm β s ω pm) * gibbsVar β O
            = minSqOn β (hOm β s ω pm) * (κ * gibbsVar β O) := by ring
          _ ≤ minSqOn β (hOm β s ω pm) * dirichlet β (LC β f n) O :=
              mul_le_mul_of_nonneg_left hk hm
          _ ≤ minSqOn β (hOm β s ω pm) * dirichlet β (LDM β n) O :=
              mul_le_mul_of_nonneg_left hP1 hm
          _ ≤ _ := hB
      · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hκ.le hm) (not_lt.mp hv)).trans
          (coherent_nonneg _ hh hβ hn O))
  have he := (theorem_4 (Hn n) (Hn_isHermitian n) β hβ s hs (paulis n) (paulis_herm n) β hβ.le
    (band_paulis hβ hn)).2.2.2.2.1
  have ht := gap_transfer f hf hβ hs hn hne h4
  calc cStar f * (1 - normalCdf (max (s / 2) (β / (2 * s)))) * κ
      = cStar f * (κ * (1 - normalCdf (max (s / 2) (β / (2 * s))))) := by ring
    _ ≤ cStar f * (κ * ceff β s β ⊤) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hκ.le) hc
    _ ≤ _ := ht

/-! ### Clause (130): `R_n^⊥` -/

theorem clause_Rperp (f : ℝ → ℂ) (hf : IsKMSFilter f) {β : ℝ} (hβ : 0 < β) {s : ℝ}
    (hs : 0 < s) (hn : 2 ≤ n) :
    (4 * cStar f / (n : ℝ)) * (1 - normalCdf (max (s / 2) (β / (2 * s)))) ≤
      sectorGap β (LF β s f n) (hsPerp (Rn n)) := by
  have hinv : ∀ X ∈ subPerp (Rn n), LF β s fM n X ∈ subPerp (Rn n) :=
    (oft_Rn_invariance fM fM_KMSRel β hβ s hs n hn).2
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h4 := thm4_gap hβ hs hn (subPerp (Rn n)) ⊤ (4 / n) hinv (Or.inr (Rperp_kms_one hβ.le hn)) (Rperp_witness hβ.le hn)
    (by simp) (by positivity)
    (fun O hO ω _ pm => by
      have hh := hOm_KMSRel hβ hs hn ω pm
      have h13 := lemma_13 _ hh β hβ.le n hn O
      have h14 := (lemma_14 β hβ.le n hn).2.2.2.2.2.2.2 O hO
      have hm := minSqOn_le β (hOm β s ω pm) (x := 0) ⟨by linarith, le_rfl⟩
      have hm0 := minSqOn_nonneg β (hOm β s ω pm)
      have hv0 := gibbsVar_nonneg β O
      have hv := gibbsVar_le β O
      have hk0 := kmsNormSq_nonneg β O
      calc 4 / (n : ℝ) * minSqOn β (hOm β s ω pm) * gibbsVar β O
          ≤ 4 / (n : ℝ) * ‖hOm β s ω pm 0‖ ^ 2 * kmsNormSq β O :=
            mul_le_mul (mul_le_mul_of_nonneg_left hm (by positivity)) hv hv0 (by positivity)
        _ = (2 * ‖hOm β s ω pm 0‖ ^ 2 / (n : ℝ)) * (2 * kmsNormSq β O) := by ring
        _ ≤ (2 * ‖hOm β s ω pm 0‖ ^ 2 / (n : ℝ)) *
              ∑ α : Fin 3, kmsNormSq β (comm (Stot n α) O) :=
            mul_le_mul_of_nonneg_left h14 (by positivity)
        _ ≤ _ := h13)
  have he := (theorem_4 (Hn n) (Hn_isHermitian n) β hβ s hs (paulis n) (paulis_herm n) β hβ.le
    (band_paulis hβ hn)).2.2.2.2.1
  have ht := gap_transfer f hf hβ hs hn (Rperp_witness hβ.le hn) h4
  have hc : 0 ≤ cStar f := hf.2.2.le
  calc (4 * cStar f / (n : ℝ)) * (1 - normalCdf (max (s / 2) (β / (2 * s))))
      = cStar f * (4 / n * (1 - normalCdf (max (s / 2) (β / (2 * s))))) := by ring
    _ ≤ cStar f * (4 / n * ceff β s β ⊤) := by gcongr
    _ ≤ _ := ht

/-! ### Clause (131): `P_n^⊥` (uses the Theorem 2 child) -/

theorem clause_Pperp (f : ℝ → ℂ) (hf : IsKMSFilter f) {β : ℝ} (hβ : 0 < β) {s : ℝ}
    (hs : 0 < s) (hn : 2 ≤ n) :
    (cStar f * β / (54 * s * Real.sqrt (2 * Real.pi))) *
        Real.exp (-β - 2 * β ^ 2 / s ^ 2 - (β + s ^ 2 / 2) ^ 2 / (2 * s ^ 2)) ≤
      sectorGap β (LF β s f n) (hsPerp (Pn n)) := by
  have hinv : ∀ X ∈ subPerp (Pn n), LF β s fM n X ∈ subPerp (Pn n) :=
    LF_preserves_Pperp fM fM_KMSRel hβ hs hn
  have hone : ∀ X ∈ subPerp (Pn n), kmsInner β 1 X = 0 := fun X hX =>
    ((lemma_3 β hβ.le n hn).2.2.2.1 X).mpr hX 1 one_mem_Pn
  set κ := Real.exp (-β - 2 * β ^ 2 / s ^ 2) / 54
  have h4 := thm4_gap hβ hs hn (subPerp (Pn n)) (ENNReal.ofReal 1) κ hinv (Or.inr hone)
    (Pperp_witness hβ.le hn) (by simp) (by positivity)
    (fun O hO ω hω pm => by
      have hω1 : |ω| ≤ 1 := (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hω
      have hh := hOm_KMSRel hβ hs hn ω pm
      have hg := gauss_est hβ hs hω1 pm
      have hP := coherent_Pn_perp_bound _ hh β hβ.le hg.1 n hn O hO
      have hm0 := minSqOn_nonneg β (hOm β s ω pm)
      have hv := gibbsVar_le β O
      have hk0 := kmsNormSq_nonneg β O
      calc κ * minSqOn β (hOm β s ω pm) * gibbsVar β O
          ≤ κ * minSqOn β (hOm β s ω pm) * kmsNormSq β O := by gcongr
        _ = (Real.exp (-β - 2 * β ^ 2 / s ^ 2) * minSqOn β (hOm β s ω pm)) / 54 *
              kmsNormSq β O := by ring
        _ ≤ (mf β (hOm β s ω pm) ^ 4 / Nf β (hOm β s ω pm) ^ 2) / 54 * kmsNormSq β O := by
            gcongr; exact hg.2
        _ = mf β (hOm β s ω pm) ^ 4 / (54 * Nf β (hOm β s ω pm) ^ 2) * kmsNormSq β O := by
            rw [div_div, mul_comm (Nf β _ ^ 2)]
        _ ≤ _ := hP)
  have hfb := (theorem_4 (Hn n) (Hn_isHermitian n) β hβ s hs (paulis n) (paulis_herm n) β hβ.le
    (band_paulis hβ hn)).2.2.2.2.2 1 one_pos
  have ht := gap_transfer f hf hβ hs hn (Pperp_witness hβ.le hn) h4
  have hc : 0 ≤ cStar f := hf.2.2.le
  have hmax : max β (β * 1) = β := by simp
  rw [hmax] at hfb
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  calc (cStar f * β / (54 * s * Real.sqrt (2 * Real.pi))) *
        Real.exp (-β - 2 * β ^ 2 / s ^ 2 - (β + s ^ 2 / 2) ^ 2 / (2 * s ^ 2))
      = cStar f * (κ * (1 * β / (s * Real.sqrt (2 * Real.pi)) *
          Real.exp (-(β + s ^ 2 / 2) ^ 2 / (2 * s ^ 2)))) := by
        rw [sub_eq_add_neg _ ((β + s ^ 2 / 2) ^ 2 / (2 * s ^ 2)), Real.exp_add, ← neg_div]
        simp only [κ]
        field_simp
    _ ≤ cStar f * (κ * ceff β s β (ENNReal.ofReal 1)) := by gcongr
    _ ≤ _ := ht

end Cor6Aux

open MFHeisGibbs Cor6Aux

theorem solution (f : ℝ → ℂ) (hf : IsKMSFilter f) (β : ℝ) (hβ : 0 < β) (s : ℝ) (hs : 0 < s)
    (n : ℕ) (hn : 2 ≤ n) :
    (4 * cStar f / (n : ℝ)) * (1 - normalCdf (max (s / 2) (β / (2 * s)))) ≤
      sectorGap β (LF β s f n) (hsPerp (Rn n)) ∧
    (cStar f * β / (54 * s * Real.sqrt (2 * Real.pi))) *
        Real.exp (-β - 2 * β ^ 2 / s ^ 2 - (β + s ^ 2 / 2) ^ 2 / (2 * s ^ 2)) ≤
      sectorGap β (LF β s f n) (hsPerp (Pn n)) ∧
    (∀ V ∈ ({Pn n, Rn n} : Set (Set (Op n))),
      cStar f * (1 - normalCdf (max (s / 2) (β / (2 * s)))) * sectorGap β (LC β f n) V ≤
        sectorGap β (LF β s f n) V) := by
  refine ⟨clause_Rperp f hf hβ hs hn, clause_Pperp f hf hβ hs hn, ?_⟩
  intro V hV
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hV
  rcases hV with rfl | rfl
  · exact clause_comparison f hf hβ hs hn (subP n) (Pn_commH n) one_mem_Pn
      (LF_preserves_Pn fM fM_KMSRel hβ hs hn)
  · exact clause_comparison f hf hβ hs hn (subR n) Rn_sub_commH one_mem_Rn
      (oft_Rn_invariance fM fM_KMSRel β hβ s hs n hn).1