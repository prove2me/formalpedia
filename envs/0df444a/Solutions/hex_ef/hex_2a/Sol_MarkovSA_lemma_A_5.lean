-- Prove2me | solution 1 for MarkovSA.lemma_A_5
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-18T06:04:03.287741+00:00
-- url     : https://prove2.me/submissions/daba4d52-c00f-43d9-9d52-f4651b812dd8

import Mathlib
import Definitions.hex_75.hex_b7.Def_mm_mixing
import Definitions.hex_19.hex_3f.Def_MarkovSA_Fbar
import Definitions.hex_e2.hex_14.Def_MarkovSA_saIter
import Definitions.hex_d0.hex_36.Def_MarkovSA_sigmaF
import Definitions.hex_bc.hex_f9.Def_MarkovSA_IsMarkovWrt
import Definitions.hex_54.hex_d1.Def_MarkovSA_Assumption21
import Definitions.hex_e2.hex_95.Def_MarkovSA_Assumption22
import Definitions.hex_21.hex_7c.Def_MarkovSA_Assumption23
import Definitions.hex_a3.hex_d2.Def_MarkovSA_Assumption24
import Definitions.hex_b9.hex_07.Def_MarkovSA_IsSAInstance
import Definitions.hex_a8.hex_7b.Def_MarkovSA_IsNormFun
import Definitions.hex_55.hex_27.Def_MarkovSA_IsSmoothNorm
import Definitions.hex_21.hex_fb.Def_MarkovSA_IsSmoothingData
import Definitions.hex_3f.hex_b2.Def_MarkovSA_phi1
import Definitions.hex_7a.hex_de.Def_MarkovSA_phi2
import Definitions.hex_ff.hex_78.Def_MarkovSA_phi3
import Definitions.hex_b6.hex_06.Def_MarkovSA_Aconst
import Definitions.hex_31.hex_e2.Def_MarkovSA_Bconst
import Definitions.hex_32.hex_cb.Def_MarkovSA_c1
import Definitions.hex_f8.hex_b5.Def_MarkovSA_c2
import Definitions.hex_8b.hex_30.Def_MarkovSA_stepMix
import Definitions.hex_19.hex_0d.Def_MarkovSA_winSum
import Definitions.hex_d0.hex_c7.Def_MarkovSA_Kidx
import Definitions.hex_5d.hex_b1.Def_MarkovSA_ConditionA1
import Definitions.hex_8a.hex_c5.Def_MarkovSA_polyStep
import Definitions.hex_2f.hex_77.Def_MarkovSA_Admissible
import Definitions.hex_86.hex_66.Def_MarkovSA_moreauM
import Definitions.hex_d6.hex_53.Def_MarkovSA_T4
open MeasureTheory

namespace Papers.arxiv_2102_01567

private theorem seminorm_continuous_of_finiteDimensional {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul 𝕜 E] [T2Space E] [FiniteDimensional 𝕜 E] (p : Seminorm 𝕜 E) : Continuous p := by
  let b := Module.finBasis 𝕜 E
  have hle (x : E) : p x ≤ (∑ i, p (b i)) * ‖b.equivFun x‖ :=
    calc p x = p (∑ i, b.equivFun x i • b i) := by rw [b.sum_equivFun]
      _ ≤ ∑ i, p (b.equivFun x i • b i) :=
        Finset.le_sum_of_subadditive p (map_zero p).le (map_add_le_add p) _ _
      _ = ∑ i, ‖b.equivFun x i‖ * p (b i) := by simp only [map_smul_eq_mul]
      _ ≤ ∑ i, ‖b.equivFun x‖ * p (b i) := by
        gcongr with i
        exact norm_le_pi_norm (b.equivFun x) i
      _ = (∑ i, p (b i)) * ‖b.equivFun x‖ := by
        rw [← Finset.mul_sum, mul_comm]
  refine Seminorm.continuous_of_continuousAt_zero ?_
  rw [ContinuousAt, map_zero]
  refine squeeze_zero (fun x => apply_nonneg p x) hle ?_
  have hc : Continuous fun x => (∑ i, p (b i)) * ‖b.equivFun x‖ :=
    continuous_const.mul (continuous_norm.comp (continuous_equivFun_basis b))
  simpa using hc.tendsto 0

open Filter Set
open scoped InnerProductSpace Topology
private abbrev Euc (ι : Type*) := EuclideanSpace ℝ ι
private noncomputable abbrev halfSq {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : Seminorm ℝ E) (z : E) : ℝ :=
  (1 / 2 : ℝ) * (p z) ^ 2
private lemma cont_sn {ι : Type*} [Finite ι] (p : Seminorm ℝ (Euc ι)) : Continuous p :=
  let _ := Fintype.ofFinite ι; seminorm_continuous_of_finiteDimensional p
section SeminormsInit
variable (ι : Type*) [Fintype ι]
/-- Canonical Euclidean (`ℓ_2`) seminorm on `EuclideanSpace ℝ ι`. -/
noncomputable def l2Seminorm : Seminorm ℝ (EuclideanSpace ℝ ι) := normSeminorm ℝ _
/-- Evaluation of `l2Seminorm` as the Euclidean norm. -/
@[simp] theorem l2Seminorm_apply (x : EuclideanSpace ℝ ι) : l2Seminorm ι x = ‖x‖ := rfl
/-- Canonical supremum (`ℓ_∞`) seminorm on `EuclideanSpace ℝ ι`. -/
noncomputable def linftySeminorm : Seminorm ℝ (EuclideanSpace ℝ ι) := (normSeminorm ℝ (ι → ℝ)).comp
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap
/-- Evaluation of `linftySeminorm` as the supremum norm on `WithLp.ofLp x`. -/
@[simp] theorem linftySeminorm_apply (x : EuclideanSpace ℝ ι) : linftySeminorm ι x = ‖WithLp.ofLp
    x‖ := rfl
/-- Canonical `ℓ_p` seminorm (`1 ≤ p`) on `EuclideanSpace ℝ ι` transported from `PiLp`. -/
noncomputable def lpSeminorm (p : ℝ) (hp : 1 ≤ p) : Seminorm ℝ (EuclideanSpace ℝ ι) :=
  let _inst : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  (normSeminorm ℝ (PiLp (ENNReal.ofReal p) (fun _ : ι ↦ ℝ))).comp
    ((WithLp.linearEquiv (ENNReal.ofReal p) ℝ (ι → ℝ)).symm.toLinearMap.comp
      (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap)
/-- Evaluation of `lpSeminorm` as `(∑ i, |x_i|^p)^(1/p)`. -/
@[simp] theorem lpSeminorm_apply (p : ℝ) (hp : 1 ≤ p) (x : EuclideanSpace ℝ ι) : lpSeminorm ι p hp
    x = (∑ i, |x.ofLp i| ^ p) ^ (1 / p) := by
  let _inst : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩; have hp0 : 0 < p :=
    (by linarith); have hto := ENNReal.toReal_ofReal hp0.le; change ‖(WithLp.toLp (ENNReal.ofReal
    p) x.ofLp : PiLp (ENNReal.ofReal p) (fun _ : ι ↦ ℝ))‖ = _; rw [PiLp.norm_eq_sum
    (by rw [hto]; exact hp0), hto]; rfl
end SeminormsInit
section SeminormsSmooth
variable {ι : Type*} [Fintype ι]
/-- Definiteness of `l2Seminorm`. -/
theorem eq_zero_of_l2Seminorm_eq_zero {x : EuclideanSpace ℝ ι} (hx : l2Seminorm ι x = 0) : x = 0 :=
    norm_eq_zero.mp hx
/-- Definiteness of `linftySeminorm`. -/
theorem eq_zero_of_linftySeminorm_eq_zero {x : EuclideanSpace ℝ ι} (hx : linftySeminorm ι x = 0) :
    x = 0 := (WithLp.ofLp_injective 2) (norm_eq_zero.mp hx)
/-- Coordinate magnitude bound under `linftySeminorm`. -/
theorem abs_ofLp_le_linftySeminorm (x : EuclideanSpace ℝ ι) (i : ι) : |x.ofLp i| ≤ linftySeminorm ι
    x := norm_le_pi_norm x.ofLp i
/-- Pointwise characterization of upper bounds on `linftySeminorm`. -/
theorem linftySeminorm_le_iff {x : EuclideanSpace ℝ ι} {r : ℝ} (hr : 0 ≤ r) : linftySeminorm ι x ≤
    r ↔ ∀ i, |x.ofLp i| ≤ r := pi_norm_le_iff_of_nonneg hr
/-- Definiteness of `lpSeminorm` for `1 ≤ p`. -/
theorem eq_zero_of_lpSeminorm_eq_zero {p : ℝ} (hp : 1 ≤ p) {x : EuclideanSpace ℝ ι} (hx :
    lpSeminorm ι p hp x = 0) : x = 0 := by
  let _inst : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩; change ‖(WithLp.toLp
    (ENNReal.ofReal p) x.ofLp : PiLp (ENNReal.ofReal p) (fun _ : ι ↦ ℝ))‖ = 0 at hx; exact
    (WithLp.ofLp_injective 2) ((WithLp.toLp_eq_zero _).mp (norm_eq_zero.mp hx))
/-- Upper comparison `(card ι)^(-1/p) * ‖x‖_p ≤ ‖x‖_∞` on nonempty finite index sets. -/
theorem rpow_neg_inv_card_mul_lpSeminorm_le_linftySeminorm [Nonempty ι] {p : ℝ} (hp : 1 ≤ p) (x :
    EuclideanSpace ℝ ι) : (Fintype.card ι : ℝ) ^ (-(1 / p)) * lpSeminorm ι p hp x ≤ linftySeminorm
    ι x := by
  have hp0 : 0 < p := (by linarith); set d := (Fintype.card ι : ℝ); set m := linftySeminorm ι x;
    have hd : 0 < d := Nat.cast_pos.mpr Fintype.card_pos; have hm : 0 ≤ m := apply_nonneg _ x; have
    hsum : ∑ i, |x.ofLp i| ^ p ≤ d * m ^ p := (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow
    (abs_nonneg _) (abs_ofLp_le_linftySeminorm x i) hp0.le).trans_eq
    (by simp [d, m, Finset.sum_const, nsmul_eq_mul]); have hlp : lpSeminorm ι p hp x ≤ d ^ (1 / p)
    * m := (by
    rw [lpSeminorm_apply]; refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (abs_nonneg _) _) hsum (by positivity)).trans_eq ?_; rw [Real.mul_rpow
      hd.le (Real.rpow_nonneg hm _), ← Real.rpow_mul hm, mul_one_div_cancel hp0.ne',
      Real.rpow_one]); exact (mul_le_mul_of_nonneg_left hlp (by positivity)).trans_eq
    (by rw [← mul_assoc, ← Real.rpow_add hd, neg_add_cancel, Real.rpow_zero, one_mul])
/-- Lower comparison `‖x‖_∞ ≤ ‖x‖_p` for `1 ≤ p`. -/
theorem linftySeminorm_le_lpSeminorm {p : ℝ} (hp : 1 ≤ p) (x : EuclideanSpace ℝ ι) : linftySeminorm
    ι x ≤ lpSeminorm ι p hp x := by
  have hp0 : 0 < p := (by linarith); rw [linftySeminorm_le_iff (apply_nonneg _ x)]; intro i; rw
    [lpSeminorm_apply]; refine (?_ : |x.ofLp i| = (|x.ofLp i| ^ p) ^ (1 / p)).trans_le
    (Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) (Finset.single_le_sum (fun _ _ ↦
    Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ i)) (by positivity))
  rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
private lemma exists_pos_le_seminorm (p : Seminorm ℝ (Euc ι)) (hp : ∀ x, p x = 0 → x = 0) : ∃ c >
    0, ∀ x, c * ‖x‖ ≤ p x := by
  classical
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι; obtain ⟨u, hu_m, hu_min⟩ := (isCompact_sphere (0 : Euc ι) 1).exists_isMinOn
      ⟨EuclideanSpace.single i₀ 1, by simp⟩ (cont_sn p).continuousOn; have hu1 : ‖u‖ = 1 :=
      (by simpa using hu_m); refine ⟨p u, lt_of_le_of_ne (apply_nonneg p u) fun h ↦
      by simp [hp u h.symm] at hu1, fun x ↦ ?_⟩
    by_cases hx : x = 0; · simp [hx]
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx; have hle : p u ≤ p (‖x‖⁻¹ • x) := hu_min
      (by simp [norm_smul, inv_mul_cancel₀ hxn.ne']); rw [map_smul_eq_mul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hxn)] at hle; exact mul_comm ‖x‖ (p u) ▸ (le_inv_mul_iff₀ hxn).mp hle
  · rw [not_nonempty_iff] at hι; exact ⟨1, zero_lt_one, fun x ↦ by simp [Subsingleton.elim x 0]⟩
/-- Dual norm `‖g‖_s^* = sup_{‖v‖_s ≤ 1} ⟪g, v⟫` associated with a definite seminorm `normS`. -/
noncomputable def dualSeminorm (normS : Seminorm ℝ (EuclideanSpace ℝ ι)) (_hs : ∀ x, normS x = 0 →
    x = 0) (g : EuclideanSpace ℝ ι) : ℝ := sSup {r : ℝ | ∃ v, normS v ≤ 1 ∧ r = ⟪g, v⟫_ℝ}
private lemma bddAbove_dualSet (normS : Seminorm ℝ (Euc ι)) (hs : ∀ x, normS x = 0 → x = 0) (g :
    Euc ι) : BddAbove {r : ℝ | ∃ v, normS v ≤ 1 ∧ r = ⟪g, v⟫_ℝ} := by
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_le_seminorm normS hs; refine ⟨‖g‖ / c, fun _ ⟨v, hv, hr⟩
    ↦ hr ▸ (real_inner_le_norm g v).trans ?_⟩
  have hvn : ‖v‖ ≤ 1 / c := (le_div_iff₀ hc_pos).mpr (by linarith [hc_le v]); exact mul_one_div ‖g‖
    c ▸ (by gcongr)
section DualProps
variable (normS : Seminorm ℝ (EuclideanSpace ℝ ι)) (hs : ∀ x, normS x = 0 → x = 0)
/-- Nonnegativity of `dualSeminorm`. -/
theorem dualSeminorm_nonneg (g : EuclideanSpace ℝ ι) : 0 ≤ dualSeminorm normS hs g := le_csSup
    (bddAbove_dualSet normS hs g) ⟨0, by simp, by simp⟩
/-- Evaluation of `dualSeminorm` at zero. -/
@[simp] theorem dualSeminorm_zero : dualSeminorm normS hs 0 = 0 := le_antisymm (csSup_le ⟨0, 0,
    by simp, by simp⟩ fun _ ⟨_, _, hr⟩ ↦ by simp [hr]) (dualSeminorm_nonneg normS hs 0)
/-- Generalized Cauchy–Schwarz pairing bound `⟪g, x⟫ ≤ ‖g‖_s^* * ‖x‖_s`. -/
theorem inner_le_dualSeminorm_mul (g x : EuclideanSpace ℝ ι) : ⟪g, x⟫_ℝ ≤ dualSeminorm normS hs g *
    normS x := by
  by_cases hx : normS x = 0; · rw [hx, hs x hx, inner_zero_right, mul_zero]
  have hpos : 0 < normS x := lt_of_le_of_ne (apply_nonneg normS x) (Ne.symm hx); have hv : normS
    ((normS x)⁻¹ • x) ≤ 1 := (by
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀
      hpos.ne']); have hsup := le_csSup (bddAbove_dualSet normS hs g) ⟨(normS x)⁻¹ • x, hv, rfl⟩;
    rwa [inner_smul_right, ← div_eq_inv_mul, div_le_iff₀ hpos] at hsup
/-- Two-sided pairing bound `|⟪g, x⟫| ≤ ‖g‖_s^* * ‖x‖_s`. -/
theorem abs_inner_le_dualSeminorm_mul (g x : EuclideanSpace ℝ ι) : |⟪g, x⟫_ℝ| ≤ dualSeminorm normS
    hs g * normS x := by
  refine abs_le.mpr ⟨?_, inner_le_dualSeminorm_mul normS hs g x⟩
  have h := inner_le_dualSeminorm_mul normS hs g (-x); rw [inner_neg_right, map_neg_eq_map] at h;
    linarith
end DualProps
section SmoothDefs
variable (normS : Seminorm ℝ (EuclideanSpace ℝ ι)) (L : ℝ) (h : EuclideanSpace ℝ ι → ℝ)
/-- Convexity, differentiability, and `L`-smoothness of `h` with respect to `normS`. -/
def IsSmoothWrtNorm : Prop := ConvexOn ℝ Set.univ h ∧ Differentiable ℝ h ∧ ∀ x y, h y ≤ h x +
    ⟪gradient h x, y - x⟫_ℝ + (L / 2) * (normS (y - x)) ^ 2
/-- Definitional unfolding equality for `IsSmoothWrtNorm`. -/
theorem isSmoothWrtNorm_def : IsSmoothWrtNorm normS L h = (ConvexOn ℝ Set.univ h ∧ Differentiable ℝ
    h ∧ ∀ x y, h y ≤ h x + ⟪gradient h x, y - x⟫_ℝ + (L / 2) * (normS (y - x)) ^ 2) := rfl
/-- Characterization of `IsSmoothWrtNorm` via convexity, differentiability, and smoothness. -/
@[simp] theorem isSmoothWrtNorm_iff : IsSmoothWrtNorm normS L h ↔ ConvexOn ℝ Set.univ h ∧
    Differentiable ℝ h ∧ ∀ x y, h y ≤ h x + ⟪gradient h x, y - x⟫_ℝ + (L / 2) * (normS (y - x)) ^ 2
    := Iff.rfl
end SmoothDefs
private lemma fderiv_grad (h : Euc ι → ℝ) (x v) : fderiv ℝ h x v = ⟪gradient h x, v⟫_ℝ := by
  rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply]
private lemma hasDerivAt_line_zero {h : Euc ι → ℝ} (hd : Differentiable ℝ h) (x d : Euc ι) :
    HasDerivAt (fun t : ℝ ↦ h (x + t • d)) ⟪gradient h x, d⟫_ℝ 0 := by
  have hp : HasDerivAt (fun t : ℝ ↦ x + t • d) d 0 := (((hasDerivAt_id (0 : ℝ)).smul_const
    d).const_add x).congr_deriv (by simp); have hf : HasFDerivAt h (fderiv ℝ h x) (x + (0 : ℝ) • d)
    := (by simpa using (hd x).hasFDerivAt); exact (hf.comp_hasDerivAt 0 hp).congr_deriv
    (fderiv_grad h x d)
private lemma inner_grad_smul {g : Euc ι → ℝ} {d : Euc ι} {s r : ℝ} (hd : DifferentiableAt ℝ g (s •
    d)) (hg : ∀ t, g (t • d) = (1 / 2) * t ^ 2 * r) : ⟪gradient g (s • d), d⟫_ℝ = s * r := by
  have hp : HasDerivAt (fun t : ℝ ↦ t • d) d s := ((hasDerivAt_id s).smul_const d).congr_deriv
    (one_smul ℝ d); have h1 : HasDerivAt (fun t : ℝ ↦ g (t • d)) ⟪gradient g (s • d), d⟫_ℝ s :=
    (hd.hasFDerivAt.comp_hasDerivAt s hp).congr_deriv (fderiv_grad g (s • d) d); rw [funext hg]
    at h1; exact h1.unique ((((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)).mul_const r).congr_deriv
    (by ring))
private lemma hasGrad_of_bounds {f : Euc ι → ℝ} {x v : Euc ι} {B : ℝ} (hlo : ∀ y, f x + ⟪v, y -
    x⟫_ℝ ≤ f y) (hhi : ∀ y, f y ≤ f x + ⟪v, y - x⟫_ℝ + B * ‖y - x‖ ^ 2) : HasGradientAt f v x := by
  have hB : 0 ≤ max B 0 := le_max_right _ _; have hc : Continuous fun y ↦ max B 0 * ‖y - x‖ :=
    continuous_const.mul (continuous_norm.comp (continuous_id.sub continuous_const)); refine
    hasGradientAt_iff_tendsto.mpr (squeeze_zero (g := fun y ↦ max B 0 * ‖y - x‖)
    (fun _ ↦ by positivity) (fun y ↦ ?_) (by simpa using hc.tendsto x))
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hlo y])]; have hsub : f y - f x - ⟪v, y - x⟫_ℝ
    ≤ max B 0 * ‖y - x‖ ^ 2 :=
    (by linarith [hhi y, mul_le_mul_of_nonneg_right (le_max_left B 0) (sq_nonneg ‖y - x‖)])
  by_cases hyx : ‖y - x‖ = 0; · simp [hyx]
  exact (mul_le_mul_of_nonneg_left hsub (by positivity)).trans_eq (by field_simp)
private lemma convex_tangent {h : Euc ι → ℝ} (hc : ConvexOn ℝ Set.univ h) (hd : Differentiable ℝ h)
    (x z : Euc ι) : h x + ⟪gradient h x, z - x⟫_ℝ ≤ h z := by
  let γ : ℝ → ℝ := fun t ↦ h (x + t • (z - x))
  have hγc : ConvexOn ℝ Set.univ γ := ⟨convex_univ, fun a _ b _ s t hs ht hst ↦ by
    have hpt : x + (s • a + t • b) • (z - x) = s • (x + a • (z - x)) + t • (x + b • (z - x)) :=
      (by rw [show t = 1 - s by linarith]; simp only [smul_eq_mul]; module); change h (x + (s • a +
      t • b) • (z - x)) ≤ _; rw [hpt]; exact hc.2 trivial trivial hs ht hst⟩
  have hslope := hγc.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1) zero_lt_one
    (hasDerivAt_line_zero hd x (z - x)); linarith [show slope γ 0 1 = h z - h x
    by simp [γ, slope_def_field]]
/-- Baillon–Haddad dual-norm Lipschitz continuity of the gradient for `IsSmoothWrtNorm`. -/
theorem dualSeminorm_gradient_sub_le (normS : Seminorm ℝ (EuclideanSpace ℝ ι)) (hs : ∀ x, normS x =
    0 → x = 0) {L : ℝ} (hL : 0 < L) {h : EuclideanSpace ℝ ι → ℝ} (hh : IsSmoothWrtNorm normS L h)
    (x y : EuclideanSpace ℝ ι) : dualSeminorm normS hs (gradient h x - gradient h y) ≤ L * normS (x
    - y) := by
  rcases hh with ⟨hc, hd, hsm⟩; by_cases hxy : normS (x - y) = 0
  · rw [hxy, sub_eq_zero.mp (hs _ hxy), sub_self, dualSeminorm_zero, mul_zero]
  · set t := normS (x - y); have ht : 0 < t := lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm hxy);
      refine csSup_le ⟨0, 0, by simp, by simp⟩ fun _ ⟨v, hv, hr⟩ ↦ hr ▸ ?_
    have hnw : (normS (t • v)) ^ 2 ≤ t ^ 2 := (by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ht]; exact pow_le_pow_left₀
        (by positivity) (mul_le_of_le_one_right ht.le hv) 2); have h1 := convex_tangent hc hd x (y
      + t • v); have h2 := hsm y (y + t • v); have h3 := hsm x y; rw [show (y + t • v) - x = (y -
      x) + t • v by abel, inner_add_right, inner_smul_right] at h1; rw [add_sub_cancel_left,
      inner_smul_right] at h2; rw [map_sub_rev normS y x] at h3; have hmul : t * ⟪gradient h x -
      gradient h y, v⟫_ℝ ≤ t * (L * t) := (by
      rw [inner_sub_left, mul_sub]; linarith [mul_le_mul_of_nonneg_left hnw
        (by positivity : 0 ≤ L / 2), show (L / 2) * t ^ 2 + (L / 2) * t ^ 2 = t * (L * t)
        by ring]); exact le_of_mul_le_mul_left hmul ht
end SeminormsSmooth
private lemma convexOn_half_sq {E : Type*} [AddCommGroup E] [Module ℝ E] (p : Seminorm ℝ E) :
    ConvexOn ℝ Set.univ (halfSq p) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have htri : p (a • x + b • y) ≤ a * p x + b * p y := (map_add_le_add p _ _).trans_eq
    (by simp [map_smul_eq_mul, abs_of_nonneg ha, abs_of_nonneg hb]); have hsq1 := pow_le_pow_left₀
    (apply_nonneg p _) htri 2; have hb_eq : b = 1 - a := (by linarith); have hdiff : a * (p x) ^ 2
    + b * (p y) ^ 2 - (a * p x + b * p y) ^ 2 = a * b * (p x - p y) ^ 2 := (by subst hb_eq; ring);
    simp only [halfSq, smul_eq_mul]; linarith [show 0 ≤ a * b * (p x - p y) ^ 2 by positivity]
section MoreauBasic
variable {ι : Type*} (normC normS : Seminorm ℝ (EuclideanSpace ℝ ι))
/-- Generalized Moreau Envelope `inf_u { (1 / 2) * ‖u‖_c^2 + (1 / (2 * θ)) * ‖x - u‖_s^2 }`. -/
noncomputable def moreauEnvelope (θ : ℝ) (x : EuclideanSpace ℝ ι) : ℝ := sInf ((fun u ↦ (1 / 2 : ℝ)
    * (normC u) ^ 2 + (1 / (2 * θ)) * (normS (x - u)) ^ 2) '' Set.univ)
/-- Nonnegativity of `moreauEnvelope` for `0 ≤ θ`. -/
theorem moreauEnvelope_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (x : EuclideanSpace ℝ ι) : 0 ≤ moreauEnvelope
    normC normS θ x := by
  exact le_csInf ⟨_, 0, trivial, rfl⟩ fun _ ⟨_, _, h⟩ ↦ h ▸ by positivity
/-- Pointwise infimum bound `M(x) ≤ (1 / 2) * ‖u‖_c^2 + (1 / (2 * θ)) * ‖x - u‖_s^2`. -/
theorem moreauEnvelope_le_apply {θ : ℝ} (hθ : 0 ≤ θ) (x u : EuclideanSpace ℝ ι) : moreauEnvelope
    normC normS θ x ≤ (1 / 2 : ℝ) * (normC u) ^ 2 + (1 / (2 * θ)) * (normS (x - u)) ^ 2 := csInf_le
    ⟨0, by rintro _ ⟨v, _, rfl⟩; positivity⟩ ⟨u, trivial, rfl⟩
/-- Evaluation of `moreauEnvelope` at zero. -/
@[simp] theorem moreauEnvelope_zero {θ : ℝ} (hθ : 0 ≤ θ) : moreauEnvelope normC normS θ 0 = 0 :=
    le_antisymm (by simpa using moreauEnvelope_le_apply normC normS hθ 0 0) (moreauEnvelope_nonneg
    normC normS hθ 0)
/-- Global minimizer attainment for `moreauEnvelope` when `0 < θ` and `normC` is definite. -/
theorem exists_moreauEnvelope_minimizer [Finite ι] {θ : ℝ} (hθ : 0 < θ) (hc : ∀ z, normC z = 0 → z
    = 0) (x : EuclideanSpace ℝ ι) : ∃ u : EuclideanSpace ℝ ι, moreauEnvelope normC normS θ x = (1 /
    2 : ℝ) * (normC u) ^ 2 + (1 / (2 * θ)) * (normS (x - u)) ^ 2 ∧ ∀ v, (1 / 2 : ℝ) * (normC u) ^ 2
    + (1 / (2 * θ)) * (normS (x - u)) ^ 2 ≤ (1 / 2 : ℝ) * (normC v) ^ 2 + (1 / (2 * θ)) * (normS (x
    - v)) ^ 2 := by
  let _fintype := Fintype.ofFinite ι; obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_le_seminorm normC hc;
    let ψ : Euc ι → ℝ := fun u ↦ (1 / 2 : ℝ) * (normC u) ^ 2 + (1 / (2 * θ)) * (normS (x - u)) ^ 2;
    have hψ0 : 0 ≤ ψ 0 := (by dsimp [ψ]; positivity); let R := Real.sqrt (2 * ψ 0 + 1) / c; have
    hR0 : 0 ≤ R := div_nonneg (Real.sqrt_nonneg _) hc_pos.le; have hcont : Continuous ψ :=
    (continuous_const.mul ((cont_sn normC).pow 2)).add (continuous_const.mul (((cont_sn normS).comp
    ((continuous_const (y := x)).sub continuous_id)).pow 2)); obtain ⟨u₀, _, hu₀_min⟩ :=
    (isCompact_closedBall (0 : Euc ι) R).exists_isMinOn ⟨0, Metric.mem_closedBall_self hR0⟩
    hcont.continuousOn
  have hmin_all : ∀ v, ψ u₀ ≤ ψ v := fun v ↦ by
    by_cases hv : v ∈ Metric.closedBall (0 : Euc ι) R; · exact hu₀_min hv
    have hcv : Real.sqrt (2 * ψ 0 + 1) < normC v :=
      (by linarith [(div_lt_iff₀ hc_pos).mp (by simpa [Metric.mem_closedBall] using hv), hc_le v]);
      have hsq : 2 * ψ 0 + 1 < (normC v) ^ 2 := (by
      simpa [Real.mul_self_sqrt (by positivity : 0 ≤ 2 * ψ 0 + 1), sq] using mul_self_lt_mul_self
        (Real.sqrt_nonneg _) hcv); refine (hu₀_min (Metric.mem_closedBall_self hR0)).trans ?_
    have hnn : 0 ≤ (1 / (2 * θ)) * (normS (x - v)) ^ 2 := (by positivity); linarith [show ψ v = (1
      / 2 : ℝ) * (normC v) ^ 2 + (1 / (2 * θ)) * (normS (x - v)) ^ 2 from rfl]
  exact ⟨u₀, le_antisymm (moreauEnvelope_le_apply normC normS hθ.le x u₀) (le_csInf ⟨ψ 0, 0,
    trivial, rfl⟩ fun _ ⟨v, _, hv⟩ ↦ hv ▸ hmin_all v), hmin_all⟩
private lemma moreau_smul {θ : ℝ} (hθ : 0 < θ) (a : ℝ) (x : Euc ι) : moreauEnvelope normC normS θ
    (a • x) = a ^ 2 * moreauEnvelope normC normS θ x := by
  by_cases ha : a = 0; · simp [ha, moreauEnvelope_zero normC normS hθ.le]
  have hle : ∀ (b : ℝ), b ≠ 0 → ∀ z, moreauEnvelope normC normS θ (b • z) ≤ b ^ 2 * moreauEnvelope
    normC normS θ z := (by
    intro b hb z; have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb; rw [← div_le_iff₀' hb2]; refine
      le_csInf ⟨_, 0, trivial, rfl⟩ ?_; rintro _ ⟨u, _, rfl⟩; rw [div_le_iff₀' hb2]; refine
      (moreauEnvelope_le_apply normC normS hθ.le _ (b • u)).trans_eq ?_; rw [← smul_sub,
      map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs]; ring_nf; rw [sq_abs]; ring); refine
    le_antisymm (hle a ha x) ?_; have hinv := hle a⁻¹ (inv_ne_zero ha) (a • x)
  rw [inv_smul_smul₀ ha, inv_pow] at hinv; exact (le_inv_mul_iff₀ (sq_pos_of_ne_zero ha)).mp hinv
private lemma le_sqrt_moreau {θ : ℝ} (hθ : 0 < θ) {c : ℝ} (x) (h : ∀ u, c ≤ Real.sqrt ((normC u) ^
    2 + (normS (x - u)) ^ 2 / θ)) : c ≤ Real.sqrt (2 * moreauEnvelope normC normS θ x) := by
  by_cases hc : c ≤ 0; · exact hc.trans (Real.sqrt_nonneg _)
  push Not at hc; refine Real.le_sqrt_of_sq_le ((div_le_iff₀' zero_lt_two).mp ?_)
  refine le_csInf ⟨_, 0, trivial, rfl⟩ ?_; rintro _ ⟨u, _, rfl⟩; rw [div_le_iff₀' zero_lt_two]
  exact (pow_le_pow_left₀ hc.le (h u) 2).trans ((Real.sq_sqrt (by positivity)).le.trans_eq
    (by ring))
/-- Norm `‖x‖_m = √(2 * M(x))` induced by the Generalized Moreau Envelope for `0 < θ`. -/
noncomputable def moreauSeminorm (θ : ℝ) (hθ : 0 < θ) : Seminorm ℝ (EuclideanSpace ℝ ι) :=
  Seminorm.of (fun x ↦ Real.sqrt (2 * moreauEnvelope normC normS θ x)) (fun x y ↦ by
      let M := moreauEnvelope normC normS θ
      suffices h1 : ∀ v, Real.sqrt (2 * M (x + y)) -
          Real.sqrt ((normC v) ^ 2 + (normS (y - v)) ^ 2 / θ) ≤ Real.sqrt (2 * M x) by
        linarith [le_sqrt_moreau normC normS hθ (c := Real.sqrt (2 * M (x + y)) - Real.sqrt (2 * M
          x)) y fun v ↦ by linarith [h1 v]]
      intro v; refine le_sqrt_moreau normC normS hθ x fun u ↦ ?_
      set a₁ := normC u; set s₁ := normS (x - u); set a₂ := normC v; set s₂ := normS (y - v); set X
        := a₁ ^ 2 + s₁ ^ 2 / θ; set Y := a₂ ^ 2 + s₂ ^ 2 / θ; have ha₁ := apply_nonneg normC u;
        have hs₁ := apply_nonneg normS (x - u); have ha₂ := apply_nonneg normC v; have hs₂ :=
        apply_nonneg normS (y - v); set sxy := normS ((x + y) - (u + v)); have hsq2 : sxy ^ 2 / θ ≤
        (s₁ + s₂) ^ 2 / θ := (by
        dsimp [sxy]; rw [show (x + y) - (u + v) = (x - u) + (y - v) by abel]; exact
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (apply_nonneg _ _) (map_add_le_add normS _
          _) 2) hθ.le); have hsum : 2 * M (x + y) ≤ (a₁ + a₂) ^ 2 + (s₁ + s₂) ^ 2 / θ := (by
        linarith [moreauEnvelope_le_apply normC normS hθ.le (x + y) (u + v), pow_le_pow_left₀
          (apply_nonneg _ _) (map_add_le_add normC u v) 2, show (1 / (2 * θ)) * sxy ^ 2 = (sxy ^
          2 / θ) / 2 by ring]); have hcs : a₁ * a₂ + s₁ * s₂ / θ ≤ Real.sqrt X * Real.sqrt Y := (by
        rw [← Real.sqrt_mul (by positivity)]; exact Real.le_sqrt_of_sq_le
          (by dsimp [X, Y]; field_simp; nlinarith [sq_nonneg (a₁ * s₂ - a₂ * s₁)])); have hmink :
        (a₁ + a₂) ^ 2 + (s₁ + s₂) ^ 2 / θ ≤ (Real.sqrt X + Real.sqrt Y) ^ 2 := (by
        nlinarith [Real.sq_sqrt (by positivity : 0 ≤ X), Real.sq_sqrt (by positivity : 0 ≤ Y),
          show (s₁ + s₂) ^ 2 / θ = s₁ ^ 2 / θ + s₂ ^ 2 / θ + 2 * (s₁ * s₂ / θ) by ring]); linarith
        [Real.sqrt_le_iff.mpr ⟨by positivity, hsum.trans hmink⟩])
    (fun a x ↦ by
      let M := moreauEnvelope normC normS θ x; rw [moreau_smul normC normS hθ a x, show 2 * (a ^ 2
        * M) = a ^ 2 * (2 * M) by ring, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs,
        Real.norm_eq_abs])
/-- Evaluation of `moreauSeminorm` as `√(2 * moreauEnvelope)`. -/
@[simp] theorem moreauSeminorm_apply (θ : ℝ) (hθ : 0 < θ) (x : EuclideanSpace ℝ ι) : moreauSeminorm
    normC normS θ hθ x = Real.sqrt (2 * moreauEnvelope normC normS θ x) := rfl
/-- Representation `M(x) = (1 / 2) * ‖x‖_m^2` of the Generalized Moreau Envelope. -/
theorem moreauEnvelope_eq_half_sq {θ : ℝ} (hθ : 0 < θ) (x : EuclideanSpace ℝ ι) : moreauEnvelope
    normC normS θ x = (1 / 2 : ℝ) * (moreauSeminorm normC normS θ hθ x) ^ 2 := by
  rw [moreauSeminorm_apply, Real.sq_sqrt
    (by have := moreauEnvelope_nonneg normC normS hθ.le x; positivity)]; ring
/-- Definiteness of `moreauSeminorm` when both `normC` and `normS` are definite. -/
theorem eq_zero_of_moreauSeminorm_eq_zero [Finite ι] {θ : ℝ} (hθ : 0 < θ) (hc : ∀ z, normC z = 0 →
    z = 0) (hs : ∀ z, normS z = 0 → z = 0) {x : EuclideanSpace ℝ ι} (hx : moreauSeminorm normC
    normS θ hθ x = 0) : x = 0 := by
  obtain ⟨u, hu, _⟩ := exists_moreauEnvelope_minimizer normC normS hθ hc x; rw
    [moreauEnvelope_eq_half_sq normC normS hθ x, hx] at hu; have h2 : 0 < 1 / (2 * θ) :=
    (by positivity); have hcu : normC u = 0 := sq_eq_zero_iff.mp
    (by nlinarith [sq_nonneg (normS (x - u))]); simpa [hc u hcu] using hs (x - u)
    (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (normC u)]))
/-- Lower norm-equivalence bound `√(1 + θ * ℓ_cs^2) * ‖x‖_m ≤ ‖x‖_c` when `ℓ_cs * ‖·‖_s ≤ ‖·‖_c`. -/
theorem mul_moreauSeminorm_le_normC {θ ℓ_cs : ℝ} (hθ : 0 < θ) (hℓ : 0 < ℓ_cs) (hℓ_le : ∀ z, ℓ_cs *
    normS z ≤ normC z) (x : EuclideanSpace ℝ ι) : Real.sqrt (1 + θ * ℓ_cs ^ 2) * moreauSeminorm
    normC normS θ hθ x ≤ normC x := by
  set α := 1 + θ * ℓ_cs ^ 2; set c := normC x; have h1α : 0 < α := (by positivity); set t := 1 / α;
    set s := (θ * ℓ_cs ^ 2) / α; have ht0 : 0 ≤ t := (by positivity); have hs0 : 0 ≤ s :=
    (by positivity); have hsub : x - t • x = s • x :=
    (by rw [show s = 1 - t by dsimp [t, s, α]; field_simp; ring, sub_smul, one_smul]); have hs_le :
    (normS (x - t • x)) ^ 2 ≤ s ^ 2 * c ^ 2 / ℓ_cs ^ 2 := (by
    rw [hsub, map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hs0, mul_pow, le_div_iff₀
      (sq_pos_of_pos hℓ)]; nlinarith [pow_le_pow_left₀
      (by have := apply_nonneg normS x; positivity) (hℓ_le x) 2]); have h1 :=
    moreauEnvelope_le_apply normC normS hθ.le x (t • x); rw [map_smul_eq_mul, Real.norm_eq_abs,
    abs_of_nonneg ht0, mul_pow] at h1; have h2 : 2 * moreauEnvelope normC normS θ x ≤ t ^ 2 * c ^ 2
    + (1 / θ) * (s ^ 2 * c ^ 2 / ℓ_cs ^ 2) := (by
    linarith [mul_le_mul_of_nonneg_left hs_le (by positivity : 0 ≤ 1 / θ), show (1 / (2 * θ)) *
      (normS (x - t • x)) ^ 2 = ((1 / θ) * (normS (x - t • x)) ^ 2) / 2 by ring]); have hM :=
    h2.trans_eq (show t ^ 2 * c ^ 2 + (1 / θ) * (s ^ 2 * c ^ 2 / ℓ_cs ^ 2) = c ^ 2 / α
    by dsimp [t, s, α]; field_simp); have hnn := moreauEnvelope_nonneg normC normS hθ.le x; exact
    le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt h1α.le, moreauSeminorm_apply,
      Real.sq_sqrt (by positivity)]; exact (le_div_iff₀' h1α).mp hM) (apply_nonneg _ x)
/-- Upper norm-equivalence bound `‖x‖_c ≤ √(1 + θ * u_cs^2) * ‖x‖_m` when `‖·‖_c ≤ u_cs * ‖·‖_s`. -/
theorem normC_le_mul_moreauSeminorm {θ u_cs : ℝ} (hθ : 0 < θ) (hu : 0 < u_cs) (hu_le : ∀ z, normC z
    ≤ u_cs * normS z) (x : EuclideanSpace ℝ ι) : normC x ≤ Real.sqrt (1 + θ * u_cs ^ 2) *
    moreauSeminorm normC normS θ hθ x := by
  set α := θ * u_cs ^ 2; have hα : 0 < α := (by positivity); have h1α : 0 < 1 + α := (by positivity)
  have hbound : (normC x) ^ 2 / (2 * (1 + α)) ≤ moreauEnvelope normC normS θ x := by
    refine le_csInf ⟨_, 0, trivial, rfl⟩ ?_; rintro _ ⟨u, _, rfl⟩; rw [div_le_iff₀ (by positivity)]
    set a := normC u; set b := normC (x - u); have htri := pow_le_pow_left₀ (apply_nonneg normC x)
      (by simpa [a, b] using map_add_le_add normC u (x - u)) 2; have hcs : (a + b) ^ 2 ≤ (1 + α) *
      (a ^ 2 + b ^ 2 / α) := sub_nonneg.mp <| (show (1 + α) * (a ^ 2 + b ^ 2 / α) - (a + b) ^ 2 =
      (α * a - b) ^ 2 / α by field_simp; ring).symm ▸ (by positivity); have hs_ge : b ^ 2 / α ≤ (1
      / θ) * (normS (x - u)) ^ 2 := (by
      dsimp [α, b]; rw [div_le_iff₀ (by positivity)]; exact (pow_le_pow_left₀ (apply_nonneg normC
        _) (hu_le (x - u)) 2).trans_eq (by rw [mul_pow]; field_simp)); exact htri.trans (hcs.trans
      ((mul_le_mul_of_nonneg_left (add_le_add_right hs_ge _) h1α.le).trans_eq (by ring)))
  have hnn := moreauEnvelope_nonneg normC normS hθ.le x; refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt h1α.le, moreauSeminorm_apply, Real.sq_sqrt (by positivity)]; linarith
    [(div_le_iff₀ (show 0 < 2 * (1 + α) by positivity)).mp hbound]
end MoreauBasic
section MoreauSmooth
variable {ι : Type*} [Fintype ι] (normC normS : Seminorm ℝ (EuclideanSpace ℝ ι))
/-- `(L / θ)`-smoothness of `moreauEnvelope normC normS θ` with respect to `normS`. -/
theorem isSmoothWrtNorm_moreauEnvelope {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) (hc : ∀ z, normC z = 0 →
    z = 0) (hg : IsSmoothWrtNorm normS L (fun z ↦ (1 / 2 : ℝ) * (normS z) ^ 2)) : IsSmoothWrtNorm
    normS (L / θ) (moreauEnvelope normC normS θ) := by
  let f := halfSq normC; let g := halfSq normS; change IsSmoothWrtNorm normS L g at hg; let M :=
    moreauEnvelope normC normS θ; have hM_conv : ConvexOn ℝ Set.univ M := (by
    rw [show M = _ from funext (moreauEnvelope_eq_half_sq normC normS hθ)]; exact
      convexOn_half_sq _); obtain ⟨C, _, hC_le⟩ := normS.bound_of_continuous_normedSpace (cont_sn
    normS); let Up (x vx : Euc ι) := ∀ y, M y ≤ M x + ⟪vx, y - x⟫_ℝ + ((L / θ) / 2) * (normS (y -
    x)) ^ 2
  have hex_grad : ∀ x, ∃ vx, HasGradientAt M vx x ∧ Up x vx := fun x ↦ by
    obtain ⟨ux, hux_eq, hux_min⟩ := exists_moreauEnvelope_minimizer normC normS hθ hc x; let vx :=
      (1 / θ) • gradient g (x - ux); have hvx : ∀ w, (1 / θ) * ⟪gradient g (x - ux), w⟫_ℝ = ⟪vx,
      w⟫_ℝ := (fun w ↦ by simp [vx, inner_smul_left]); have hψ : ∀ y u, (1 / 2 : ℝ) * (normC u) ^ 2
      + (1 / (2 * θ)) * (normS (y - u)) ^ 2 = f u + (1 / θ) * g (y - u) :=
      (fun _ _ ↦ by dsimp [f, g, halfSq]; ring); have hMx : M x = f ux + (1 / θ) * g (x - ux) := hψ
      x ux ▸ hux_eq
    have hupper : Up x vx := fun y ↦ by
      have hMy := hψ y ux ▸ moreauEnvelope_le_apply normC normS hθ.le y ux; have hg_up : g (y -
        ux) ≤ g (x - ux) + ⟪gradient g (x - ux), y - x⟫_ℝ + (L / 2) * (normS (y - x)) ^ 2 :=
        (by simpa [sub_sub_sub_cancel_right] using hg.2.2 (x - ux) (y - ux)); linarith
        [mul_le_mul_of_nonneg_left hg_up (show 0 ≤ 1 / θ by positivity), hvx (y - x), show (1 / θ) *
        ((L / 2) * (normS (y - x)) ^ 2) = ((L / θ) / 2) * (normS (y - x)) ^ 2 by ring]
    have hvar : ∀ u, ⟪vx, u - ux⟫_ℝ ≤ f u - f ux := (fun u ↦ le_of_forall_pos_le_add fun ε hε ↦ (by
      set d := u - ux; set q := (L / (2 * θ)) * (normS d) ^ 2; have hq1 : 0 < q + 1 :=
        (by positivity); set t := min (1 / 2 : ℝ) (ε / (q + 1)); set ut := (1 - t) • ux + t • u;
        have ht0 : 0 < t := lt_min (by norm_num) (div_pos hε hq1); have ht1 : t ≤ 1 :=
        (min_le_left _ _).trans (by norm_num); have hopt : f ux + (1 / θ) * g (x - ux) ≤ f ut +
        (1 / θ) * g (x - ut) := (by simp_rw [← hψ]; exact hux_min ut); have hcc : f ut ≤ (1 - t)
        * f ux + t * f u := (convexOn_half_sq normC).2 (mem_univ ux) (mem_univ u) (sub_nonneg.mpr
        ht1) ht0.le (sub_add_cancel 1 t); have hsm := hg.2.2 (x - ux) (x - ut); rw [show (x - ut)
        - (x - ux) = -(t • d) by dsimp [ut, d]; module, inner_neg_right, inner_smul_right,
        map_neg_eq_map, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ht0, mul_pow] at hsm; have
        htK : t * q ≤ ε := (mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (div_pos
        hε hq1).le).trans_eq (div_mul_cancel₀ ε hq1.ne'); nlinarith [mul_le_mul_of_nonneg_left
        hsm (show 0 ≤ 1 / θ by positivity), hvx d, show (1 / θ) * (t ^ 2 * ((L / 2) * (normS d) ^
        2)) = t ^ 2 * q by dsimp [q]; ring]))
    have hlower : ∀ y, M x + ⟪vx, y - x⟫_ℝ ≤ M y := fun y ↦ by
      obtain ⟨uy, huy_eq, _⟩ := exists_moreauEnvelope_minimizer normC normS hθ hc y; have h2 :=
        mul_le_mul_of_nonneg_left (convex_tangent hg.1 hg.2.1 (x - ux) (y - uy)) (show 0 ≤ 1 / θ
        by positivity); rw [show y - x = (uy - ux) + ((y - uy) - (x - ux)) by abel, inner_add_right]
      linarith [hψ y uy ▸ huy_eq, hvar uy, hvx ((y - uy) - (x - ux)),
        mul_add (1 / θ) (g (x - ux)) ⟪gradient g (x - ux), (y - uy) - (x - ux)⟫_ℝ]
    refine ⟨vx, hasGrad_of_bounds (B := ((L / θ) / 2) * C ^ 2) hlower fun y ↦ ?_, hupper⟩
    have hns := mul_pow C ‖y - x‖ 2 ▸ pow_le_pow_left₀ (apply_nonneg _ _) (hC_le (y - x)) 2;
      linarith [hupper y, mul_le_mul_of_nonneg_left hns (show 0 ≤ (L / θ) / 2 by positivity)]
  refine ⟨hM_conv, fun x ↦ (hex_grad x).choose_spec.1.differentiableAt, fun x y ↦ ?_⟩
  obtain ⟨vx, hvx_grad, hvx_up⟩ := hex_grad x; exact hvx_grad.gradient ▸ hvx_up y
private lemma inner_grad_self {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) (hc : ∀ z, normC z = 0 → z = 0)
    (hg : IsSmoothWrtNorm normS L (halfSq normS)) (z : Euc ι) : ⟪gradient (moreauEnvelope normC
    normS θ) z, z⟫_ℝ = 2 * moreauEnvelope normC normS θ z := by
  simpa [one_smul, one_mul] using inner_grad_smul (s := 1) (r := 2 * moreauEnvelope normC normS θ z)
    (by simpa using (isSmoothWrtNorm_moreauEnvelope normC normS hθ hL hc hg).2.1 z)
    fun t ↦ by rw [moreau_smul normC normS hθ]; ring
private lemma inner_grad_le_mul {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) (hc : ∀ z, normC z = 0 → z = 0)
    (hg : IsSmoothWrtNorm normS L (halfSq normS)) (z w : Euc ι) : ⟪gradient (moreauEnvelope normC
    normS θ) z, w⟫_ℝ ≤ moreauSeminorm normC normS θ hθ z * moreauSeminorm normC normS θ hθ w := by
  have hM := isSmoothWrtNorm_moreauEnvelope normC normS hθ hL hc hg; set a := moreauSeminorm normC
    normS θ hθ z with ha_def; set b := moreauSeminorm normC normS θ hθ w with hb_def; set c :=
    ⟪gradient (moreauEnvelope normC normS θ) z, w⟫_ℝ; have hquad : ∀ s : ℝ, 2 * s * c ≤ a ^ 2 + s ^
    2 * b ^ 2 := (fun s ↦ (by
    have htan := convex_tangent hM.1 hM.2.1 z (s • w); rw [inner_sub_right, inner_smul_right,
      inner_grad_self normC normS hθ hL hc hg z, moreau_smul normC normS hθ s w,
      moreauEnvelope_eq_half_sq normC normS hθ z, moreauEnvelope_eq_half_sq normC normS hθ w, ←
      ha_def, ← hb_def] at htan; linarith))
  by_contra! hlt; have hab0 : 0 ≤ a * b := mul_nonneg (apply_nonneg _ z) (apply_nonneg _ w)
  have hc0 : 0 < c := hab0.trans_lt hlt; by_cases hb : b = 0
  · have h1 := hquad (a ^ 2 / c + 1); rw [hb, zero_pow two_ne_zero, mul_zero, add_zero] at h1;
      linarith [sq_nonneg a, show 2 * (a ^ 2 / c + 1) * c = 2 * a ^ 2 + 2 * c by field_simp]
  · have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb; have h1 := mul_le_mul_of_nonneg_right (hquad (c /
      b ^ 2)) hb2.le; have h2 : (2 * (c / b ^ 2) * c) * b ^ 2 = 2 * c ^ 2 := (by field_simp); have
      h3 : (a ^ 2 + (c / b ^ 2) ^ 2 * b ^ 2) * b ^ 2 = (a * b) ^ 2 + c ^ 2 := (by field_simp);
      nlinarith [mul_self_lt_mul_self hab0 hlt]
/-- Vanishing of the gradient of `moreauEnvelope` at zero. -/
theorem gradient_moreauEnvelope_zero {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) (hc : ∀ z, normC z
    = 0 → z = 0) (hg : IsSmoothWrtNorm normS L (fun z ↦ (1 / 2 : ℝ) * (normS z) ^ 2)) : gradient
    (moreauEnvelope normC normS θ) 0 = 0 := by
  have h := inner_grad_le_mul normC normS hθ hL hc hg 0 (gradient (moreauEnvelope normC normS θ) 0)
  rw [map_zero, zero_mul] at h; exact inner_self_eq_zero.mp (le_antisymm h real_inner_self_nonneg)
/-- Dual-norm linear growth bound `‖∇M(x)‖_s^* ≤ (L / θ) * ‖x‖_s` for `moreauEnvelope`. -/
theorem dualSeminorm_gradient_moreauEnvelope_le {θ L : ℝ} (hθ : 0 < θ) (hL : 0 < L) (hc : ∀ z,
    normC z = 0 → z = 0) (hs : ∀ z, normS z = 0 → z = 0) (hg : IsSmoothWrtNorm normS L (fun z ↦ (1
    / 2 : ℝ) * (normS z) ^ 2)) (x : EuclideanSpace ℝ ι) : dualSeminorm normS hs (gradient
    (moreauEnvelope normC normS θ) x) ≤ (L / θ) * normS x := by
  simpa [gradient_moreauEnvelope_zero normC normS hθ hL hc hg] using dualSeminorm_gradient_sub_le
    normS hs (div_pos hL hθ) (isSmoothWrtNorm_moreauEnvelope normC normS hθ hL hc hg) x 0
/-- Negative Lyapunov drift inequality for `moreauEnvelope` under a `β`-contraction `barF`. -/
theorem mul_inner_gradient_moreauEnvelope_le {θ L ℓ_cs u_cs β α_k : ℝ} (hθ : 0 < θ) (hL : 0 < L)
    (hℓ : 0 < ℓ_cs) (hu : 0 < u_cs) (hα : 0 ≤ α_k) (hc : ∀ z, normC z = 0 → z = 0) (hℓ_le : ∀ z,
    ℓ_cs * normS z ≤ normC z) (hu_le : ∀ z, normC z ≤ u_cs * normS z) (hg : IsSmoothWrtNorm normS L
    (fun z ↦ (1 / 2 : ℝ) * (normS z) ^ 2)) {barF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {xStar
    : EuclideanSpace ℝ ι} (hfix : barF xStar = xStar) (hcon : ∀ x₁ x₂, normC (barF x₁ - barF x₂) ≤
    β * normC (x₁ - x₂)) (x : EuclideanSpace ℝ ι) : α_k * ⟪gradient (moreauEnvelope normC normS θ)
    (x - xStar), barF x - x⟫_ℝ ≤ -2 * (1 - β * (Real.sqrt (1 + θ * u_cs ^ 2) / Real.sqrt (1 + θ *
    ℓ_cs ^ 2))) * α_k * moreauEnvelope normC normS θ (x - xStar) := by
  set z := x - xStar; set w := barF x - xStar; let M := moreauEnvelope normC normS θ; let mN :=
    moreauSeminorm normC normS θ hθ; set ℓ_cm := Real.sqrt (1 + θ * ℓ_cs ^ 2); set u_cm :=
    Real.sqrt (1 + θ * u_cs ^ 2); have hℓ_cm_pos : 0 < ℓ_cm := Real.sqrt_pos.mpr (by positivity);
    have hg0 := gradient_moreauEnvelope_zero normC normS hθ hL hc hg
  by_cases hcz : normC z = 0; · simp [hc z hcz, hg0, hθ.le]
  have hcz_pos : 0 < normC z := lt_of_le_of_ne (apply_nonneg _ z) (Ne.symm hcz); have hβ_nn :=
    nonneg_of_mul_nonneg_left ((apply_nonneg normC _).trans (hcon x xStar)) hcz_pos; have hw_bound
    : mN w ≤ β * (u_cm / ℓ_cm) * mN z := (by
    rw [show β * (u_cm / ℓ_cm) * mN z = (β * (u_cm * mN z)) / ℓ_cm by ring, le_div_iff₀'
      hℓ_cm_pos]; have hw_le : ℓ_cm * mN w ≤ normC (barF x - barF xStar) :=
      (by rw [hfix]; exact mul_moreauSeminorm_le_normC normC normS hθ hℓ hℓ_le w); exact
      hw_le.trans ((hcon x xStar).trans (mul_le_mul_of_nonneg_left (normC_le_mul_moreauSeminorm
      normC normS hθ hu hu_le z) hβ_nn)))
  have hinner : ⟪gradient M z, barF x - x⟫_ℝ ≤ -2 * (1 - β * (u_cm / ℓ_cm)) * M z := by
    dsimp [M]; rw [show barF x - x = w - z by dsimp [w, z]; abel, inner_sub_right, inner_grad_self
      normC normS hθ hL hc hg z]
    linarith [inner_grad_le_mul normC normS hθ hL hc hg z w,
      mul_le_mul_of_nonneg_left hw_bound (apply_nonneg mN z),
      show mN z * (β * (u_cm / ℓ_cm) * mN z) - 2 * M z = -2 * (1 - β * (u_cm / ℓ_cm)) * M z by
        rw [show M z = (1 / 2 : ℝ) * (mN z) ^ 2 from moreauEnvelope_eq_half_sq normC normS hθ z];
          ring]
  linarith [mul_le_mul_of_nonneg_left hinner hα]
end MoreauSmooth
end Papers.arxiv_2102_01567


namespace Bridge

open MarkovSA

noncomputable def toEucEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  let b := Module.finBasis ℝ E
  let e₁ : E ≃ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := b.equivFun
  let e₂ : (Fin (Module.finrank ℝ E) → ℝ) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ E) → ℝ)).symm
  let eLin : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := e₁.trans e₂
  { eLin with
    continuous_toFun := eLin.toLinearMap.continuous_of_finiteDimensional
    continuous_invFun := eLin.symm.toLinearMap.continuous_of_finiteDimensional }

noncomputable def normSeminormPull {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] (e : E ≃L[ℝ] F) : Seminorm ℝ F :=
  (normSeminorm ℝ E).comp e.symm.toLinearMap

@[simp] lemma normSeminormPull_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] (e : E ≃L[ℝ] F) (z : F) :
    normSeminormPull e z = ‖e.symm z‖ := rfl

noncomputable def normFunSeminormPull {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] (e : E ≃L[ℝ] F)
    (m : E → ℝ) (hm : IsNormFun m) : Seminorm ℝ F :=
  Seminorm.of (fun z => m (e.symm z))
    (fun z₁ z₂ => by simpa [map_add] using hm.2.1 (e.symm z₁) (e.symm z₂))
    (fun c z => by simpa [map_smul, Real.norm_eq_abs] using hm.2.2 c (e.symm z))

@[simp] lemma normFunSeminormPull_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] (e : E ≃L[ℝ] F)
    (m : E → ℝ) (hm : IsNormFun m) (z : F) :
    normFunSeminormPull e m hm z = m (e.symm z) := rfl

lemma moreauEnvelope_eq_moreauM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (s : E → ℝ) (hs : IsNormFun s) (θ : ℝ) (x : E) :
    Papers.arxiv_2102_01567.moreauEnvelope (normSeminormPull (toEucEquiv E))
      (normFunSeminormPull (toEucEquiv E) s hs) θ (toEucEquiv E x) =
      MarkovSA.moreauM s θ x := by
  let e := toEucEquiv E
  unfold Papers.arxiv_2102_01567.moreauEnvelope MarkovSA.moreauM
  have himg : ((fun u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
      (1 / 2 : ℝ) * (normSeminormPull e u) ^ 2 +
        1 / (2 * θ) * (normFunSeminormPull e s hs (e x - u)) ^ 2) '' Set.univ) =
      Set.range (fun u : E => (1 / 2 : ℝ) * ‖u‖ ^ 2 + 1 / θ * ((1 / 2 : ℝ) * s (x - u) ^ 2)) := by
    ext r
    simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_range, normSeminormPull_apply,
      normFunSeminormPull_apply]
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨e.symm u, ?_⟩
      rw [show e.symm (e x - u) = x - e.symm u by simp]
      ring
    · rintro ⟨u, rfl⟩
      refine ⟨e u, ?_⟩
      simp only [ContinuousLinearEquiv.symm_apply_apply, ← map_sub]
      ring
  rw [himg, sInf_range]

lemma isNormFun_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m : E → ℝ} (hm : IsNormFun m) (x : E) : m (-x) = m x := by
  have h := hm.2.2 (-1) x
  simpa using h

lemma isSmoothWrtNorm_of_isSmoothNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (s : E → ℝ) (L : ℝ) (hsm : IsSmoothNorm s L) :
    Papers.arxiv_2102_01567.IsSmoothWrtNorm (normFunSeminormPull (toEucEquiv E) s hsm.1) L
      (fun z => (1 / 2 : ℝ) * (normFunSeminormPull (toEucEquiv E) s hsm.1 z) ^ 2) := by
  set e := toEucEquiv E
  set normS := normFunSeminormPull e s hsm.1
  let gE : E → ℝ := fun x => (1 / 2 : ℝ) * s x ^ 2
  let gF : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    fun z => (1 / 2 : ℝ) * (normS z) ^ 2
  have hgF_eq : gF = gE ∘ e.symm := rfl
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab => ?_⟩
    change gE (e.symm (a • z₁ + b • z₂)) ≤ a * gE (e.symm z₁) + b * gE (e.symm z₂)
    rw [map_add, map_smul, map_smul]
    exact hsm.2.2.1.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  · change Differentiable ℝ gF
    rw [hgF_eq]
    exact hsm.2.2.2.1.comp e.symm.differentiable
  · intro z₁ z₂
    have hf : HasFDerivAt gF (fderiv ℝ gE (e.symm z₁) ∘L e.symm.toContinuousLinearMap) z₁ := by
      rw [hgF_eq]
      exact (hsm.2.2.2.1 (e.symm z₁)).hasFDerivAt.comp z₁ e.symm.hasFDerivAt
    have hgrad : inner ℝ (gradient gF z₁) (z₂ - z₁) = fderiv ℝ gE (e.symm z₁) (e.symm z₂ - e.symm z₁) := by
      rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient, hf.fderiv,
        ContinuousLinearMap.comp_apply]
      simp [map_sub]
    rw [hgrad]
    change gE (e.symm z₂) ≤ gE (e.symm z₁) + fderiv ℝ gE (e.symm z₁) (e.symm z₂ - e.symm z₁) +
      L / 2 * (s (e.symm (z₂ - z₁))) ^ 2
    rw [show e.symm (z₂ - z₁) = -(e.symm (z₁ - z₂)) by rw [map_sub, map_sub, neg_sub],
      isNormFun_neg hsm.1]
    simpa [gE, ← map_sub] using hsm.2.2.2.2 (e.symm z₁) (e.symm z₂)

theorem proposition_A_1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (s : E → ℝ) (L ℓ u θ : ℝ) (hs : IsSmoothNorm s L)
    (hℓ : 0 < ℓ) (hu : 0 < u) (hcmp : ∀ x, ℓ * s x ≤ ‖x‖ ∧ ‖x‖ ≤ u * s x) (hθ : 0 < θ) :
    (ConvexOn ℝ Set.univ (moreauM s θ) ∧ Differentiable ℝ (moreauM s θ) ∧
      ∀ x y : E, moreauM s θ y ≤
        moreauM s θ x + fderiv ℝ (moreauM s θ) x (y - x) + L / (2 * θ) * s (x - y) ^ 2) ∧
    ∃ m : E → ℝ, IsNormFun m ∧ (∀ x, moreauM s θ x = (1 / 2 : ℝ) * m x ^ 2) ∧
      ∀ x, Real.sqrt (1 + θ * ℓ ^ 2) * m x ≤ ‖x‖ ∧ ‖x‖ ≤ Real.sqrt (1 + θ * u ^ 2) * m x := by
  set e := toEucEquiv E
  set normC := normSeminormPull e
  set normS := normFunSeminormPull e s hs.1
  have hc_def : ∀ z, normC z = 0 → z = 0 := fun z hz => by
    have h0 : e.symm z = 0 := norm_eq_zero.mp hz
    simpa using congrArg e h0
  have hL : 0 < L := hs.2.1
  have hg := isSmoothWrtNorm_of_isSmoothNorm s L hs
  have hMsm := Papers.arxiv_2102_01567.isSmoothWrtNorm_moreauEnvelope normC normS hθ hL hc_def hg
  have hMeq : moreauM s θ = (Papers.arxiv_2102_01567.moreauEnvelope normC normS θ) ∘ e := by
    ext x
    exact (moreauEnvelope_eq_moreauM s hs.1 θ x).symm
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hMeq]
    refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab => ?_⟩
    change Papers.arxiv_2102_01567.moreauEnvelope normC normS θ (e (a • x₁ + b • x₂)) ≤ _
    rw [map_add, map_smul, map_smul]
    exact hMsm.1.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  · rw [hMeq]
    exact hMsm.2.1.comp e.differentiable
  · intro x y
    have hf : HasFDerivAt (moreauM s θ)
        (fderiv ℝ (Papers.arxiv_2102_01567.moreauEnvelope normC normS θ) (e x) ∘L e.toContinuousLinearMap) x := by
      rw [hMeq]
      exact (hMsm.2.1 (e x)).hasFDerivAt.comp x e.hasFDerivAt
    have hgrad : fderiv ℝ (moreauM s θ) x (y - x) =
        inner ℝ (gradient (Papers.arxiv_2102_01567.moreauEnvelope normC normS θ) (e x)) (e y - e x) := by
      rw [hf.fderiv, ContinuousLinearMap.comp_apply, ← toDual_gradient,
        InnerProductSpace.toDual_apply_apply]
      simp [map_sub]
    rw [hgrad, ← moreauEnvelope_eq_moreauM s hs.1 θ x, ← moreauEnvelope_eq_moreauM s hs.1 θ y]
    have hsm := hMsm.2.2 (e x) (e y)
    have hsn : normS (e y - e x) = s (x - y) := by
      rw [← map_sub, normFunSeminormPull_apply, ContinuousLinearEquiv.symm_apply_apply,
        show y - x = -(x - y) by abel, isNormFun_neg hs.1]
    rw [hsn, show L / θ / 2 = L / (2 * θ) by ring] at hsm
    exact hsm
  · set mN := Papers.arxiv_2102_01567.moreauSeminorm normC normS θ hθ
    refine ⟨fun x => mN (e x), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro x
      constructor
      · intro hx
        have hs_def : ∀ z, normS z = 0 → z = 0 := fun z hz => by
          have h0 : e.symm z = 0 := (hs.1.1 (e.symm z)).mp hz
          simpa using congrArg e h0
        have he0 : e x = 0 :=
          Papers.arxiv_2102_01567.eq_zero_of_moreauSeminorm_eq_zero normC normS hθ hc_def hs_def hx
        exact e.injective (he0.trans (map_zero e).symm)
      · intro hx; subst hx; simp [mN, map_zero]
    · intro x y
      dsimp only
      rw [map_add]
      exact map_add_le_add mN (e x) (e y)
    · intro c x
      dsimp only
      rw [map_smul]
      exact map_smul_eq_mul mN c (e x)
    · intro x
      rw [← moreauEnvelope_eq_moreauM s hs.1 θ x]
      exact Papers.arxiv_2102_01567.moreauEnvelope_eq_half_sq normC normS hθ (e x)
    · intro x
      have hℓ_le : ∀ z, ℓ * normS z ≤ normC z := fun z => (hcmp (e.symm z)).1
      have hu_le : ∀ z, normC z ≤ u * normS z := fun z => (hcmp (e.symm z)).2
      have h1 := Papers.arxiv_2102_01567.mul_moreauSeminorm_le_normC normC normS hθ hℓ hℓ_le (e x)
      have h2 := Papers.arxiv_2102_01567.normC_le_mul_moreauSeminorm normC normS hθ hu hu_le (e x)
      simp only [normC, normSeminormPull_apply, ContinuousLinearEquiv.symm_apply_apply] at h1 h2
      exact ⟨h1, h2⟩

theorem lemma_A_5 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (Pr : Measure Ω)
    (P : Matrix 𝒴 𝒴 ℝ) (μ : 𝒴 → ℝ)
    (β A₁ B₁ A₂ B₂ : ℝ) (s : E → ℝ) (L ℓ u θ : ℝ) (hsm : IsSmoothingData s L ℓ u θ β)
    (α : ℕ → ℝ) (_hpos : ∀ k, 0 < α k)
    (F : E → 𝒴 → E) (x₀ xstar : E) (Y : ℕ → Ω → 𝒴) (G : Filtration ℕ mΩ) (w : ℕ → Ω → E)
    (hinst : IsSAInstance Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w) :
    ∀ k : ℕ, ∀ᵐ ω ∂Pr, T4 s L θ F α (saIter F α x₀ Y w) Y w k ω ≤
      2 * L * Aconst A₁ A₂ ^ 2 * (1 + θ * u ^ 2) * α k ^ 2 / (θ * ℓ ^ 2) *
        moreauM s θ (saIter F α x₀ Y w k ω - xstar) +
        L * α k ^ 2 / (θ * ℓ ^ 2) * (Aconst A₁ A₂ * ‖xstar‖ + Bconst B₁ B₂) ^ 2 := by
  intro k
  have hL : 0 < L := hsm.1.2.1
  have hℓ : 0 < ℓ := hsm.2.1
  have hu : 0 < u := hsm.2.2.1
  have hcmp := hsm.2.2.2.1
  have hθ : 0 < θ := hsm.2.2.2.2.1
  have hA₁ : 0 < A₁ := hinst.1.1
  have hB₁ : 0 < B₁ := hinst.1.2.1
  have hA₂ : 0 < A₂ := hinst.2.2.2.2.2.1
  have hB₂ : 0 < B₂ := hinst.2.2.2.2.2.2.1
  have hA : 0 < Aconst A₁ A₂ := by dsimp [Aconst]; linarith
  have hB : 0 < Bconst B₁ B₂ := by dsimp [Bconst]; linarith
  obtain ⟨_, ⟨m, _, hm_eq, hm_bd⟩⟩ := proposition_A_1 s L ℓ u θ hsm.1 hℓ hu hcmp hθ
  filter_upwards [hinst.2.2.2.2.2.2.2.2.2 k] with ω hw_bd
  set xk := saIter F α x₀ Y w k ω
  have hF_norm : ‖F xk (Y k ω)‖ ≤ A₁ * ‖xk‖ + B₁ := by
    have h1 := norm_add_le (F xk (Y k ω) - F 0 (Y k ω)) (F 0 (Y k ω))
    rw [sub_add_cancel] at h1
    have h2 := hinst.1.2.2.1 xk 0 (Y k ω)
    rw [sub_zero] at h2
    linarith [hinst.1.2.2.2 (Y k ω)]
  have hupd : ‖F xk (Y k ω) - xk + w k ω‖ ≤ Aconst A₁ A₂ * ‖xk‖ + Bconst B₁ B₂ := by
    have h1 := norm_add_le (F xk (Y k ω) - xk) (w k ω)
    have h2 := norm_sub_le (F xk (Y k ω)) xk
    dsimp [Aconst, Bconst]
    rw [add_mul, add_mul, one_mul]
    linarith [hF_norm, hw_bd]
  have htri : ‖xk‖ ≤ ‖xk - xstar‖ + ‖xstar‖ := by
    simpa [sub_add_cancel] using norm_add_le (xk - xstar) xstar
  have hQ : ‖F xk (Y k ω) - xk + w k ω‖ ≤
      Aconst A₁ A₂ * ‖xk - xstar‖ + (Aconst A₁ A₂ * ‖xstar‖ + Bconst B₁ B₂) := by
    nlinarith [hupd, htri, hA]
  have hs_le : s (F xk (Y k ω) - xk + w k ω) ≤
      (Aconst A₁ A₂ * ‖xk - xstar‖ + (Aconst A₁ A₂ * ‖xstar‖ + Bconst B₁ B₂)) / ℓ := by
    rw [le_div_iff₀' hℓ]
    exact (hcmp _).1.trans hQ
  have hs_nn : 0 ≤ s (F xk (Y k ω) - xk + w k ω) := by
    have := (hcmp (F xk (Y k ω) - xk + w k ω)).2
    have := norm_nonneg (F xk (Y k ω) - xk + w k ω)
    nlinarith
  have hs_sq : s (F xk (Y k ω) - xk + w k ω) ^ 2 ≤
      (2 * Aconst A₁ A₂ ^ 2 * ‖xk - xstar‖ ^ 2 + 2 * (Aconst A₁ A₂ * ‖xstar‖ + Bconst B₁ B₂) ^ 2) / ℓ ^ 2 := by
    have hsq := pow_le_pow_left₀ hs_nn hs_le 2
    rw [div_pow] at hsq
    refine hsq.trans (div_le_div_of_nonneg_right ?_ (sq_nonneg ℓ))
    nlinarith [sq_nonneg (Aconst A₁ A₂ * ‖xk - xstar‖ - (Aconst A₁ A₂ * ‖xstar‖ + Bconst B₁ B₂))]
  have hM_ge : ‖xk - xstar‖ ^ 2 ≤ 2 * (1 + θ * u ^ 2) * moreauM s θ (xk - xstar) := by
    have h_u := (hm_bd (xk - xstar)).2
    have h_m_nn : 0 ≤ m (xk - xstar) := by
      have h1 : 0 ≤ √(1 + θ * u ^ 2) * m (xk - xstar) :=
        (norm_nonneg (xk - xstar)).trans (hm_bd (xk - xstar)).2
      exact nonneg_of_mul_nonneg_right h1 (Real.sqrt_pos.mpr (by positivity))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h_u 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    rw [hm_eq (xk - xstar)]
    linarith
  unfold T4
  have hcoef : 0 ≤ L * α k ^ 2 / (2 * θ) := by positivity
  calc L * α k ^ 2 / (2 * θ) * s (F xk (Y k ω) - xk + w k ω) ^ 2
      ≤ L * α k ^ 2 / (2 * θ) *
          ((2 * Aconst A₁ A₂ ^ 2 * ‖xk - xstar‖ ^ 2 +
            2 * (Aconst A₁ A₂ * ‖xstar‖ + Bconst B₁ B₂) ^ 2) / ℓ ^ 2) :=
        mul_le_mul_of_nonneg_left hs_sq hcoef
    _ ≤ L * α k ^ 2 / (2 * θ) *
          ((2 * Aconst A₁ A₂ ^ 2 * (2 * (1 + θ * u ^ 2) * moreauM s θ (xk - xstar)) +
            2 * (Aconst A₁ A₂ * ‖xstar‖ + Bconst B₁ B₂) ^ 2) / ℓ ^ 2) := by
        gcongr
    _ = 2 * L * Aconst A₁ A₂ ^ 2 * (1 + θ * u ^ 2) * α k ^ 2 / (θ * ℓ ^ 2) *
          moreauM s θ (xk - xstar) +
        L * α k ^ 2 / (θ * ℓ ^ 2) * (Aconst A₁ A₂ * ‖xstar‖ + Bconst B₁ B₂) ^ 2 := by
        field_simp [hθ.ne', hℓ.ne']

end Bridge
section
open MarkovSA

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (P : Matrix 𝒴 𝒴 ℝ) (μ : 𝒴 → ℝ) (C σ : ℝ) (_hchain : Assumption23 P μ C σ)
    (β A₁ B₁ A₂ B₂ : ℝ) (s : E → ℝ) (L ℓ u θ : ℝ) (hsm : IsSmoothingData s L ℓ u θ β)
    (α : ℕ → ℝ) (hpos : ∀ k, 0 < α k)
    (_hA1 : ConditionA1 (stepMix P μ α) α (phi2 β ℓ u θ) (phi3 L ℓ u θ) (Aconst A₁ A₂))
    (F : E → 𝒴 → E) (x₀ xstar : E) (Y : ℕ → Ω → 𝒴) (G : Filtration ℕ mΩ) (w : ℕ → Ω → E)
    (hinst : IsSAInstance Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w) :
    ∀ k : ℕ, ∀ᵐ ω ∂Pr, T4 s L θ F α (saIter F α x₀ Y w) Y w k ω ≤
      2 * L * Aconst A₁ A₂ ^ 2 * (1 + θ * u ^ 2) * α k ^ 2 / (θ * ℓ ^ 2) * moreauM s θ (saIter F α x₀ Y w k ω - xstar) +
        L * α k ^ 2 / (θ * ℓ ^ 2) * (Aconst A₁ A₂ * ‖xstar‖ + Bconst B₁ B₂) ^ 2 :=
  Bridge.lemma_A_5 Pr P μ β A₁ B₁ A₂ B₂ s L ℓ u θ hsm α hpos F x₀ xstar Y G w hinst

end
