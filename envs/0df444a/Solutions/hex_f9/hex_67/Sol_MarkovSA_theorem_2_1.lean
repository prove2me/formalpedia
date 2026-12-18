-- Prove2me | solution 1 for MarkovSA.theorem_2_1
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-18T06:41:28.521088+00:00
-- url     : https://prove2.me/submissions/4e1da67a-02af-4c58-8b39-1b5878c45d25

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
import Definitions.hex_07.hex_d4.Def_MarkovSA_T1
import Definitions.hex_d6.hex_53.Def_MarkovSA_T4
import Definitions.hex_f7.hex_ab.Def_MarkovSA_T3
import Definitions.hex_96.hex_e2.Def_MarkovSA_T31
import Definitions.hex_ba.hex_23.Def_MarkovSA_T32
import Definitions.hex_d3.hex_b8.Def_MarkovSA_T33

import Definitions.hex_a8.hex_7b.Def_MarkovSA_IsNormFun
import Definitions.hex_55.hex_27.Def_MarkovSA_IsSmoothNorm
import Definitions.hex_86.hex_66.Def_MarkovSA_moreauM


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

end Bridge


namespace Bridge

open MeasureTheory MarkovSA Finset

theorem lemma_A_1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (Pr : Measure Ω)
    (P : Matrix 𝒴 𝒴 ℝ) (μ : 𝒴 → ℝ)
    (β A₁ B₁ A₂ B₂ : ℝ) (s : E → ℝ) (L ℓ u θ : ℝ) (hsm : IsSmoothingData s L ℓ u θ β)
    (α : ℕ → ℝ) (hpos : ∀ k, 0 < α k)
    (F : E → 𝒴 → E) (x₀ xstar : E) (Y : ℕ → Ω → 𝒴) (G : Filtration ℕ mΩ) (w : ℕ → Ω → E)
    (hinst : IsSAInstance Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w) :
    ∀ (k : ℕ) (ω : Ω), T1 s θ F μ α (saIter F α x₀ Y w) xstar k ω ≤
      -2 * (1 - β * (Real.sqrt (1 + θ * u ^ 2) / Real.sqrt (1 + θ * ℓ ^ 2))) * α k *
        moreauM s θ (saIter F α x₀ Y w k ω - xstar) := by
  intro k ω
  set e := toEucEquiv E
  set normC := normSeminormPull e
  set normS := normFunSeminormPull e s hsm.1.1
  have hc_def : ∀ z, normC z = 0 → z = 0 := fun z hz => by
    have h0 : e.symm z = 0 := norm_eq_zero.mp hz
    simpa using congrArg e h0
  have hL : 0 < L := hsm.1.2.1
  have hℓ : 0 < ℓ := hsm.2.1
  have hu : 0 < u := hsm.2.2.1
  have hcmp := hsm.2.2.2.1
  have hθ : 0 < θ := hsm.2.2.2.2.1
  have hg := isSmoothWrtNorm_of_isSmoothNorm s L hsm.1
  have hMsm := Papers.arxiv_2102_01567.isSmoothWrtNorm_moreauEnvelope normC normS hθ hL hc_def hg
  have hMeq : moreauM s θ = (Papers.arxiv_2102_01567.moreauEnvelope normC normS θ) ∘ e := by
    ext z; exact (moreauEnvelope_eq_moreauM s hsm.1.1 θ z).symm
  let barF_e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    fun z => e (Fbar F μ (e.symm z))
  have hfix : barF_e (e xstar) = e xstar := by
    dsimp [barF_e]
    rw [ContinuousLinearEquiv.symm_apply_apply, hinst.2.2.1]
  have hcon : ∀ z₁ z₂, normC (barF_e z₁ - barF_e z₂) ≤ β * normC (z₁ - z₂) := by
    intro z₁ z₂
    dsimp [barF_e, normC, normSeminormPull_apply]
    rw [← map_sub, ContinuousLinearEquiv.symm_apply_apply, map_sub]
    exact hinst.2.1.2.2 (e.symm z₁) (e.symm z₂)
  have hmul := Papers.arxiv_2102_01567.mul_inner_gradient_moreauEnvelope_le normC normS hθ hL hℓ hu
    (hpos k).le hc_def (fun z => (hcmp (e.symm z)).1) (fun z => (hcmp (e.symm z)).2) hg
    hfix hcon (e (saIter F α x₀ Y w k ω))
  have hf : HasFDerivAt (moreauM s θ)
      (fderiv ℝ (Papers.arxiv_2102_01567.moreauEnvelope normC normS θ)
        (e (saIter F α x₀ Y w k ω - xstar)) ∘L e.toContinuousLinearMap)
      (saIter F α x₀ Y w k ω - xstar) := by
    rw [hMeq]
    exact (hMsm.2.1 (e (saIter F α x₀ Y w k ω - xstar))).hasFDerivAt.comp _ e.hasFDerivAt
  have hgrad : T1 s θ F μ α (saIter F α x₀ Y w) xstar k ω =
      α k * inner ℝ (gradient (Papers.arxiv_2102_01567.moreauEnvelope normC normS θ)
        (e (saIter F α x₀ Y w k ω) - e xstar))
        (barF_e (e (saIter F α x₀ Y w k ω)) - e (saIter F α x₀ Y w k ω)) := by
    unfold T1
    rw [hf.fderiv, ContinuousLinearMap.comp_apply, ← toDual_gradient,
      InnerProductSpace.toDual_apply_apply]
    dsimp [barF_e]
    simp [map_sub]
  rw [hgrad, ← moreauEnvelope_eq_moreauM s hsm.1.1 θ (saIter F α x₀ Y w k ω - xstar), map_sub]
  exact hmul

-- Finite-window pathwise drift helper
lemma pathwise_window_drift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] {Ω : Type*}
    (F : E → 𝒴 → E) (x₀ : E) (Y : ℕ → Ω → 𝒴) (w : ℕ → Ω → E)
    (α : ℕ → ℝ) (A₁ B₁ A₂ B₂ : ℝ)
    (hF : Assumption21 F A₁ B₁) (hA₂ : 0 < A₂) (hB₂ : 0 < B₂)
    (hα : ∀ k, 0 ≤ α k) (ω : Ω)
    (hw : ∀ k, ‖w k ω‖ ≤ A₂ * ‖saIter F α x₀ Y w k ω‖ + B₂)
    {k₁ k₂ : ℕ} (hk₁₂ : k₁ ≤ k₂) (hwin : winSum α k₁ k₂ ≤ 1 / (4 * Aconst A₁ A₂)) :
    ∀ k ∈ Finset.Icc k₁ k₂,
      ‖saIter F α x₀ Y w k ω - saIter F α x₀ Y w k₁ ω‖ ≤
        2 * winSum α k₁ k₂ * (Aconst A₁ A₂ * ‖saIter F α x₀ Y w k₁ ω‖ + Bconst B₁ B₂) ∧
      ‖saIter F α x₀ Y w k ω - saIter F α x₀ Y w k₁ ω‖ ≤
        4 * winSum α k₁ k₂ * (Aconst A₁ A₂ * ‖saIter F α x₀ Y w k₂ ω‖ + Bconst B₁ B₂) := by
  let x := fun m => saIter F α x₀ Y w m ω
  let A := Aconst A₁ A₂
  let B := Bconst B₁ B₂
  have hA₁ : 0 < A₁ := hF.1
  have hB₁ : 0 < B₁ := hF.2.1
  have hA : 0 < A := by dsimp [A, Aconst]; linarith
  have hB : 0 < B := by dsimp [B, Bconst]; linarith
  have hF_norm : ∀ z y, ‖F z y‖ ≤ A₁ * ‖z‖ + B₁ := fun z y => by
    have h1 := norm_add_le (F z y - F 0 y) (F 0 y)
    rw [sub_add_cancel] at h1
    have h2 := hF.2.2.1 z 0 y
    rw [sub_zero] at h2
    linarith [hF.2.2.2 y]
  have hstep : ∀ j, ‖x (j + 1) - x j‖ ≤ α j * (A * ‖x j‖ + B) := fun j => by
    dsimp only [x]
    simp only [saIter, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hα j)]
    refine mul_le_mul_of_nonneg_left ?_ (hα j)
    have h1 := norm_add_le (F (x j) (Y j ω) - x j) (w j ω)
    have h2 := norm_sub_le (F (x j) (Y j ω)) (x j)
    dsimp [A, B, Aconst, Bconst]
    rw [add_mul, add_mul, one_mul]
    linarith [hF_norm (x j) (Y j ω), hw j]
  have hwin_le : ∀ m, k₁ ≤ m → m ≤ k₂ →
      ‖x m‖ ≤ (1 + 2 * A * winSum α k₁ m) * ‖x k₁‖ + 2 * B * winSum α k₁ m := by
    have hX₀ : 0 ≤ ‖x k₁‖ + B / A := add_nonneg (norm_nonneg _) (div_nonneg hB.le hA.le)
    suffices h : ∀ m, k₁ ≤ m → m ≤ k₂ →
        ‖x m‖ + B / A ≤ (1 + 2 * A * winSum α k₁ m) * (‖x k₁‖ + B / A) by
      intro m hm₁ hm₂
      have heq : (1 + 2 * A * winSum α k₁ m) * (‖x k₁‖ + B / A) - B / A =
          (1 + 2 * A * winSum α k₁ m) * ‖x k₁‖ + 2 * B * winSum α k₁ m := by
        field_simp [hA.ne']; ring
      linarith [h m hm₁ hm₂]
    intro m hm₁ hm₂
    induction m, hm₁ using Nat.le_induction with
    | base => simp [winSum]
    | succ j hj₁ ih =>
      have hj_lt := Nat.lt_of_succ_le hm₂
      have hrec : ‖x (j + 1)‖ + B / A ≤ (1 + A * α j) * (‖x j‖ + B / A) := by
        have htri := norm_add_le (x j) (x (j + 1) - x j)
        rw [add_sub_cancel] at htri
        rw [show (1 + A * α j) * (‖x j‖ + B / A) =
            ‖x j‖ + α j * (A * ‖x j‖ + B) + B / A by field_simp [hA.ne']; ring]
        linarith [hstep j]
      have hsum_j : winSum α k₁ j ≤ winSum α k₁ k₂ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hj_lt.le)
          (fun _ _ _ => hα _)
      have h2AS : 2 * A * winSum α k₁ j ≤ 1 := by
        linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 4 * A)).mp (hsum_j.trans hwin)]
      have hprod : (1 + A * α j) * (1 + 2 * A * winSum α k₁ j) ≤
          1 + 2 * A * winSum α k₁ (j + 1) := by
        dsimp only [winSum] at h2AS ⊢
        rw [Finset.sum_Ico_succ_top hj₁]
        nlinarith [mul_nonneg hA.le (hα j)]
      have h1a : 0 ≤ 1 + A * α j := by linarith [mul_nonneg hA.le (hα j)]
      exact hrec.trans ((mul_le_mul_of_nonneg_left (ih hj_lt.le) h1a).trans
        ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right hprod hX₀)))
  have htwo : ∀ k, k₁ ≤ k → k ≤ k₂ →
      ‖x k - x k₁‖ ≤ 2 * winSum α k₁ k₂ * (A * ‖x k₁‖ + B) := by
    intro k hk₁ hk₂
    have hM₀ : 0 ≤ A * ‖x k₁‖ + B := add_nonneg (mul_nonneg hA.le (norm_nonneg _)) hB.le
    suffices h : ∀ m, k₁ ≤ m → m ≤ k₂ →
        ‖x m - x k₁‖ ≤ 2 * winSum α k₁ m * (A * ‖x k₁‖ + B) by
      refine (h k hk₁ hk₂).trans ?_
      gcongr
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hk₂)
        (fun _ _ _ => hα _)
    intro m hm₁ hm₂
    induction m, hm₁ using Nat.le_induction with
    | base => simp [winSum]
    | succ j hj₁ ih =>
      have hj_lt := Nat.lt_of_succ_le hm₂
      have hxj := hwin_le j hj₁ hj_lt.le
      have hsum_j : winSum α k₁ j ≤ winSum α k₁ k₂ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hj_lt.le)
          (fun _ _ _ => hα _)
      have h2AS : 2 * A * winSum α k₁ j ≤ 1 := by
        linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 4 * A)).mp (hsum_j.trans hwin)]
      have hAB_j : A * ‖x j‖ + B ≤ 2 * (A * ‖x k₁‖ + B) := by
        have hsum_nn : 0 ≤ winSum α k₁ j := Finset.sum_nonneg fun _ _ => hα _
        have h4AB : 4 * winSum α k₁ j * B ≤ B / A := by
          rw [le_div_iff₀ hA]
          nlinarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 4 * A)).mp (hsum_j.trans hwin)]
        have h1 : A * ‖x j‖ ≤ A * ((1 + 2 * A * winSum α k₁ j) * ‖x k₁‖ + 2 * B * winSum α k₁ j) :=
          mul_le_mul_of_nonneg_left hxj hA.le
        have h2 : A * ((1 + 2 * A * winSum α k₁ j) * ‖x k₁‖ + 2 * B * winSum α k₁ j) =
            (1 + 2 * A * winSum α k₁ j) * (A * ‖x k₁‖) + 2 * A * winSum α k₁ j * B := by ring
        have h3 : (1 + 2 * A * winSum α k₁ j) * (A * ‖x k₁‖) ≤ 2 * (A * ‖x k₁‖) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hA.le (norm_nonneg _))
        have h4 : 2 * A * winSum α k₁ j * B ≤ B := by nlinarith
        linarith
      have htri := norm_add_le (x j - x k₁) (x (j + 1) - x j)
      rw [show (x j - x k₁) + (x (j + 1) - x j) = x (j + 1) - x k₁ by abel] at htri
      have hsj := (hstep j).trans (mul_le_mul_of_nonneg_left hAB_j (hα j))
      rw [winSum, Finset.sum_Ico_succ_top hj₁]
      change ‖x (j + 1) - x k₁‖ ≤ 2 * (winSum α k₁ j + α j) * (A * ‖x k₁‖ + B)
      linarith [ih hj_lt.le]
  have h1k2 := htwo k₂ hk₁₂ le_rfl
  have h4A : 2 * A * winSum α k₁ k₂ ≤ 1 / 2 := by
    linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 4 * A)).mp hwin]
  have hxk1 : A * ‖x k₁‖ + B ≤ 2 * (A * ‖x k₂‖ + B) := by
    have htr : ‖x k₁‖ ≤ ‖x k₂ - x k₁‖ + ‖x k₂‖ := by
      have h0 := norm_add_le (x k₁ - x k₂) (x k₂)
      rw [sub_add_cancel, norm_sub_rev] at h0
      exact h0
    have hAx : A * ‖x k₁‖ ≤ (1 / 2) * (A * ‖x k₁‖ + B) + A * ‖x k₂‖ := by
      have hAm : A * ‖x k₂ - x k₁‖ ≤ 2 * A * winSum α k₁ k₂ * (A * ‖x k₁‖ + B) := by
        linarith [mul_le_mul_of_nonneg_left h1k2 hA.le]
      have hM₀ : 0 ≤ A * ‖x k₁‖ + B := add_nonneg (mul_nonneg hA.le (norm_nonneg _)) hB.le
      nlinarith [mul_le_mul_of_nonneg_left htr hA.le, mul_le_mul_of_nonneg_right h4A hM₀]
    linarith
  intro k hk
  rw [Finset.mem_Icc] at hk
  have hk2 := htwo k hk.1 hk.2
  refine ⟨hk2, hk2.trans ?_⟩
  have hwin_nn : 0 ≤ winSum α k₁ k₂ := Finset.sum_nonneg fun _ _ => hα _
  nlinarith

theorem lemma_A_2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (Pr : Measure Ω)
    (P : Matrix 𝒴 𝒴 ℝ) (μ : 𝒴 → ℝ)
    (β A₁ B₁ A₂ B₂ : ℝ)
    (α : ℕ → ℝ) (hpos : ∀ k, 0 < α k)
    (F : E → 𝒴 → E) (x₀ xstar : E) (Y : ℕ → Ω → 𝒴) (G : Filtration ℕ mΩ) (w : ℕ → Ω → E)
    (hinst : IsSAInstance Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w)
    (k₁ k₂ : ℕ) (hk : k₁ ≤ k₂) (hwin : winSum α k₁ k₂ ≤ 1 / (4 * Aconst A₁ A₂)) :
    ∀ᵐ ω ∂Pr, ∀ k ∈ Finset.Icc k₁ k₂,
      ‖saIter F α x₀ Y w k ω - saIter F α x₀ Y w k₁ ω‖ ≤
        2 * winSum α k₁ k₂ * (Aconst A₁ A₂ * ‖saIter F α x₀ Y w k₁ ω‖ + Bconst B₁ B₂) ∧
      ‖saIter F α x₀ Y w k ω - saIter F α x₀ Y w k₁ ω‖ ≤
        4 * winSum α k₁ k₂ * (Aconst A₁ A₂ * ‖saIter F α x₀ Y w k₂ ω‖ + Bconst B₁ B₂) := by
  have hae : ∀ᵐ ω ∂Pr, ∀ k, ‖w k ω‖ ≤ A₂ * ‖saIter F α x₀ Y w k ω‖ + B₂ :=
    ae_all_iff.mpr hinst.2.2.2.2.2.2.2.2.2
  filter_upwards [hae] with ω hω
  exact pathwise_window_drift F x₀ Y w α A₁ B₁ A₂ B₂ hinst.1 hinst.2.2.2.2.2.1
    hinst.2.2.2.2.2.2.1 (fun j => (hpos j).le) ω hω hk hwin

theorem corollary_A_2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (Pr : Measure Ω)
    (P : Matrix 𝒴 𝒴 ℝ) (μ : 𝒴 → ℝ)
    (β A₁ B₁ A₂ B₂ : ℝ)
    (α : ℕ → ℝ) (hpos : ∀ k, 0 < α k)
    (F : E → 𝒴 → E) (x₀ xstar : E) (Y : ℕ → Ω → 𝒴) (G : Filtration ℕ mΩ) (w : ℕ → Ω → E)
    (hinst : IsSAInstance Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w)
    (k₁ k₂ : ℕ) (hk : k₁ ≤ k₂) (hwin : winSum α k₁ k₂ ≤ 1 / (4 * Aconst A₁ A₂)) :
    ∀ᵐ ω ∂Pr, ∀ k ∈ Finset.Icc k₁ k₂,
      ‖saIter F α x₀ Y w k ω - saIter F α x₀ Y w k₁ ω‖ ≤
        max ‖saIter F α x₀ Y w k₁ ω‖ ‖saIter F α x₀ Y w k₂ ω‖ + Bconst B₁ B₂ / Aconst A₁ A₂ := by
  have hA₁ : 0 < A₁ := hinst.1.1
  have hA₂ : 0 < A₂ := hinst.2.2.2.2.2.1
  have hA : 0 < Aconst A₁ A₂ := by dsimp [Aconst]; linarith
  have hB₁ : 0 < B₁ := hinst.1.2.1
  have hB₂ : 0 < B₂ := hinst.2.2.2.2.2.2.1
  have hB : 0 ≤ Bconst B₁ B₂ := by dsimp [Bconst]; linarith
  filter_upwards [lemma_A_2 Pr P μ β A₁ B₁ A₂ B₂ α hpos F x₀ xstar Y G w hinst k₁ k₂ hk hwin]
    with ω hω k hk_mem
  have h2 := (hω k hk_mem).1
  have hle1 : 2 * winSum α k₁ k₂ * (Aconst A₁ A₂ * ‖saIter F α x₀ Y w k₁ ω‖ + Bconst B₁ B₂) ≤
      ‖saIter F α x₀ Y w k₁ ω‖ + Bconst B₁ B₂ / Aconst A₁ A₂ := by
    have h4 : 4 * Aconst A₁ A₂ * winSum α k₁ k₂ ≤ 1 := by
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * Aconst A₁ A₂)).mp hwin
    have hw_nn : 0 ≤ winSum α k₁ k₂ := Finset.sum_nonneg fun _ _ => (hpos _).le
    have h1a : 2 * winSum α k₁ k₂ * Aconst A₁ A₂ ≤ 1 := by linarith
    have h2b : 2 * winSum α k₁ k₂ * Bconst B₁ B₂ ≤ Bconst B₁ B₂ / Aconst A₁ A₂ := by
      rw [le_div_iff₀ hA]
      nlinarith
    nlinarith [norm_nonneg (saIter F α x₀ Y w k₁ ω)]
  exact h2.trans (hle1.trans (by gcongr; exact le_max_left _ _))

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


namespace MarkovSAGroup2

open Filter Finset
open scoped Topology
open MarkovSA MarkovMixing

/-! ### Part 1: Mixing-time bounds from `Assumption23` -/

lemma mixingTime_le_of_le {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    {P : Matrix 𝒴 𝒴 ℝ} {μ : 𝒴 → ℝ} {k : ℕ} {δ : ℝ}
    (hk : distStationary P μ k ≤ δ) : mixingTime P μ δ ≤ k :=
  Nat.sInf_le hk

lemma distStationary_mixingTime_le {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    {P : Matrix 𝒴 𝒴 ℝ} {μ : 𝒴 → ℝ} {C σ : ℝ} (hchain : Assumption23 P μ C σ)
    {δ : ℝ} (hδ : 0 < δ) : distStationary P μ (mixingTime P μ δ) ≤ δ := by
  have hC := hchain.2.2.1
  have hσ0 := hchain.2.2.2.1
  have hσ1 := hchain.2.2.2.2.1
  have hdec := hchain.2.2.2.2.2
  have ht : Tendsto (fun k : ℕ => C * σ ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hσ0.le hσ1).const_mul C
  obtain ⟨k, hk⟩ := ((tendsto_order.mp ht).2 δ hδ).exists
  have hne : {t : ℕ | distStationary P μ t ≤ δ}.Nonempty := ⟨k, (hdec k).trans hk.le⟩
  exact Nat.sInf_mem hne

lemma mixingTime_antitone_on {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    {P : Matrix 𝒴 𝒴 ℝ} {μ : 𝒴 → ℝ} {C σ : ℝ} (hchain : Assumption23 P μ C σ)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hle : δ₁ ≤ δ₂) :
    mixingTime P μ δ₂ ≤ mixingTime P μ δ₁ :=
  mixingTime_le_of_le ((distStationary_mixingTime_le hchain hδ₁).trans hle)

lemma mixingTime_le_max_log {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    {P : Matrix 𝒴 𝒴 ℝ} {μ : 𝒴 → ℝ} {C σ : ℝ} (hchain : Assumption23 P μ C σ)
    {δ : ℝ} (hδ : 0 < δ) :
    (mixingTime P μ δ : ℝ) ≤ max 0 ((Real.log (1 / δ) + Real.log (C / σ)) / Real.log (1 / σ)) := by
  have hC := hchain.2.2.1
  have hσ0 := hchain.2.2.2.1
  have hσ1 := hchain.2.2.2.2.1
  have hdec := hchain.2.2.2.2.2
  have hlogσ : 0 < Real.log (1 / σ) := Real.log_pos (one_lt_one_div hσ0 hσ1)
  by_cases hδC : C ≤ δ
  · have h0 := mixingTime_le_of_le ((hdec 0).trans (by simpa using hδC))
    simp [Nat.eq_zero_of_le_zero h0]
  · push Not at hδC
    set x : ℝ := (Real.log (1 / δ) + Real.log C) / Real.log (1 / σ)
    have hx_pos : 0 < x := div_pos (by
      rw [← Real.log_mul (by positivity) hC.ne', one_div_mul_eq_div]
      exact Real.log_pos ((one_lt_div hδ).mpr hδC)) hlogσ
    have hk_le : mixingTime P μ δ ≤ ⌈x⌉₊ := by
      refine mixingTime_le_of_le ((hdec ⌈x⌉₊).trans ?_)
      have hmul := (div_le_iff₀ hlogσ).mp (Nat.le_ceil x)
      rw [one_div, Real.log_inv, one_div, Real.log_inv] at hmul
      have hexp := Real.exp_le_exp.mpr
        (show Real.log C + (⌈x⌉₊ : ℝ) * Real.log σ ≤ Real.log δ by linarith)
      rwa [Real.exp_add, Real.exp_log hC, Real.exp_nat_mul, Real.exp_log hσ0, Real.exp_log hδ]
        at hexp
    refine le_max_of_le_right
      ((Nat.cast_le.mpr hk_le).trans ((Nat.ceil_lt_add_one hx_pos.le).le.trans_eq ?_))
    rw [div_add_one hlogσ.ne', add_assoc, ← Real.log_mul hC.ne' (by positivity), mul_one_div]

lemma mixingTime_le_log_of_le_div {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    {P : Matrix 𝒴 𝒴 ℝ} {μ : 𝒴 → ℝ} {C σ : ℝ} (hchain : Assumption23 P μ C σ)
    {δ : ℝ} (hδ : 0 < δ) (hδC : δ ≤ C / σ) :
    (mixingTime P μ δ : ℝ) ≤ (Real.log (1 / δ) + Real.log (C / σ)) / Real.log (1 / σ) := by
  have hC := hchain.2.2.1
  have hσ0 := hchain.2.2.2.1
  have hσ1 := hchain.2.2.2.2.1
  have hrhs : 0 ≤ (Real.log (1 / δ) + Real.log (C / σ)) / Real.log (1 / σ) := by
    refine div_nonneg ?_ (Real.log_pos (one_lt_one_div hσ0 hσ1)).le
    rw [← Real.log_mul (by positivity) (by positivity), one_div_mul_eq_div]
    exact Real.log_nonneg ((one_le_div hδ).mpr hδC)
  exact (mixingTime_le_max_log hchain hδ).trans (max_eq_right hrhs).le

lemma tendsto_mul_mixingTime_nhdsGT_zero {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    {P : Matrix 𝒴 𝒴 ℝ} {μ : 𝒴 → ℝ} {C σ : ℝ} (hchain : Assumption23 P μ C σ) :
    Tendsto (fun δ : ℝ => δ * (mixingTime P μ δ : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  have hC := hchain.2.2.1
  have hσ0 := hchain.2.2.2.1
  have hσ1 := hchain.2.2.2.2.1
  set g : ℝ → ℝ := fun δ => (-(δ * Real.log δ) + δ * Real.log (C / σ)) / Real.log (1 / σ)
  have hg : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have hm := (Real.continuous_mul_log.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have hi := (continuous_id.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [g] using (hm.neg.add (hi.mul_const (Real.log (C / σ)))).div_const (Real.log (1 / σ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    exact mul_nonneg hδ.le (Nat.cast_nonneg _)
  · filter_upwards [Ioo_mem_nhdsGT (div_pos hC hσ0)] with δ ⟨hδ0, hδC⟩
    exact (mul_le_mul_of_nonneg_left (mixingTime_le_log_of_le_div hchain hδ0 hδC.le) hδ0.le).trans_eq
      (by simp only [g, one_div, Real.log_inv]; ring)

lemma half_le_distStationary_zero {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] [Nontrivial 𝒴]
    (P : Matrix 𝒴 𝒴 ℝ) {μ : 𝒴 → ℝ} (hμ : IsDist μ) :
    (1 / 2 : ℝ) ≤ distStationary P μ 0 := by
  have hsingle (y : 𝒴) : 1 - μ y ≤ tvDist (rowDist P 0 y) μ := by
    have hpow : rowDist P 0 y = fun z => if y = z then (1 : ℝ) else 0 := by
      ext z; simp [rowDist, pow_zero, Matrix.one_apply]
    have hbdd : BddAbove (Set.range fun A : Finset 𝒴 => |∑ x ∈ A, rowDist P 0 y x - ∑ x ∈ A, μ x|) :=
      Set.Finite.bddAbove (Set.finite_range _)
    have hle := le_ciSup hbdd {y}
    have hval : |∑ x ∈ ({y} : Finset 𝒴), rowDist P 0 y x - ∑ x ∈ ({y} : Finset 𝒴), μ x| = 1 - μ y := by
      simp only [Finset.sum_singleton, hpow, ↓reduceIte]
      have hμ_le : μ y ≤ 1 := by
        rw [← hμ.2]
        exact Finset.single_le_sum (fun x _ => hμ.1 x) (Finset.mem_univ y)
      exact abs_of_nonneg (sub_nonneg.mpr hμ_le)
    rw [hval] at hle
    exact hle
  obtain ⟨y₁, y₂, hne⟩ := exists_pair_ne 𝒴
  have hpair : μ y₁ + μ y₂ ≤ 1 := by
    rw [← hμ.2, ← Finset.sum_pair hne]
    exact Finset.sum_le_univ_sum_of_nonneg hμ.1
  have hbdd_dist : BddAbove (Set.range fun x : 𝒴 => tvDist (rowDist P 0 x) μ) :=
    Set.Finite.bddAbove (Set.finite_range _)
  by_cases h1 : μ y₁ ≤ 1 / 2
  · exact (by linarith [hsingle y₁] : (1 / 2 : ℝ) ≤ _).trans (le_ciSup hbdd_dist y₁)
  · exact (by linarith [hsingle y₂] : (1 / 2 : ℝ) ≤ _).trans (le_ciSup hbdd_dist y₂)

lemma one_le_mixingTime {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] [Nontrivial 𝒴]
    {P : Matrix 𝒴 𝒴 ℝ} {μ : 𝒴 → ℝ} {C σ : ℝ} (hchain : Assumption23 P μ C σ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 1 / 2) : 1 ≤ mixingTime P μ δ := by
  by_contra! hlt
  have h0 : mixingTime P μ δ = 0 := Nat.lt_one_iff.mp hlt
  have h1 := distStationary_mixingTime_le hchain hδ0
  rw [h0] at h1
  linarith [half_le_distStationary_zero P hchain.2.1.1]

lemma polyStep_pos {a h : ℝ} (ha : 0 < a) (hh : 0 < h) (ξ : ℝ) (k : ℕ) :
    0 < polyStep a h ξ k :=
  div_pos ha (Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) hh) ξ)

lemma polyStep_antitone {a h ξ : ℝ} (ha : 0 ≤ a) (hh : 0 < h) (hξ : 0 ≤ ξ) :
    Antitone (polyStep a h ξ) := fun k₁ k₂ hk => by
  have hk₁ : 0 < (k₁ : ℝ) + h := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k₁) hh
  exact div_le_div_of_nonneg_left ha (Real.rpow_pos_of_pos hk₁ ξ)
    (Real.rpow_le_rpow hk₁.le (by linarith [(Nat.cast_le.mpr hk : (k₁ : ℝ) ≤ k₂)]) hξ)

lemma le_winSum_of_antitone {α : ℕ → ℝ} (hα0 : ∀ j, 0 ≤ α j) (hanti : Antitone α)
    {t k : ℕ} (ht1 : 1 ≤ t) (htk : t ≤ k) : α k ≤ winSum α (k - t) k := by
  rw [winSum]
  exact (hanti (Nat.sub_le k 1)).trans
    (Finset.single_le_sum (fun j _ => hα0 j) (by rw [Finset.mem_Ico]; omega))

lemma winSum_le_mul_of_antitone {α : ℕ → ℝ} (hanti : Antitone α) {t k : ℕ} (htk : t ≤ k) :
    winSum α (k - t) k ≤ (t : ℝ) * α (k - t) := by
  rw [winSum]
  refine (Finset.sum_le_sum fun j hj => hanti (Finset.mem_Ico.mp hj).1).trans_eq ?_
  rw [Finset.sum_const, Nat.card_Ico, Nat.sub_sub_self htk, nsmul_eq_mul]

lemma phi2_pos_of_smoothing {β ℓ u θ : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : E → ℝ} {L : ℝ} (hsm : IsSmoothingData s L ℓ u θ β) :
    0 < phi2 β ℓ u θ := by
  rw [phi2, phi1, sub_pos]
  have hlt : β ^ 2 < (1 + θ * ℓ ^ 2) / (1 + θ * u ^ 2) := hsm.2.2.2.2.2
  have _hℓ : 0 < ℓ := hsm.2.1
  have _hu : 0 < u := hsm.2.2.1
  have _hθ : 0 < θ := hsm.2.2.2.2.1
  have hinv : (1 + θ * u ^ 2) / (1 + θ * ℓ ^ 2) > 0 := by positivity
  have hsqrt_pos : 0 < Real.sqrt ((1 + θ * u ^ 2) / (1 + θ * ℓ ^ 2)) :=
    Real.sqrt_pos.mpr hinv
  have hmul : β ^ 2 * ((1 + θ * u ^ 2) / (1 + θ * ℓ ^ 2)) < 1 := by
    have h1 : 0 < (1 + θ * u ^ 2) / (1 + θ * ℓ ^ 2) := hinv
    have h2 : (1 + θ * ℓ ^ 2) / (1 + θ * u ^ 2) * ((1 + θ * u ^ 2) / (1 + θ * ℓ ^ 2)) = 1 := by
      field_simp [(by positivity : 1 + θ * ℓ ^ 2 ≠ 0), (by positivity : 1 + θ * u ^ 2 ≠ 0)]
    nlinarith
  have hsq : (β * Real.sqrt ((1 + θ * u ^ 2) / (1 + θ * ℓ ^ 2))) ^ 2 < 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hinv.le, one_pow]
    exact hmul
  rcases le_or_gt (β * Real.sqrt ((1 + θ * u ^ 2) / (1 + θ * ℓ ^ 2))) 0 with hle | hgt
  · linarith
  · exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hsq

lemma phi3_pos_of_smoothing {β ℓ u θ : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : E → ℝ} {L : ℝ} (hsm : IsSmoothingData s L ℓ u θ β) :
    0 < phi3 L ℓ u θ := by
  have hL : 0 < L := hsm.1.2.1
  have _hℓ : 0 < ℓ := hsm.2.1
  have _hu : 0 < u := hsm.2.2.1
  have _hθ : 0 < θ := hsm.2.2.2.2.1
  rw [phi3]
  positivity

lemma exists_polyStep_threshold {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] [Nontrivial 𝒴]
    {P : Matrix 𝒴 𝒴 ℝ} {μ : 𝒴 → ℝ} {C σ : ℝ} (hchain : Assumption23 P μ C σ)
    {φ₂ φ₃ A : ℝ} (hφ₂ : 0 < φ₂) (hφ₃ : 0 < φ₃) (hA : 0 < A)
    {a ξ : ℝ} (ha : 0 < a) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    ∃ hbar > 0, ∀ h ≥ hbar, Admissible P μ φ₂ φ₃ A a ξ h := by
  set M : ℝ := min (φ₂ / (φ₃ * A ^ 2)) (1 / (4 * A))
  have hM : 0 < M := lt_min (by positivity) (by positivity)
  have hδ0 : Tendsto (fun u : ℝ => a / u ^ ξ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hξ0)
  have hδ_tend : Tendsto (fun u : ℝ => a / u ^ ξ) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδ0
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
          exact div_pos ha (Real.rpow_pos_of_pos hu ξ))
  have hm_tend : Tendsto (fun δ : ℝ => max (δ * (mixingTime P μ δ : ℝ)) δ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_mul_mixingTime_nhdsGT_zero hchain).max
      ((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds)
  obtain ⟨h_bar, h_ev⟩ := Filter.eventually_atTop.mp
    (((tendsto_order.mp (hm_tend.comp hδ_tend)).2 (min (M / 2) (a / 2))
      (lt_min (half_pos hM) (half_pos ha))).and
      (((tendsto_order.mp hδ0).2 (1 / 2) (by norm_num)).and (eventually_ge_atTop (2 : ℝ))))
  let h0 : ℝ := if ξ < 1 then max (max h_bar 2) ((2 * ξ / (φ₂ * a)) ^ (1 / (1 - ξ)))
    else max h_bar 2
  have hh0_pos : 0 < h0 := by
    dsimp [h0]
    split_ifs <;> positivity
  refine ⟨h0, hh0_pos, fun h hh => ?_⟩
  have hge_hb : max h_bar 2 ≤ h := by
    dsimp [h0] at hh
    split_ifs at hh
    · exact (le_max_left _ _).trans hh
    · exact hh
  have hh_pos : 0 < h := by linarith [le_max_right h_bar 2]
  have hkey (k : ℕ) :
      polyStep a h ξ k * ((max (mixingTime P μ (polyStep a h ξ k)) 1 : ℕ) : ℝ) ≤
        min (M / 2) (a / 2) ∧
      ((max (mixingTime P μ (polyStep a h ξ k)) 1 : ℕ) : ℝ) ≤ ((k : ℝ) + h) / 2 := by
    obtain ⟨hlt, _, _⟩ := h_ev ((k : ℝ) + h)
      ((le_max_left h_bar 2).trans (hge_hb.trans (by linarith [Nat.cast_nonneg (α := ℝ) k])))
    have hδ_pos : 0 < polyStep a h ξ k := polyStep_pos ha hh_pos ξ k
    have hprod : polyStep a h ξ k *
        ((max (mixingTime P μ (polyStep a h ξ k)) 1 : ℕ) : ℝ) ≤ min (M / 2) (a / 2) := by
      rw [Nat.cast_max, Nat.cast_one, mul_max_of_nonneg _ _ hδ_pos.le, mul_one]
      exact hlt.le
    have h1 := hprod.trans (min_le_right _ _)
    have hux : ((k : ℝ) + h) ^ ξ ≤ (k : ℝ) + h := by
      have hge2 : (2 : ℝ) ≤ (k : ℝ) + h := by
        linarith [le_max_right h_bar 2, Nat.cast_nonneg (α := ℝ) k]
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) hξ1
    nth_rw 1 [polyStep] at h1
    rw [div_mul_eq_mul_div, div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) ξ)] at h1
    exact ⟨hprod, by nlinarith⟩
  have hratio (k t : ℕ) (ht_max : t ≤ max (mixingTime P μ (polyStep a h ξ k)) 1)
      (htk : t ≤ k) : polyStep a h ξ (k - t) ≤ 2 * polyStep a h ξ k := by
    have hu_pos : 0 < (k : ℝ) + h := add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) hh_pos
    have hsub_ge : ((k : ℝ) + h) / 2 ≤ ((k - t : ℕ) : ℝ) + h := by
      rw [Nat.cast_sub htk]; linarith [(Nat.cast_le.mpr ht_max).trans (hkey k).2]
    refine (div_le_div_of_nonneg_left ha.le (Real.rpow_pos_of_pos (half_pos hu_pos) ξ)
      (Real.rpow_le_rpow (half_pos hu_pos).le hsub_ge hξ0.le)).trans ?_
    rw [Real.div_rpow hu_pos.le (by norm_num : (0 : ℝ) ≤ 2), div_div_eq_mul_div, mul_comm,
      mul_div_assoc, ← polyStep]
    refine mul_le_mul_of_nonneg_right ?_ (polyStep_pos ha hh_pos ξ k).le
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hξ1
  have hα0_lt : polyStep a h ξ 0 < 1 / 2 := by
    have h0_ev := (h_ev h ((le_max_left h_bar 2).trans hge_hb)).2.1
    simpa [polyStep] using h0_ev
  have ht1 : ∀ k, 1 ≤ stepMix P μ (polyStep a h ξ) k := fun k => by
    have hk_pos : 0 < polyStep a h ξ k := polyStep_pos ha hh_pos ξ k
    have hk_lt : polyStep a h ξ k < 1 / 2 :=
      (polyStep_antitone ha.le hh_pos hξ0.le (Nat.zero_le k)).trans_lt hα0_lt
    exact one_le_mixingTime hchain hk_pos hk_lt
  refine ⟨⟨polyStep_antitone ha.le hh_pos hξ0.le, fun k htk => ?_⟩, ht1,
    fun k htk => hratio k _ (le_max_left _ _) htk, fun hξ_lt => ?_⟩
  · set tm : ℕ := max (mixingTime P μ (polyStep a h ξ k)) 1
    have htk' : mixingTime P μ (polyStep a h ξ k) ≤ k := htk
    have htm_eq : tm = stepMix P μ (polyStep a h ξ) k := max_eq_left (ht1 k)
    have htm_le_k : tm ≤ k := by rw [htm_eq]; exact htk'
    have hkey1 : polyStep a h ξ k * (tm : ℝ) ≤ M / 2 := (hkey k).1.trans (min_le_left _ _)
    have hw : winSum (polyStep a h ξ) (k - tm) k ≤ M :=
      (winSum_le_mul_of_antitone (polyStep_antitone ha.le hh_pos hξ0.le) htm_le_k).trans
        ((mul_le_mul_of_nonneg_left (hratio k tm le_rfl htm_le_k) (Nat.cast_nonneg _)).trans
          (by linarith))
    rwa [htm_eq] at hw
  · dsimp [h0] at hh
    rw [if_pos hξ_lt] at hh
    exact (le_max_right _ _).trans hh

theorem thresholds_exist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] [Nontrivial 𝒴]
    (P : Matrix 𝒴 𝒴 ℝ) (μ : 𝒴 → ℝ) (C σ : ℝ) (hchain : Assumption23 P μ C σ)
    (β A₁ A₂ : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (s : E → ℝ) (L ℓ u θ : ℝ) (hsm : IsSmoothingData s L ℓ u θ β) :
    (∀ δ : ℝ, 0 < δ → δ ≤ C / σ →
      (MarkovMixing.mixingTime P μ δ : ℝ) ≤ (Real.log (1 / δ) + Real.log (C / σ)) / Real.log (1 / σ)) ∧
    (∃ αbar : ℝ, 0 < αbar ∧ αbar < 1 ∧ ∀ a : ℝ, 0 < a → a < αbar →
      a * (MarkovMixing.mixingTime P μ a : ℝ) ≤ min (phi2 β ℓ u θ / (phi3 L ℓ u θ * Aconst A₁ A₂ ^ 2)) (1 / (4 * Aconst A₁ A₂))) ∧
    (∀ a : ℝ, 0 < a → ∃ hbar : ℝ, 0 < hbar ∧ ∀ h : ℝ, hbar ≤ h → Admissible P μ (phi2 β ℓ u θ) (phi3 L ℓ u θ) (Aconst A₁ A₂) a 1 h) ∧
    (∀ ξ : ℝ, 0 < ξ → ξ < 1 → ∀ a : ℝ, 0 < a →
      ∃ hbar : ℝ, 0 < hbar ∧ ∀ h : ℝ, hbar ≤ h → Admissible P μ (phi2 β ℓ u θ) (phi3 L ℓ u θ) (Aconst A₁ A₂) a ξ h) := by
  have hφ₂ : 0 < phi2 β ℓ u θ := phi2_pos_of_smoothing hsm
  have hφ₃ : 0 < phi3 L ℓ u θ := phi3_pos_of_smoothing hsm
  have hA : 0 < Aconst A₁ A₂ := by dsimp [Aconst]; linarith
  refine ⟨fun δ hδ0 hδC => mixingTime_le_log_of_le_div hchain hδ0 hδC, ?_,
    fun a ha => exists_polyStep_threshold hchain hφ₂ hφ₃ hA ha zero_lt_one le_rfl,
    fun ξ hξ0 hξ1 a ha => exists_polyStep_threshold hchain hφ₂ hφ₃ hA ha hξ0 hξ1.le⟩
  set M : ℝ := min (phi2 β ℓ u θ / (phi3 L ℓ u θ * Aconst A₁ A₂ ^ 2)) (1 / (4 * Aconst A₁ A₂))
  have hM : 0 < M := lt_min (by positivity) (by positivity)
  obtain ⟨u0, hu0, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((tendsto_order.mp (tendsto_mul_mixingTime_nhdsGT_zero hchain)).2 M hM)
  refine ⟨min u0 (1 / 2), lt_min hu0 (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    fun a ha0 ha => (hu ⟨ha0, ha.trans_le (min_le_left _ _)⟩).le⟩

/-! ### Part 2: Step-size Unrolling Bounds (`lemma_A_7` and `lemma_A_8`) -/

private lemma rpow_succ_div_bound {x r s c : ℝ} (hx : 0 < x) (hr0 : r ≠ 0)
    (hc : ∀ t ∈ Set.Icc x (x + 1), c ≤ s * t ^ (r - 1)) : c ≤ s * ((x + 1) ^ r - x ^ r) / r := by
  have hg t (ht : t ∈ Set.Icc x (x + 1)) :
      HasDerivAt (fun u => s * (u ^ r / r) - c * u) (s * t ^ (r - 1) - c) t :=
    ((((Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1] : (t : ℝ) ≠ 0))).div_const
      r).congr_deriv (mul_div_cancel_left₀ _ hr0)).const_mul s).sub
      (((hasDerivAt_id t).const_mul c).congr_deriv (mul_one c))
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc x (x + 1))
    (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hg t (interior_subset ht)).deriv]; linarith [hc t (interior_subset ht)])
    (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith)) (by linarith)
  dsimp at hm
  linarith [show s * ((x + 1) ^ r / r) - s * (x ^ r / r) = s * ((x + 1) ^ r - x ^ r) / r by ring]

private lemma log_succ_sub_le {x : ℝ} (hx : 0 < x) : Real.log (x + 1) - Real.log x ≤ 1 / x := by
  rw [← Real.log_div (by positivity) hx.ne']
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by field_simp; ring)

private lemma inv_succ_le_log_sub {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ≤ Real.log (x + 1) - Real.log x := by
  have h := Real.log_le_sub_one_of_pos (show 0 < x / (x + 1) by positivity)
  rw [Real.log_div hx.ne' (by positivity)] at h
  linarith [show x / (x + 1) - 1 = -(1 / (x + 1)) by field_simp; ring]

private lemma prod_one_sub_le_exp_neg_sum {ι' : Type*} (s : Finset ι') {u : ι' → ℝ}
    (hu : ∀ j ∈ s, u j ≤ 1) : ∏ j ∈ s, (1 - u j) ≤ Real.exp (-∑ j ∈ s, u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, neg_add, Real.exp_add]
    exact mul_le_mul (by linarith [Real.add_one_le_exp (-u a)])
      (ih fun j hj => hu j (mem_insert_of_mem hj))
      (prod_nonneg fun j hj => sub_nonneg.mpr (hu j (mem_insert_of_mem hj))) (Real.exp_pos _).le

private lemma sum_Ico_telescope (g : ℕ → ℝ) {K₀ k : ℕ} (hk : K₀ ≤ k) :
    ∑ i ∈ Ico K₀ k, (g (i + 1) - g i) = g k - g K₀ := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih => rw [sum_Ico_succ_top hm, ih]; ring

private lemma prod_one_sub_linear_Ico_pos {p h : ℝ} {K₀ k : ℕ} (hKh : 0 < (K₀ : ℝ) + h)
    (hp : 0 < p) (hk : K₀ ≤ k) (hle : ∀ j ∈ Ico K₀ k, p / ((j : ℝ) + h) ≤ 1) :
    ∏ j ∈ Ico K₀ k, (1 - p / ((j : ℝ) + h)) ≤ (((K₀ : ℝ) + h) / ((k : ℝ) + h)) ^ p := by
  have hkh0 : 0 < (k : ℝ) + h := by linarith [(Nat.cast_le.mpr hk : (K₀ : ℝ) ≤ k)]
  have hsum : Real.log ((k : ℝ) + h) - Real.log ((K₀ : ℝ) + h) ≤ ∑ j ∈ Ico K₀ k, 1 / ((j : ℝ) + h) :=
    (sum_Ico_telescope (fun j : ℕ => Real.log ((j : ℝ) + h)) hk) ▸ sum_le_sum fun j hj => by
      simpa [Nat.cast_add, Nat.cast_one, add_right_comm] using log_succ_sub_le
        (show 0 < (j : ℝ) + h by linarith [(Nat.cast_le.mpr (mem_Ico.mp hj).1 : (K₀ : ℝ) ≤ j)])
  have hmul : ∑ j ∈ Ico K₀ k, p / ((j : ℝ) + h) = p * ∑ j ∈ Ico K₀ k, 1 / ((j : ℝ) + h) := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => div_eq_mul_one_div p _
  refine (prod_one_sub_le_exp_neg_sum _ hle).trans ?_; rw [hmul]
  exact (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hsum hp.le))).trans_eq (by
    rw [Real.rpow_def_of_pos (div_pos hKh hkh0), Real.log_div hKh.ne' hkh0.ne']; congr 1; ring)

private lemma sq_succ_add_div_le_four {h : ℝ} {i : ℕ} (hih : 1 ≤ (i : ℝ) + h) :
    (((i : ℝ) + 1 + h) / ((i : ℝ) + h)) ^ 2 ≤ 4 :=
  (pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith))
    ((div_le_iff₀ (zero_lt_one.trans_le hih)).mpr (show (i : ℝ) + 1 + h ≤ 2 * ((i : ℝ) + h) by
      linarith)) 2).trans_eq (by norm_num)

private lemma sum_linear_le_mul_sum_rpow {α₀ p h κ : ℝ} {K₀ k : ℕ} (hp : 0 < p)
    (hi_pos : ∀ i ∈ Ico K₀ k, 0 < (i : ℝ) + h)
    (hκ : ∀ i ∈ Ico K₀ k, (((i : ℝ) + 1 + h) / ((i : ℝ) + h)) ^ 2 ≤ κ)
    (hle : ∀ j ∈ Ico (K₀ + 1) k, p / ((j : ℝ) + h) ≤ 1) :
    ∑ i ∈ Ico K₀ k, (α₀ ^ 2 / ((i : ℝ) + h) ^ 2) * ∏ j ∈ Ico (i + 1) k, (1 - p / ((j : ℝ) + h)) ≤
      (κ * α₀ ^ 2 / ((k : ℝ) + h) ^ p) * ∑ i ∈ Ico K₀ k, ((i : ℝ) + 1 + h) ^ (p - 2) := by
  rw [mul_sum]; refine sum_le_sum fun i hi => ?_
  have hhi := hi_pos i hi; have hik := (mem_Ico.mp hi).2; have hi1 : 0 < (i : ℝ) + 1 + h := by
    linarith
  have hk0 : 0 < (k : ℝ) + h := by
    have : (i : ℝ) + 1 ≤ k := by exact_mod_cast hik
    linarith
  have hp_le := prod_one_sub_linear_Ico_pos (K₀ := i + 1) (k := k) (by push_cast; linarith) hp hik
    fun j hj => hle j (Ico_subset_Ico_left (Nat.add_le_add_right (mem_Ico.mp hi).1 1) hj)
  rw [show ((i + 1 : ℕ) : ℝ) + h = (i : ℝ) + 1 + h by push_cast; ring,
    Real.div_rpow hi1.le hk0.le] at hp_le
  have hrp : ((i : ℝ) + 1 + h) ^ p / ((i : ℝ) + 1 + h) ^ 2 = ((i : ℝ) + 1 + h) ^ (p - 2) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_sub hi1]; push_cast; rfl
  have hsq : α₀ ^ 2 / ((i : ℝ) + h) ^ 2 * (((i : ℝ) + 1 + h) ^ p / ((k : ℝ) + h) ^ p) =
      (((i : ℝ) + 1 + h) / ((i : ℝ) + h)) ^ 2 * (α₀ ^ 2 / ((k : ℝ) + h) ^ p) *
        ((i : ℝ) + 1 + h) ^ (p - 2) := by rw [← hrp]; field_simp [hhi.ne', hi1.ne']
  exact (mul_le_mul_of_nonneg_left hp_le (by positivity)).trans (hsq ▸
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hκ i hi)
      (div_nonneg (sq_nonneg α₀) (Real.rpow_nonneg hk0.le p)))
      (Real.rpow_nonneg hi1.le (p - 2))).trans_eq (by ring))

private lemma sum_rpow_sub_two_tel {p h c : ℝ} {K₀ k : ℕ} (hh : 0 < (K₀ : ℝ) + h + c) (hp_ne : p ≠ 1)
    (hk : K₀ ≤ k)
    (hcmp : ∀ i ∈ Ico K₀ k, ∀ t ∈ Set.Icc ((i : ℝ) + h + c) ((i : ℝ) + h + c + 1),
      ((i : ℝ) + 1 + h) ^ (p - 2) ≤ t ^ (p - 2)) :
    ∑ i ∈ Ico K₀ k, ((i : ℝ) + 1 + h) ^ (p - 2) ≤
      (((k : ℝ) + h + c) ^ (p - 1) - ((K₀ : ℝ) + h + c) ^ (p - 1)) / (p - 1) := by
  have htel : ∑ i ∈ Ico K₀ k, ((i : ℝ) + 1 + h) ^ (p - 2) ≤ ∑ i ∈ Ico K₀ k,
      ((((i + 1 : ℕ) : ℝ) + h + c) ^ (p - 1) - ((i : ℝ) + h + c) ^ (p - 1)) / (p - 1) :=
    sum_le_sum fun i hi => by
      have hi_le : (K₀ : ℝ) ≤ i := Nat.cast_le.mpr (mem_Ico.mp hi).1
      simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_left_comm, add_comm, one_mul, sub_div] using
        rpow_succ_div_bound (x := (i : ℝ) + h + c) (s := 1) (r := p - 1)
          (c := ((i : ℝ) + 1 + h) ^ (p - 2)) (by linarith)
          (sub_ne_zero.mpr hp_ne) fun t ht => by
            rw [one_mul, show p - 1 - 1 = p - 2 by ring]; exact hcmp i hi t ht
  simp_rw [div_eq_mul_inv] at htel
  rwa [← sum_mul, sum_Ico_telescope (fun i : ℕ => ((i : ℝ) + h + c) ^ (p - 1)) hk,
    ← div_eq_mul_inv] at htel

private lemma sum_linearStep_lt_one_le {φ₂ α₀ h : ℝ} {K₀ k : ℕ} (hk : K₀ ≤ k)
    (hKh : 1 ≤ (K₀ : ℝ) + h) (hp0 : 0 < φ₂ * α₀) (hp1 : φ₂ * α₀ < 1)
    (hle : ∀ j ∈ Ico (K₀ + 1) k, φ₂ * α₀ / ((j : ℝ) + h) ≤ 1) :
    ∑ i ∈ Ico K₀ k, (α₀ ^ 2 / ((i : ℝ) + h) ^ 2) *
      ∏ j ∈ Ico (i + 1) k, (1 - φ₂ * α₀ / ((j : ℝ) + h)) ≤
      (4 * α₀ ^ 2 / (1 - φ₂ * α₀)) / ((k : ℝ) + h) ^ (φ₂ * α₀) := by
  set p := φ₂ * α₀
  have hkh0 : 0 < (k : ℝ) + h := by linarith [(Nat.cast_le.mpr hk : (K₀ : ℝ) ≤ k)]
  have hK : ((K₀ : ℝ) + h) ^ (p - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hKh (by linarith)
  have hstep : ∑ i ∈ Ico K₀ k, ((i : ℝ) + 1 + h) ^ (p - 2) ≤ 1 / (1 - p) := by
    have htel := sum_rpow_sub_two_tel (p := p) (h := h) (c := 0) (by linarith) hp1.ne hk
      fun i hi t ht => Real.rpow_le_rpow_of_nonpos
        (by linarith [ht.1, (Nat.cast_le.mpr (mem_Ico.mp hi).1 : (K₀ : ℝ) ≤ i)])
        (by linarith [ht.2]) (by linarith)
    simp only [add_zero] at htel
    refine htel.trans ?_
    rw [show (((k : ℝ) + h) ^ (p - 1) - ((K₀ : ℝ) + h) ^ (p - 1)) / (p - 1) =
        (((K₀ : ℝ) + h) ^ (p - 1) - ((k : ℝ) + h) ^ (p - 1)) / (1 - p) by
      field_simp [show 1 - p ≠ 0 by linarith, show p - 1 ≠ 0 by linarith]; ring]
    exact div_le_div_of_nonneg_right
      (by linarith [Real.rpow_nonneg hkh0.le (p - 1)]) (by linarith)
  exact (sum_linear_le_mul_sum_rpow hp0
    (fun i hi => by linarith [(Nat.cast_le.mpr (mem_Ico.mp hi).1 : (K₀ : ℝ) ≤ i)])
    (fun i hi => sq_succ_add_div_le_four
      (by linarith [(Nat.cast_le.mpr (mem_Ico.mp hi).1 : (K₀ : ℝ) ≤ i)])) hle).trans
    ((mul_le_mul_of_nonneg_left hstep (by positivity)).trans_eq (by ring))

private lemma sum_linearStep_eq_one_le {φ₂ α₀ h : ℝ} {K₀ k : ℕ} (hk : K₀ ≤ k) (hKh : 1 ≤ (K₀ : ℝ) + h)
    (hp1 : φ₂ * α₀ = 1) : ∑ i ∈ Ico K₀ k, (α₀ ^ 2 / ((i : ℝ) + h) ^ 2) *
      ∏ j ∈ Ico (i + 1) k, (1 - φ₂ * α₀ / ((j : ℝ) + h)) ≤
      (4 * α₀ ^ 2 * Real.log ((k : ℝ) + h)) / ((k : ℝ) + h) := by
  have hlog : ∑ i ∈ Ico K₀ k, ((i : ℝ) + 1 + h) ^ ((1 : ℝ) - 2) ≤ Real.log ((k : ℝ) + h) := by
    have htel := sum_le_sum fun i (hi : i ∈ Ico K₀ k) => show ((i : ℝ) + 1 + h) ^ ((1 : ℝ) - 2) ≤
        Real.log (((i + 1 : ℕ) : ℝ) + h) - Real.log ((i : ℝ) + h) by
      rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one, ← one_div]
      simpa [Nat.cast_add, Nat.cast_one, add_right_comm] using inv_succ_le_log_sub
        (show 0 < (i : ℝ) + h by linarith [(Nat.cast_le.mpr (mem_Ico.mp hi).1 : (K₀ : ℝ) ≤ i)])
    rw [sum_Ico_telescope (fun i : ℕ => Real.log ((i : ℝ) + h)) hk] at htel
    linarith [Real.log_nonneg hKh]
  have hj1 j (hj : j ∈ Ico (K₀ + 1) k) : 1 ≤ (j : ℝ) + h := by
    have : (K₀ : ℝ) + 1 ≤ j := by exact_mod_cast (mem_Ico.mp hj).1
    linarith
  simp_rw [hp1]
  refine (sum_linear_le_mul_sum_rpow (κ := 4) zero_lt_one
    (fun i hi => by linarith [(Nat.cast_le.mpr (mem_Ico.mp hi).1 : (K₀ : ℝ) ≤ i)])
    (fun i hi => sq_succ_add_div_le_four
      (by linarith [(Nat.cast_le.mpr (mem_Ico.mp hi).1 : (K₀ : ℝ) ≤ i)]))
    (fun j hj => div_le_one_of_le₀ (hj1 j hj) (by linarith [hj1 j hj]))).trans ?_
  rw [Real.rpow_one]
  exact (mul_le_mul_of_nonneg_left hlog (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg α₀))
    (by linarith [(Nat.cast_le.mpr hk : (K₀ : ℝ) ≤ k)]))).trans_eq (by ring)

private lemma sum_linearStep_Ioc_one_two_le {φ₂ α₀ h : ℝ} {K₀ k : ℕ} (hk : K₀ ≤ k)
    (hKh : 1 ≤ (K₀ : ℝ) + h) (hp1 : 1 < φ₂ * α₀) (hp2 : φ₂ * α₀ ≤ 2)
    (hle : ∀ j ∈ Ico (K₀ + 1) k, φ₂ * α₀ / ((j : ℝ) + h) ≤ 1) :
    ∑ i ∈ Ico K₀ k, (α₀ ^ 2 / ((i : ℝ) + h) ^ 2) *
      ∏ j ∈ Ico (i + 1) k, (1 - φ₂ * α₀ / ((j : ℝ) + h)) ≤
      (4 * α₀ ^ 2 / (φ₂ * α₀ - 1)) / ((k : ℝ) + h) := by
  set p := φ₂ * α₀
  have hkh0 : 0 < (k : ℝ) + h := by linarith [(Nat.cast_le.mpr hk : (K₀ : ℝ) ≤ k)]
  have hstep : ∑ i ∈ Ico K₀ k, ((i : ℝ) + 1 + h) ^ (p - 2) ≤ ((k : ℝ) + h) ^ (p - 1) / (p - 1) := by
    have htel := sum_rpow_sub_two_tel (p := p) (h := h) (c := 0) (by linarith) hp1.ne' hk
      fun i hi t ht => Real.rpow_le_rpow_of_nonpos
        (by linarith [ht.1, (Nat.cast_le.mpr (mem_Ico.mp hi).1 : (K₀ : ℝ) ≤ i)])
        (by linarith [ht.2]) (by linarith)
    simp only [add_zero] at htel
    exact htel.trans (div_le_div_of_nonneg_right
      (sub_le_self _ (Real.rpow_nonneg (by linarith) _)) (by linarith))
  refine (sum_linear_le_mul_sum_rpow (zero_lt_one.trans hp1)
    (fun i hi => by linarith [(Nat.cast_le.mpr (mem_Ico.mp hi).1 : (K₀ : ℝ) ≤ i)])
    (fun i hi => sq_succ_add_div_le_four
      (by linarith [(Nat.cast_le.mpr (mem_Ico.mp hi).1 : (K₀ : ℝ) ≤ i)])) hle).trans
    ((mul_le_mul_of_nonneg_left hstep (by positivity)).trans_eq ?_)
  rw [show (4 * α₀ ^ 2 / ((k : ℝ) + h) ^ p) * (((k : ℝ) + h) ^ (p - 1) / (p - 1)) =
      (4 * α₀ ^ 2 / (p - 1)) * (((k : ℝ) + h) ^ (p - 1) / ((k : ℝ) + h) ^ p) by ring,
    ← Real.rpow_sub hkh0, show p - 1 - p = -1 by ring, Real.rpow_neg_one]
  ring

private lemma sum_linearStep_gt_one_le {φ₂ α₀ h : ℝ} {K₀ k : ℕ} (hk : K₀ ≤ k)
    (hKh : 1 ≤ (K₀ : ℝ) + h) (hp1 : 1 < φ₂ * α₀)
    (hkh_le : φ₂ * α₀ / ((k : ℝ) + h) ≤ 1)
    (hle : ∀ j ∈ Ico (K₀ + 1) k, φ₂ * α₀ / ((j : ℝ) + h) ≤ 1) :
    ∑ i ∈ Ico K₀ k, (α₀ ^ 2 / ((i : ℝ) + h) ^ 2) *
      ∏ j ∈ Ico (i + 1) k, (1 - φ₂ * α₀ / ((j : ℝ) + h)) ≤
      (4 * Real.exp 1 * α₀ ^ 2 / (φ₂ * α₀ - 1)) / ((k : ℝ) + h) := by
  set p := φ₂ * α₀
  have hkh0 : 0 < (k : ℝ) + h := by linarith [(Nat.cast_le.mpr hk : (K₀ : ℝ) ≤ k)]
  rcases le_or_gt p 2 with hp2 | hp2
  · have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact (sum_linearStep_Ioc_one_two_le hk hKh hp1 hp2 hle).trans (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg α₀]) (by linarith)) hkh0.le)
  · have htel := (sum_rpow_sub_two_tel (p := p) (h := h) (c := 1) (by linarith) hp1.ne' hk
        fun i hi t ht => Real.rpow_le_rpow
          (by linarith [(Nat.cast_le.mpr (mem_Ico.mp hi).1 : (K₀ : ℝ) ≤ i)])
          (by linarith [ht.1]) (by linarith)).trans (div_le_div_of_nonneg_right
            (sub_le_self _ (Real.rpow_nonneg (by linarith) _)) (by linarith))
    have hexp : ((k : ℝ) + h + 1) ^ (p - 1) ≤ Real.exp 1 * ((k : ℝ) + h) ^ (p - 1) := by
      rw [← div_le_iff₀ (Real.rpow_pos_of_pos hkh0 _), ← Real.div_rpow (by positivity) hkh0.le,
        Real.rpow_def_of_pos (by positivity)]
      refine Real.exp_le_exp.mpr ?_
      have hsub : ((k : ℝ) + h + 1) / ((k : ℝ) + h) - 1 = 1 / ((k : ℝ) + h) := by
        rw [div_sub_one hkh0.ne']; ring
      have hlog := (Real.log_le_sub_one_of_pos
        (show 0 < ((k : ℝ) + h + 1) / ((k : ℝ) + h) by positivity)).trans_eq hsub
      have hpm : (p - 1) / ((k : ℝ) + h) ≤ p / ((k : ℝ) + h) :=
        div_le_div_of_nonneg_right (by linarith) hkh0.le
      calc Real.log (((k : ℝ) + h + 1) / ((k : ℝ) + h)) * (p - 1)
          ≤ (1 / ((k : ℝ) + h)) * (p - 1) := mul_le_mul_of_nonneg_right hlog (by linarith)
        _ = (p - 1) / ((k : ℝ) + h) := by ring
        _ ≤ p / ((k : ℝ) + h) := hpm
        _ ≤ 1 := hkh_le
    refine (sum_linear_le_mul_sum_rpow (zero_lt_one.trans hp1)
      (fun i hi => by linarith [(Nat.cast_le.mpr (mem_Ico.mp hi).1 : (K₀ : ℝ) ≤ i)])
      (fun i hi => sq_succ_add_div_le_four
        (by linarith [(Nat.cast_le.mpr (mem_Ico.mp hi).1 : (K₀ : ℝ) ≤ i)])) hle).trans
      ((mul_le_mul_of_nonneg_left (htel.trans (div_le_div_of_nonneg_right hexp (by linarith)))
        (by positivity)).trans_eq ?_)
    rw [show (4 * α₀ ^ 2 / ((k : ℝ) + h) ^ p) * (Real.exp 1 * ((k : ℝ) + h) ^ (p - 1) / (p - 1))
        = (4 * Real.exp 1 * α₀ ^ 2 / (p - 1)) * (((k : ℝ) + h) ^ (p - 1) / ((k : ℝ) + h) ^ p) by
        ring, ← Real.rpow_sub hkh0, show p - 1 - p = -1 by ring, Real.rpow_neg_one]
    ring

private lemma prod_one_sub_poly_le {φ₂ α₀ h ξ : ℝ} {K₀ k : ℕ} (hk : K₀ ≤ k) (hh : 0 < h)
    (hξ : ξ ∈ Set.Ioo 0 1) (hp : 0 < φ₂ * α₀)
    (hle : ∀ j ∈ Ico K₀ k, φ₂ * α₀ / ((j : ℝ) + h) ^ ξ ≤ 1) :
    ∏ j ∈ Ico K₀ k, (1 - φ₂ * α₀ / ((j : ℝ) + h) ^ ξ) ≤
      Real.exp (-(φ₂ * α₀ / (1 - ξ)) * (((k : ℝ) + h) ^ (1 - ξ) - ((K₀ : ℝ) + h) ^ (1 - ξ))) := by
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ.2
  have hsum : (((k : ℝ) + h) ^ (1 - ξ) - ((K₀ : ℝ) + h) ^ (1 - ξ)) / (1 - ξ) ≤
      ∑ j ∈ Ico K₀ k, 1 / ((j : ℝ) + h) ^ ξ := by
    rw [← sum_Ico_telescope (fun j : ℕ => ((j : ℝ) + h) ^ (1 - ξ)) hk, Finset.sum_div]
    refine sum_le_sum fun j _ => ?_
    have hj0 : 0 < (j : ℝ) + h := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hr := rpow_succ_div_bound (s := -1) (r := 1 - ξ) (c := -(((j : ℝ) + h) ^ (-ξ))) hj0
      h1ξ.ne' fun t ht => by
        rw [show 1 - ξ - 1 = -ξ by ring, neg_one_mul]
        exact neg_le_neg (Real.rpow_le_rpow_of_nonpos hj0 ht.1 (by linarith [hξ.1]))
    rw [show -1 * (((j : ℝ) + h + 1) ^ (1 - ξ) - ((j : ℝ) + h) ^ (1 - ξ)) / (1 - ξ) =
        -((((j : ℝ) + h + 1) ^ (1 - ξ) - ((j : ℝ) + h) ^ (1 - ξ)) / (1 - ξ)) by ring,
      Real.rpow_neg hj0.le, ← one_div] at hr
    simpa [Nat.cast_add, Nat.cast_one, add_right_comm] using
      show (((j : ℝ) + h + 1) ^ (1 - ξ) - ((j : ℝ) + h) ^ (1 - ξ)) / (1 - ξ) ≤
        1 / ((j : ℝ) + h) ^ ξ by linarith
  have hmul : ∑ j ∈ Ico K₀ k, (φ₂ * α₀) / ((j : ℝ) + h) ^ ξ =
      (φ₂ * α₀) * ∑ j ∈ Ico K₀ k, 1 / ((j : ℝ) + h) ^ ξ := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => div_eq_mul_one_div _ _
  refine (prod_one_sub_le_exp_neg_sum _ hle).trans ?_; rw [hmul]
  exact (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hsum hp.le))).trans_eq
    (by congr 1; ring)

private lemma sum_polyStep_le {φ₂ α₀ h ξ : ℝ} {K₀ k : ℕ} (hφ₂ : 0 < φ₂) (hα₀ : 0 < α₀) (hh : 0 < h)
    (hξ : ξ ∈ Set.Ioo 0 1) (hh_th : (2 * ξ / (φ₂ * α₀)) ^ (1 / (1 - ξ)) ≤ h)
    (hle : ∀ j ∈ Ico K₀ k, φ₂ * α₀ / ((j : ℝ) + h) ^ ξ ≤ 1) :
    ∑ i ∈ Ico K₀ k, (α₀ ^ 2 / ((i : ℝ) + h) ^ (2 * ξ)) *
      ∏ j ∈ Ico (i + 1) k, (1 - φ₂ * α₀ / ((j : ℝ) + h) ^ ξ) ≤
      (2 * α₀ / φ₂) / ((k : ℝ) + h) ^ ξ := by
  have h1ξ : 0 < 1 - ξ := sub_pos.mpr hξ.2; rcases le_or_gt K₀ k with hk | hk
  · induction k, hk using Nat.le_induction with
    | base =>
      rw [Ico_self, sum_empty]
      exact div_nonneg (by positivity)
        (Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K₀]) ξ)
    | succ j hj₀ ih =>
      set x := (j : ℝ) + h; set x₁ := ((j + 1 : ℕ) : ℝ) + h
      have hx : 0 < x := by change 0 < (j : ℝ) + h; linarith [Nat.cast_nonneg (α := ℝ) j]
      have hx₁ : 0 < x₁ := by change 0 < ((j + 1 : ℕ) : ℝ) + h; push_cast; linarith
      have hsplit : ∑ i ∈ Ico K₀ j, (α₀ ^ 2 / ((i : ℝ) + h) ^ (2 * ξ)) *
            ∏ m₁ ∈ Ico (i + 1) (j + 1), (1 - φ₂ * α₀ / ((m₁ : ℝ) + h) ^ ξ) =
          (1 - φ₂ * α₀ / x ^ ξ) * ∑ i ∈ Ico K₀ j, (α₀ ^ 2 / ((i : ℝ) + h) ^ (2 * ξ)) *
            ∏ m₁ ∈ Ico (i + 1) j, (1 - φ₂ * α₀ / ((m₁ : ℝ) + h) ^ ξ) := by
        rw [mul_sum]; refine sum_congr rfl fun i hi => ?_
        rw [prod_Ico_succ_top (Nat.succ_le_of_lt (mem_Ico.mp hi).2)]; ring
      change _ ≤ (2 * α₀ / φ₂) / x₁ ^ ξ
      rw [sum_Ico_succ_top hj₀, Ico_self, prod_empty, mul_one, hsplit]
      refine (add_le_add (mul_le_mul_of_nonneg_left (ih fun m hm => hle m (Ico_subset_Ico_right
        (Nat.le_succ j) hm)) (sub_nonneg.mpr (hle j (mem_Ico.mpr ⟨hj₀, Nat.lt_succ_self j⟩))))
        le_rfl).trans ?_
      have hratio : 1 - ξ / x ≤ (x / x₁) ^ ξ := by
        have hl := log_succ_sub_le hx
        rw [← Real.log_div (by positivity) hx.ne', ← neg_le_neg_iff, ← Real.log_inv, inv_div] at hl
        have hlog : -1 / x ≤ Real.log (x / x₁) := by
          simpa [x, x₁, Nat.cast_add, Nat.cast_one, add_assoc, add_comm 1 h, neg_div] using hl
        rw [Real.rpow_def_of_pos (div_pos hx hx₁)]
        exact (by linarith [Real.add_one_le_exp (-(ξ / x))] : 1 - ξ / x ≤ Real.exp _).trans
          (Real.exp_le_exp.mpr ((show -(ξ / x) = (-1 / x) * ξ by ring).symm ▸
            mul_le_mul_of_nonneg_right hlog hξ.1.le))
      have hkey : ξ / x ≤ (φ₂ * α₀ / 2) / x ^ ξ := by
        have h0 : 0 ≤ 2 * ξ / (φ₂ * α₀) := by have := hξ.1; positivity
        have hr := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) hh_th h1ξ.le
        rw [← Real.rpow_mul h0, one_div_mul_cancel h1ξ.ne', Real.rpow_one] at hr
        have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ (mul_pos hφ₂ hα₀)).mp
          (hr.trans (Real.rpow_le_rpow hh.le
            (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) j)) h1ξ.le)))
          (Real.rpow_nonneg hx.le ξ)
        rw [mul_assoc _ (φ₂ * α₀) _, mul_left_comm _ (φ₂ * α₀) _, ← Real.rpow_add hx,
          sub_add_cancel, Real.rpow_one, mul_comm] at hm
        rw [div_le_div_iff₀ hx (Real.rpow_pos_of_pos hx ξ)]; linarith
      have hne1 := (Real.rpow_pos_of_pos hx ξ).ne'; have hne2 := (Real.rpow_pos_of_pos hx₁ ξ).ne'
      rw [show (1 - φ₂ * α₀ / x ^ ξ) * ((2 * α₀ / φ₂) / x ^ ξ) + α₀ ^ 2 / x ^ (2 * ξ) =
          ((2 * α₀ / φ₂) / x ^ ξ) * (1 - (φ₂ * α₀ / 2) / x ^ ξ) by
        rw [mul_comm 2 ξ, Real.rpow_mul hx.le, Real.rpow_two]; field_simp [hφ₂.ne', hne1]; ring]
      refine (mul_le_mul_of_nonneg_left ((show 1 - (φ₂ * α₀ / 2) / x ^ ξ ≤ 1 - ξ / x by
        linarith).trans hratio) (div_nonneg (by positivity) (Real.rpow_nonneg hx.le _))).trans_eq
        ?_
      rw [Real.div_rpow hx.le hx₁.le]; field_simp [hφ₂.ne', hne1, hne2]
  · rw [Ico_eq_empty_of_le hk.le, sum_empty]
    exact div_nonneg (by positivity) (Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k]) ξ)

-- Common helper: for admissible `polyStep a h ξ`, `Kidx t` is attained and `φ₂ * α_j ≤ 1` for `j ≥ Kidx t`
private lemma phi2_lt_two_of_smoothing {β ℓ u θ : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : E → ℝ} {L : ℝ} (hsm : IsSmoothingData s L ℓ u θ β) :
    phi2 β ℓ u θ < 2 := by
  rw [phi2, phi1]
  have hlt : β ^ 2 < (1 + θ * ℓ ^ 2) / (1 + θ * u ^ 2) := hsm.2.2.2.2.2
  have _hℓ : 0 < ℓ := hsm.2.1
  have _hu : 0 < u := hsm.2.2.1
  have _hθ : 0 < θ := hsm.2.2.2.2.1
  have hinv : (1 + θ * u ^ 2) / (1 + θ * ℓ ^ 2) > 0 := by positivity
  have hmul : β ^ 2 * ((1 + θ * u ^ 2) / (1 + θ * ℓ ^ 2)) < 1 := by
    have h2 : (1 + θ * ℓ ^ 2) / (1 + θ * u ^ 2) * ((1 + θ * u ^ 2) / (1 + θ * ℓ ^ 2)) = 1 := by
      field_simp [(by positivity : 1 + θ * ℓ ^ 2 ≠ 0), (by positivity : 1 + θ * u ^ 2 ≠ 0)]
    nlinarith
  have hsq : (β * Real.sqrt ((1 + θ * u ^ 2) / (1 + θ * ℓ ^ 2))) ^ 2 < 1 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hinv.le, one_pow]
    exact hmul
  have habs : |β * Real.sqrt ((1 + θ * u ^ 2) / (1 + θ * ℓ ^ 2))| < 1 := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt' (by norm_num) |>.mpr (by linarith)
  linarith [(abs_lt.mp habs).1]

lemma Kidx_polyStep_props {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    {P : Matrix 𝒴 𝒴 ℝ} {μ : 𝒴 → ℝ} {C σ : ℝ} (hchain : Assumption23 P μ C σ)
    {φ₂ φ₃ A a ξ h : ℝ} (hφ₂ : 0 < φ₂) (hφ₂_le : φ₂ ≤ 2) (hA : 1 < A)
    (ha : 0 < a) (hh : 0 < h) (hξ : 0 < ξ)
    (hadm : Admissible P μ φ₂ φ₃ A a ξ h) :
    let t := stepMix P μ (polyStep a h ξ)
    (1 ≤ Kidx t) ∧
    (∀ j, Kidx t ≤ j → t j ≤ j) ∧
    (∀ j, Kidx t ≤ j → φ₂ * polyStep a h ξ j ≤ 1) ∧
    (∀ j, Kidx t ≤ j →
      polyStep a h ξ j * winSum (polyStep a h ξ) (j - t j) j ≤
        2 * (t j : ℝ) * (polyStep a h ξ j) ^ 2) := by
  intro t
  have hlogσ : 0 < Real.log (1 / σ) :=
    Real.log_pos (one_lt_one_div hchain.2.2.2.1 hchain.2.2.2.2.1)
  have hex_k : ∃ k : ℕ, t k ≤ k := by
    have ht1 : Tendsto (fun k : ℕ => Real.log ((k : ℝ) + h) / (k : ℝ)) atTop (𝓝 0) :=
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-h) 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := h)))).congr fun _ => by simp
    have hlim : Tendsto (fun k : ℕ => ξ / Real.log (1 / σ) * (Real.log ((k : ℝ) + h) / (k : ℝ)) +
        (Real.log (C / σ) - Real.log a) / Real.log (1 / σ) / (k : ℝ)) atTop (𝓝 0) := by
      simpa using (ht1.const_mul (ξ / Real.log (1 / σ))).add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    obtain ⟨k, hlt1, hk1⟩ :=
      (((tendsto_order.mp hlim).2 1 zero_lt_one).and (eventually_ge_atTop 1)).exists
    have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hkh_pos : 0 < (k : ℝ) + h := add_pos hk_pos hh
    have hbound := mixingTime_le_max_log hchain (polyStep_pos ha hh ξ k)
    have hlog_eq : (Real.log (1 / polyStep a h ξ k) + Real.log (C / σ)) / Real.log (1 / σ) =
        (k : ℝ) * (ξ / Real.log (1 / σ) * (Real.log ((k : ℝ) + h) / (k : ℝ)) +
          (Real.log (C / σ) - Real.log a) / Real.log (1 / σ) / (k : ℝ)) := by
      rw [polyStep, one_div_div, Real.log_div (Real.rpow_pos_of_pos hkh_pos ξ).ne' ha.ne',
        Real.log_rpow hkh_pos]
      field_simp [hk_pos.ne', hlogσ.ne']; ring
    refine ⟨k, Nat.cast_le.mp ((hlog_eq ▸ hbound).trans (max_le hk_pos.le (by nlinarith)))⟩
  obtain ⟨k₀, hk₀⟩ := hex_k
  have hanti : Antitone (polyStep a h ξ) := polyStep_antitone ha.le hh hξ.le
  have hmono_t : Monotone t := fun i j hij =>
    mixingTime_antitone_on hchain (polyStep_pos ha hh ξ j) (hanti hij)
  have hne : {K₀ : ℕ | ∀ k, K₀ ≤ k → t k ≤ k}.Nonempty := by
    have ht1 : Tendsto (fun k : ℕ => Real.log ((k : ℝ) + h) / (k : ℝ)) atTop (𝓝 0) :=
      ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-h) 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := h)))).congr fun _ => by simp
    have hlim : Tendsto (fun k : ℕ => ξ / Real.log (1 / σ) * (Real.log ((k : ℝ) + h) / (k : ℝ)) +
        (Real.log (C / σ) - Real.log a) / Real.log (1 / σ) / (k : ℝ)) atTop (𝓝 0) := by
      simpa using (ht1.const_mul (ξ / Real.log (1 / σ))).add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
      (((tendsto_order.mp hlim).2 1 zero_lt_one).and (eventually_ge_atTop 1))
    refine ⟨K₀, fun k hk => ?_⟩
    obtain ⟨hlt1, hk1⟩ := hK₀ k hk
    have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hkh_pos : 0 < (k : ℝ) + h := add_pos hk_pos hh
    have hbound := mixingTime_le_max_log hchain (polyStep_pos ha hh ξ k)
    have hlog_eq : (Real.log (1 / polyStep a h ξ k) + Real.log (C / σ)) / Real.log (1 / σ) =
        (k : ℝ) * (ξ / Real.log (1 / σ) * (Real.log ((k : ℝ) + h) / (k : ℝ)) +
          (Real.log (C / σ) - Real.log a) / Real.log (1 / σ) / (k : ℝ)) := by
      rw [polyStep, one_div_div, Real.log_div (Real.rpow_pos_of_pos hkh_pos ξ).ne' ha.ne',
        Real.log_rpow hkh_pos]
      field_simp [hk_pos.ne', hlogσ.ne']; ring
    exact Nat.cast_le.mp ((hlog_eq ▸ hbound).trans (max_le hk_pos.le (by nlinarith)))
  have hK_mem : ∀ k, Kidx t ≤ k → t k ≤ k := Nat.sInf_mem hne
  have hK1 : 1 ≤ Kidx t := by
    by_contra! hlt
    have hK0 : Kidx t = 0 := Nat.lt_one_iff.mp hlt
    have ht0 : t 0 ≤ 0 := by
      have hm := hK_mem 0
      rw [hK0] at hm
      exact hm le_rfl
    have h1 := hadm.2.1 0
    change 1 ≤ t 0 at h1
    omega
  have hanti : Antitone (polyStep a h ξ) := polyStep_antitone ha.le hh hξ.le
  have hα_le : ∀ j, Kidx t ≤ j → polyStep a h ξ j ≤ 1 / 4 := fun j hj => by
    have hwinj := (hadm.1.2 j (hK_mem j hj)).trans (min_le_right _ _)
    have hle := le_winSum_of_antitone (fun m => (polyStep_pos ha hh ξ m).le) hanti
      (hadm.2.1 j) (hK_mem j hj)
    have h4 : 1 / (4 * A) ≤ 1 / 4 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    exact hle.trans (hwinj.trans h4)
  have hφ₂_α : ∀ j, Kidx t ≤ j → φ₂ * polyStep a h ξ j ≤ 1 := fun j hj => by
    nlinarith [hα_le j hj, (polyStep_pos ha hh ξ j).le]
  have hwin_prod : ∀ j, Kidx t ≤ j →
      polyStep a h ξ j * winSum (polyStep a h ξ) (j - t j) j ≤
        2 * (t j : ℝ) * (polyStep a h ξ j) ^ 2 := fun j hj => by
    have htj := hK_mem j hj
    have hw1 := winSum_le_mul_of_antitone hanti htj
    have hw2 := hadm.2.2.1 j htj
    have hαj := (polyStep_pos ha hh ξ j).le
    have h1 : winSum (polyStep a h ξ) (j - t j) j ≤ 2 * (t j : ℝ) * polyStep a h ξ j :=
      hw1.trans ((mul_le_mul_of_nonneg_left hw2 (Nat.cast_nonneg _)).trans_eq (by ring))
    exact (mul_le_mul_of_nonneg_left h1 hαj).trans_eq (by ring)
  exact ⟨hK1, hK_mem, hφ₂_α, hwin_prod⟩

theorem lemma_A_7 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    (P : Matrix 𝒴 𝒴 ℝ) (μ : 𝒴 → ℝ) (C σ : ℝ) (hchain : Assumption23 P μ C σ)
    (β A₁ A₂ : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (s : E → ℝ) (L ℓ u θ : ℝ) (hsm : IsSmoothingData s L ℓ u θ β)
    (a h : ℝ) (ha : 0 < a) (hh : 0 < h) (hadm : Admissible P μ (phi2 β ℓ u θ) (phi3 L ℓ u θ) (Aconst A₁ A₂) a 1 h)
    (c₁ c₂ : ℝ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (k : ℕ) (hk : Kidx (stepMix P μ (polyStep a h 1)) ≤ k) :
    (a < 1 / phi2 β ℓ u θ →
      phi1 ℓ u θ * c₁ * ∏ j ∈ Finset.Ico (Kidx (stepMix P μ (polyStep a h 1))) k, (1 - phi2 β ℓ u θ * polyStep a h 1 j) +
        phi3 L ℓ u θ * c₂ * ∑ i ∈ Finset.Ico (Kidx (stepMix P μ (polyStep a h 1))) k,
          polyStep a h 1 i * winSum (polyStep a h 1) (i - stepMix P μ (polyStep a h 1) i) i * ∏ j ∈ Finset.Ico (i + 1) k, (1 - phi2 β ℓ u θ * polyStep a h 1 j) ≤
        phi1 ℓ u θ * c₁ * (((Kidx (stepMix P μ (polyStep a h 1)) : ℕ) + h) / ((k : ℝ) + h)) ^ (phi2 β ℓ u θ * a) +
          8 * phi3 L ℓ u θ * c₂ * a ^ 2 / (1 - phi2 β ℓ u θ * a) * ((stepMix P μ (polyStep a h 1) k : ℝ) / ((k : ℝ) + h) ^ (phi2 β ℓ u θ * a))) ∧
    (a = 1 / phi2 β ℓ u θ →
      phi1 ℓ u θ * c₁ * ∏ j ∈ Finset.Ico (Kidx (stepMix P μ (polyStep a h 1))) k, (1 - phi2 β ℓ u θ * polyStep a h 1 j) +
        phi3 L ℓ u θ * c₂ * ∑ i ∈ Finset.Ico (Kidx (stepMix P μ (polyStep a h 1))) k,
          polyStep a h 1 i * winSum (polyStep a h 1) (i - stepMix P μ (polyStep a h 1) i) i * ∏ j ∈ Finset.Ico (i + 1) k, (1 - phi2 β ℓ u θ * polyStep a h 1 j) ≤
        phi1 ℓ u θ * c₁ * (((Kidx (stepMix P μ (polyStep a h 1)) : ℕ) + h) / ((k : ℝ) + h)) +
          8 * phi3 L ℓ u θ * c₂ * a ^ 2 * ((stepMix P μ (polyStep a h 1) k : ℝ) * Real.log ((k : ℝ) + h) / ((k : ℝ) + h))) ∧
    (1 / phi2 β ℓ u θ < a →
      phi1 ℓ u θ * c₁ * ∏ j ∈ Finset.Ico (Kidx (stepMix P μ (polyStep a h 1))) k, (1 - phi2 β ℓ u θ * polyStep a h 1 j) +
        phi3 L ℓ u θ * c₂ * ∑ i ∈ Finset.Ico (Kidx (stepMix P μ (polyStep a h 1))) k,
          polyStep a h 1 i * winSum (polyStep a h 1) (i - stepMix P μ (polyStep a h 1) i) i * ∏ j ∈ Finset.Ico (i + 1) k, (1 - phi2 β ℓ u θ * polyStep a h 1 j) ≤
        phi1 ℓ u θ * c₁ * (((Kidx (stepMix P μ (polyStep a h 1)) : ℕ) + h) / ((k : ℝ) + h)) ^ (phi2 β ℓ u θ * a) +
          8 * Real.exp 1 * phi3 L ℓ u θ * c₂ * a ^ 2 / (phi2 β ℓ u θ * a - 1) * ((stepMix P μ (polyStep a h 1) k : ℝ) / ((k : ℝ) + h))) := by
  set φ₁ := phi1 ℓ u θ
  set φ₂ := phi2 β ℓ u θ
  set φ₃ := phi3 L ℓ u θ
  set t := stepMix P μ (polyStep a h 1)
  set K₀ := Kidx t
  have _hℓ : 0 < ℓ := hsm.2.1
  have _hu : 0 < u := hsm.2.2.1
  have _hθ : 0 < θ := hsm.2.2.2.2.1
  have hφ₂_pos : 0 < φ₂ := phi2_pos_of_smoothing hsm
  have hφ₂_le2 : φ₂ ≤ 2 := (phi2_lt_two_of_smoothing hsm).le
  have hφ₃_pos : 0 < φ₃ := phi3_pos_of_smoothing hsm
  have hφ₁_nn : 0 ≤ φ₁ := by dsimp [φ₁, phi1]; positivity
  have hA : 1 < Aconst A₁ A₂ := by dsimp [Aconst]; linarith
  obtain ⟨hK1, _hK_mem, hφ₂_α, hwin_prod⟩ :=
    Kidx_polyStep_props hchain hφ₂_pos hφ₂_le2 hA ha hh zero_lt_one hadm
  have hKh : 1 ≤ (K₀ : ℝ) + h := by
    have : (1 : ℝ) ≤ K₀ := by exact_mod_cast hK1
    linarith
  have hanti : Antitone (polyStep a h 1) := polyStep_antitone ha.le hh zero_le_one
  have hmono_t : Monotone t := fun i j hij =>
    mixingTime_antitone_on hchain (polyStep_pos ha hh 1 j) (hanti hij)
  have hle_j : ∀ j, K₀ ≤ j → φ₂ * a / ((j : ℝ) + h) ≤ 1 := fun j hj => by
    simpa [polyStep, Real.rpow_one, mul_div_assoc'] using hφ₂_α j hj
  have hprod_eq : ∀ s : Finset ℕ,
      ∏ j ∈ s, (1 - φ₂ * polyStep a h 1 j) = ∏ j ∈ s, (1 - φ₂ * a / ((j : ℝ) + h)) := fun s =>
    Finset.prod_congr rfl fun j _ => by simp [polyStep, Real.rpow_one, mul_div_assoc']
  have hsum_le :
      ∑ i ∈ Finset.Ico K₀ k, polyStep a h 1 i * winSum (polyStep a h 1) (i - t i) i *
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - φ₂ * polyStep a h 1 j) ≤
        2 * (t k : ℝ) * ∑ i ∈ Finset.Ico K₀ k, (a ^ 2 / ((i : ℝ) + h) ^ 2) *
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - φ₂ * a / ((j : ℝ) + h)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi0 : K₀ ≤ i := (Finset.mem_Ico.mp hi).1
    have hik : i ≤ k := (Finset.mem_Ico.mp hi).2.le
    have hprod_nn : 0 ≤ ∏ j ∈ Finset.Ico (i + 1) k, (1 - φ₂ * polyStep a h 1 j) :=
      Finset.prod_nonneg fun j hj =>
        sub_nonneg.mpr (hφ₂_α j (le_trans hi0 (Nat.le_of_succ_le (Finset.mem_Ico.mp hj).1)))
    have hwp := hwin_prod i hi0
    have hti_tk : (t i : ℝ) ≤ t k := Nat.cast_le.mpr (hmono_t hik)
    have h1 : polyStep a h 1 i * winSum (polyStep a h 1) (i - t i) i ≤
        2 * (t k : ℝ) * (a ^ 2 / ((i : ℝ) + h) ^ 2) := by
      have hsq : (polyStep a h 1 i) ^ 2 = a ^ 2 / ((i : ℝ) + h) ^ 2 := by
        simp [polyStep, Real.rpow_one, div_pow]
      rw [← hsq]
      exact hwp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hti_tk (by norm_num))
        (sq_nonneg _))
    rw [← hprod_eq (Finset.Ico (i + 1) k)]
    exact (mul_le_mul_of_nonneg_right h1 hprod_nn).trans_eq (by ring)
  have hp_ub : ∏ j ∈ Finset.Ico K₀ k, (1 - φ₂ * polyStep a h 1 j) ≤
      (((K₀ : ℝ) + h) / ((k : ℝ) + h)) ^ (φ₂ * a) := by
    rw [hprod_eq]
    exact prod_one_sub_linear_Ico_pos (zero_lt_one.trans_le hKh) (mul_pos hφ₂_pos ha) hk
      fun j hj => hle_j j (Finset.mem_Ico.mp hj).1
  refine ⟨fun hlt => ?_, fun heq => ?_, fun hgt => ?_⟩
  · have hlt' : φ₂ * a < 1 := (lt_div_iff₀' hφ₂_pos).mp hlt
    have hs := sum_linearStep_lt_one_le hk hKh (mul_pos hφ₂_pos ha) hlt'
      fun j hj => hle_j j (le_trans (Nat.le_succ K₀) (Finset.mem_Ico.mp hj).1)
    have hsum_all : ∑ i ∈ Finset.Ico K₀ k, polyStep a h 1 i * winSum (polyStep a h 1) (i - t i) i *
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - φ₂ * polyStep a h 1 j) ≤
        (8 * a ^ 2 / (1 - φ₂ * a)) * ((t k : ℝ) / ((k : ℝ) + h) ^ (φ₂ * a)) :=
      hsum_le.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring))
    calc φ₁ * c₁ * ∏ j ∈ Finset.Ico K₀ k, (1 - φ₂ * polyStep a h 1 j) +
          φ₃ * c₂ * ∑ i ∈ Finset.Ico K₀ k, polyStep a h 1 i * winSum (polyStep a h 1) (i - t i) i *
            ∏ j ∈ Finset.Ico (i + 1) k, (1 - φ₂ * polyStep a h 1 j)
        ≤ φ₁ * c₁ * (((K₀ : ℝ) + h) / ((k : ℝ) + h)) ^ (φ₂ * a) +
          φ₃ * c₂ * ((8 * a ^ 2 / (1 - φ₂ * a)) * ((t k : ℝ) / ((k : ℝ) + h) ^ (φ₂ * a))) :=
          add_le_add (mul_le_mul_of_nonneg_left hp_ub (mul_nonneg hφ₁_nn hc₁))
            (mul_le_mul_of_nonneg_left hsum_all (mul_nonneg hφ₃_pos.le hc₂))
      _ = φ₁ * c₁ * (((K₀ : ℝ) + h) / ((k : ℝ) + h)) ^ (φ₂ * a) +
          8 * φ₃ * c₂ * a ^ 2 / (1 - φ₂ * a) * ((t k : ℝ) / ((k : ℝ) + h) ^ (φ₂ * a)) := by ring
  · have heq' : φ₂ * a = 1 := by rw [heq, mul_one_div_cancel hφ₂_pos.ne']
    have hs := sum_linearStep_eq_one_le hk hKh heq'
    have hsum_all : ∑ i ∈ Finset.Ico K₀ k, polyStep a h 1 i * winSum (polyStep a h 1) (i - t i) i *
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - φ₂ * polyStep a h 1 j) ≤
        8 * a ^ 2 * ((t k : ℝ) * Real.log ((k : ℝ) + h) / ((k : ℝ) + h)) :=
      hsum_le.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring))
    have hp_ub1 : ∏ j ∈ Finset.Ico K₀ k, (1 - φ₂ * polyStep a h 1 j) ≤
        ((K₀ : ℝ) + h) / ((k : ℝ) + h) := by
      simpa [heq', Real.rpow_one] using hp_ub
    calc φ₁ * c₁ * ∏ j ∈ Finset.Ico K₀ k, (1 - φ₂ * polyStep a h 1 j) +
          φ₃ * c₂ * ∑ i ∈ Finset.Ico K₀ k, polyStep a h 1 i * winSum (polyStep a h 1) (i - t i) i *
            ∏ j ∈ Finset.Ico (i + 1) k, (1 - φ₂ * polyStep a h 1 j)
        ≤ φ₁ * c₁ * (((K₀ : ℝ) + h) / ((k : ℝ) + h)) +
          φ₃ * c₂ * (8 * a ^ 2 * ((t k : ℝ) * Real.log ((k : ℝ) + h) / ((k : ℝ) + h))) :=
          add_le_add (mul_le_mul_of_nonneg_left hp_ub1 (mul_nonneg hφ₁_nn hc₁))
            (mul_le_mul_of_nonneg_left hsum_all (mul_nonneg hφ₃_pos.le hc₂))
      _ = φ₁ * c₁ * (((K₀ : ℝ) + h) / ((k : ℝ) + h)) +
          8 * φ₃ * c₂ * a ^ 2 * ((t k : ℝ) * Real.log ((k : ℝ) + h) / ((k : ℝ) + h)) := by ring
  · have hgt' : 1 < φ₂ * a := (div_lt_iff₀' hφ₂_pos).mp hgt
    have hs := sum_linearStep_gt_one_le hk hKh hgt' (hle_j k hk)
      fun j hj => hle_j j (le_trans (Nat.le_succ K₀) (Finset.mem_Ico.mp hj).1)
    have hsum_all : ∑ i ∈ Finset.Ico K₀ k, polyStep a h 1 i * winSum (polyStep a h 1) (i - t i) i *
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - φ₂ * polyStep a h 1 j) ≤
        (8 * Real.exp 1 * a ^ 2 / (φ₂ * a - 1)) * ((t k : ℝ) / ((k : ℝ) + h)) :=
      hsum_le.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring))
    calc φ₁ * c₁ * ∏ j ∈ Finset.Ico K₀ k, (1 - φ₂ * polyStep a h 1 j) +
          φ₃ * c₂ * ∑ i ∈ Finset.Ico K₀ k, polyStep a h 1 i * winSum (polyStep a h 1) (i - t i) i *
            ∏ j ∈ Finset.Ico (i + 1) k, (1 - φ₂ * polyStep a h 1 j)
        ≤ φ₁ * c₁ * (((K₀ : ℝ) + h) / ((k : ℝ) + h)) ^ (φ₂ * a) +
          φ₃ * c₂ * ((8 * Real.exp 1 * a ^ 2 / (φ₂ * a - 1)) * ((t k : ℝ) / ((k : ℝ) + h))) :=
          add_le_add (mul_le_mul_of_nonneg_left hp_ub (mul_nonneg hφ₁_nn hc₁))
            (mul_le_mul_of_nonneg_left hsum_all (mul_nonneg hφ₃_pos.le hc₂))
      _ = φ₁ * c₁ * (((K₀ : ℝ) + h) / ((k : ℝ) + h)) ^ (φ₂ * a) +
          8 * Real.exp 1 * φ₃ * c₂ * a ^ 2 / (φ₂ * a - 1) * ((t k : ℝ) / ((k : ℝ) + h)) := by ring

theorem lemma_A_8 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    (P : Matrix 𝒴 𝒴 ℝ) (μ : 𝒴 → ℝ) (C σ : ℝ) (hchain : Assumption23 P μ C σ)
    (β A₁ A₂ : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (s : E → ℝ) (L ℓ u θ : ℝ) (hsm : IsSmoothingData s L ℓ u θ β)
    (ξ a h : ℝ) (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (ha : 0 < a) (hh : 0 < h) (hadm : Admissible P μ (phi2 β ℓ u θ) (phi3 L ℓ u θ) (Aconst A₁ A₂) a ξ h)
    (c₁ c₂ : ℝ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (k : ℕ) (hk : Kidx (stepMix P μ (polyStep a h ξ)) ≤ k) :
    phi1 ℓ u θ * c₁ * ∏ j ∈ Finset.Ico (Kidx (stepMix P μ (polyStep a h ξ))) k, (1 - phi2 β ℓ u θ * polyStep a h ξ j) +
        phi3 L ℓ u θ * c₂ * ∑ i ∈ Finset.Ico (Kidx (stepMix P μ (polyStep a h ξ))) k,
          polyStep a h ξ i * winSum (polyStep a h ξ) (i - stepMix P μ (polyStep a h ξ) i) i * ∏ j ∈ Finset.Ico (i + 1) k, (1 - phi2 β ℓ u θ * polyStep a h ξ j) ≤
      phi1 ℓ u θ * c₁ * Real.exp (-(phi2 β ℓ u θ * a / (1 - ξ)) * (((k : ℝ) + h) ^ (1 - ξ) - ((Kidx (stepMix P μ (polyStep a h ξ)) : ℕ) + h) ^ (1 - ξ))) +
        4 * phi3 L ℓ u θ * c₂ * a / phi2 β ℓ u θ * ((stepMix P μ (polyStep a h ξ) k : ℝ) / ((k : ℝ) + h) ^ ξ) := by
  set φ₁ := phi1 ℓ u θ
  set φ₂ := phi2 β ℓ u θ
  set φ₃ := phi3 L ℓ u θ
  set t := stepMix P μ (polyStep a h ξ)
  set K₀ := Kidx t
  have _hℓ : 0 < ℓ := hsm.2.1
  have _hu : 0 < u := hsm.2.2.1
  have _hθ : 0 < θ := hsm.2.2.2.2.1
  have hφ₂_pos : 0 < φ₂ := phi2_pos_of_smoothing hsm
  have hφ₂_le2 : φ₂ ≤ 2 := (phi2_lt_two_of_smoothing hsm).le
  have hφ₃_pos : 0 < φ₃ := phi3_pos_of_smoothing hsm
  have hφ₁_nn : 0 ≤ φ₁ := by dsimp [φ₁, phi1]; positivity
  have hA : 1 < Aconst A₁ A₂ := by dsimp [Aconst]; linarith
  obtain ⟨_hK1, _hK_mem, hφ₂_α, hwin_prod⟩ :=
    Kidx_polyStep_props hchain hφ₂_pos hφ₂_le2 hA ha hh hξ0 hadm
  have hanti : Antitone (polyStep a h ξ) := polyStep_antitone ha.le hh hξ0.le
  have hmono_t : Monotone t := fun i j hij =>
    mixingTime_antitone_on hchain (polyStep_pos ha hh ξ j) (hanti hij)
  have hle_j : ∀ j, K₀ ≤ j → φ₂ * a / ((j : ℝ) + h) ^ ξ ≤ 1 := fun j hj => by
    simpa [polyStep, mul_div_assoc'] using hφ₂_α j hj
  have hprod_eq : ∀ s : Finset ℕ,
      ∏ j ∈ s, (1 - φ₂ * polyStep a h ξ j) = ∏ j ∈ s, (1 - φ₂ * a / ((j : ℝ) + h) ^ ξ) := fun s =>
    Finset.prod_congr rfl fun j _ => by simp [polyStep, mul_div_assoc']
  have hsum_le :
      ∑ i ∈ Finset.Ico K₀ k, polyStep a h ξ i * winSum (polyStep a h ξ) (i - t i) i *
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - φ₂ * polyStep a h ξ j) ≤
        2 * (t k : ℝ) * ∑ i ∈ Finset.Ico K₀ k, (a ^ 2 / ((i : ℝ) + h) ^ (2 * ξ)) *
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - φ₂ * a / ((j : ℝ) + h) ^ ξ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi0 : K₀ ≤ i := (Finset.mem_Ico.mp hi).1
    have hik : i ≤ k := (Finset.mem_Ico.mp hi).2.le
    have hprod_nn : 0 ≤ ∏ j ∈ Finset.Ico (i + 1) k, (1 - φ₂ * polyStep a h ξ j) :=
      Finset.prod_nonneg fun j hj =>
        sub_nonneg.mpr (hφ₂_α j (le_trans hi0 (Nat.le_of_succ_le (Finset.mem_Ico.mp hj).1)))
    have hwp := hwin_prod i hi0
    have hti_tk : (t i : ℝ) ≤ t k := Nat.cast_le.mpr (hmono_t hik)
    have hih : 0 < (i : ℝ) + h := by positivity
    have hsq : (polyStep a h ξ i) ^ 2 = a ^ 2 / ((i : ℝ) + h) ^ (2 * ξ) := by
      rw [polyStep, div_pow, mul_comm 2 ξ, Real.rpow_mul hih.le, Real.rpow_two]
    have h1 : polyStep a h ξ i * winSum (polyStep a h ξ) (i - t i) i ≤
        2 * (t k : ℝ) * (a ^ 2 / ((i : ℝ) + h) ^ (2 * ξ)) := by
      rw [← hsq]
      exact hwp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hti_tk (by norm_num))
        (sq_nonneg _))
    rw [← hprod_eq (Finset.Ico (i + 1) k)]
    exact (mul_le_mul_of_nonneg_right h1 hprod_nn).trans_eq (by ring)
  have hp_ub : ∏ j ∈ Finset.Ico K₀ k, (1 - φ₂ * polyStep a h ξ j) ≤
      Real.exp (-(φ₂ * a / (1 - ξ)) * (((k : ℝ) + h) ^ (1 - ξ) - ((K₀ : ℝ) + h) ^ (1 - ξ))) := by
    rw [hprod_eq]
    exact prod_one_sub_poly_le hk hh ⟨hξ0, hξ1⟩ (mul_pos hφ₂_pos ha)
      fun j hj => hle_j j (Finset.mem_Ico.mp hj).1
  have hs := sum_polyStep_le (K₀ := K₀) (k := k) hφ₂_pos ha hh ⟨hξ0, hξ1⟩ (hadm.2.2.2 hξ1)
    fun j hj => hle_j j (Finset.mem_Ico.mp hj).1
  have hsum_all : ∑ i ∈ Finset.Ico K₀ k, polyStep a h ξ i * winSum (polyStep a h ξ) (i - t i) i *
        ∏ j ∈ Finset.Ico (i + 1) k, (1 - φ₂ * polyStep a h ξ j) ≤
      (4 * a / φ₂) * ((t k : ℝ) / ((k : ℝ) + h) ^ ξ) :=
    hsum_le.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring))
  calc φ₁ * c₁ * ∏ j ∈ Finset.Ico K₀ k, (1 - φ₂ * polyStep a h ξ j) +
        φ₃ * c₂ * ∑ i ∈ Finset.Ico K₀ k, polyStep a h ξ i * winSum (polyStep a h ξ) (i - t i) i *
          ∏ j ∈ Finset.Ico (i + 1) k, (1 - φ₂ * polyStep a h ξ j)
      ≤ φ₁ * c₁ * Real.exp (-(φ₂ * a / (1 - ξ)) * (((k : ℝ) + h) ^ (1 - ξ) - ((K₀ : ℝ) + h) ^ (1 - ξ))) +
        φ₃ * c₂ * ((4 * a / φ₂) * ((t k : ℝ) / ((k : ℝ) + h) ^ ξ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hp_ub (mul_nonneg hφ₁_nn hc₁))
          (mul_le_mul_of_nonneg_left hsum_all (mul_nonneg hφ₃_pos.le hc₂))
    _ = φ₁ * c₁ * Real.exp (-(φ₂ * a / (1 - ξ)) * (((k : ℝ) + h) ^ (1 - ξ) - ((K₀ : ℝ) + h) ^ (1 - ξ))) +
        4 * φ₃ * c₂ * a / φ₂ * ((t k : ℝ) / ((k : ℝ) + h) ^ ξ) := by ring

end MarkovSAGroup2

namespace MarkovSAGroup3

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace Matrix NNReal ENNReal Topology
open MarkovSA MarkovMixing Papers.arxiv_2102_01567 Bridge MarkovSAGroup2

/-! ### Part 3: Total Variation, t-step Markov Property, Integrability, and Martingale Noise -/

lemma rowDist_isDist {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    {P : Matrix 𝒴 𝒴 ℝ} (hP : IsStochastic P) : ∀ t y, IsDist (rowDist P t y) := by
  intro t
  induction t with
  | zero =>
    intro y
    refine ⟨fun z => by simp [rowDist, pow_zero, Matrix.one_apply]; split_ifs <;> norm_num, ?_⟩
    simp [rowDist, pow_zero, Matrix.one_apply]
  | succ t ih =>
    intro y
    have hmul : ∀ z, rowDist P (t + 1) y z = ∑ u, rowDist P t y u * P u z := fun z => by
      simp [rowDist, pow_succ, Matrix.mul_apply]
    refine ⟨fun z => ?_, ?_⟩
    · rw [hmul]
      exact Finset.sum_nonneg fun u _ => mul_nonneg ((ih y).1 u) (hP.1 u z)
    · simp_rw [hmul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hP.2, mul_one, (ih y).2]

lemma tvDist_eq_half_sum_abs {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    {μ₁ μ₂ : 𝒴 → ℝ} (h₁ : IsDist μ₁) (h₂ : IsDist μ₂) :
    ∑ y : 𝒴, |μ₁ y - μ₂ y| = 2 * tvDist μ₁ μ₂ := by
  let Apos : Finset 𝒴 := Finset.univ.filter fun y => μ₂ y ≤ μ₁ y
  have hsum_zero : ∑ y : 𝒴, (μ₁ y - μ₂ y) = 0 := by
    rw [Finset.sum_sub_distrib, h₁.2, h₂.2, sub_self]
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : 𝒴 => μ₂ y ≤ μ₁ y)
    (fun y => μ₁ y - μ₂ y)
  rw [hsum_zero] at hsplit
  have hpos_neg : ∑ y ∈ Apos, (μ₁ y - μ₂ y) = ∑ y ∈ Finset.univ.filter (fun y => ¬ μ₂ y ≤ μ₁ y), (μ₂ y - μ₁ y) := by
    have hneg : ∑ y ∈ Finset.univ.filter (fun y => ¬ μ₂ y ≤ μ₁ y), (μ₁ y - μ₂ y) =
        - ∑ y ∈ Finset.univ.filter (fun y => ¬ μ₂ y ≤ μ₁ y), (μ₂ y - μ₁ y) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ => by ring
    linarith
  have habs_sum : ∑ y : 𝒴, |μ₁ y - μ₂ y| = 2 * ∑ y ∈ Apos, (μ₁ y - μ₂ y) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : 𝒴 => μ₂ y ≤ μ₁ y)
      (fun y => |μ₁ y - μ₂ y|)]
    have h1 : ∑ y ∈ Apos, |μ₁ y - μ₂ y| = ∑ y ∈ Apos, (μ₁ y - μ₂ y) :=
      Finset.sum_congr rfl fun y hy => abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hy).2)
    have h2 : ∑ y ∈ Finset.univ.filter (fun y => ¬ μ₂ y ≤ μ₁ y), |μ₁ y - μ₂ y| =
        ∑ y ∈ Finset.univ.filter (fun y => ¬ μ₂ y ≤ μ₁ y), (μ₂ y - μ₁ y) :=
      Finset.sum_congr rfl fun y hy => by
        have hlt : μ₁ y < μ₂ y := not_le.mp (Finset.mem_filter.mp hy).2
        rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
    rw [h1, h2, ← hpos_neg]
    ring
  have hbdd : BddAbove (Set.range fun A : Finset 𝒴 => |∑ x ∈ A, μ₁ x - ∑ x ∈ A, μ₂ x|) :=
    Set.Finite.bddAbove (Set.finite_range _)
  have hle_tv : ∑ y ∈ Apos, (μ₁ y - μ₂ y) ≤ tvDist μ₁ μ₂ := by
    have hle := le_ciSup hbdd Apos
    have hnn : 0 ≤ ∑ y ∈ Apos, (μ₁ y - μ₂ y) :=
      Finset.sum_nonneg fun y hy => sub_nonneg.mpr (Finset.mem_filter.mp hy).2
    rw [← Finset.sum_sub_distrib, abs_of_nonneg hnn] at hle
    exact hle
  have htv_le : tvDist μ₁ μ₂ ≤ ∑ y ∈ Apos, (μ₁ y - μ₂ y) := by
    refine ciSup_le ?_
    intro A
    rw [← Finset.sum_sub_distrib]
    have hA_le : ∑ x ∈ A, (μ₁ x - μ₂ x) ≤ ∑ y ∈ Apos, (μ₁ y - μ₂ y) := by
      rw [← Finset.sum_filter_add_sum_filter_not A (fun y => μ₂ y ≤ μ₁ y) (fun y => μ₁ y - μ₂ y)]
      have h1 : ∑ y ∈ A.filter (fun y => μ₂ y ≤ μ₁ y), (μ₁ y - μ₂ y) ≤ ∑ y ∈ Apos, (μ₁ y - μ₂ y) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun y hy =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩)
          (fun y hy _ => sub_nonneg.mpr (Finset.mem_filter.mp hy).2)
      have h2 : ∑ y ∈ A.filter (fun y => ¬ μ₂ y ≤ μ₁ y), (μ₁ y - μ₂ y) ≤ 0 :=
        Finset.sum_nonpos fun y hy => by
          have := not_le.mp (Finset.mem_filter.mp hy).2; linarith
      linarith
    have hA_neg : -(∑ x ∈ A, (μ₁ x - μ₂ x)) ≤ ∑ y ∈ Apos, (μ₁ y - μ₂ y) := by
      rw [← Finset.sum_neg_distrib]
      have hsub : ∑ x ∈ A, -(μ₁ x - μ₂ x) = ∑ x ∈ A, (μ₂ x - μ₁ x) :=
        Finset.sum_congr rfl fun x _ => by ring
      rw [hsub, ← Finset.sum_filter_add_sum_filter_not A (fun y => ¬ μ₂ y ≤ μ₁ y) (fun y => μ₂ y - μ₁ y)]
      have h1 : ∑ y ∈ A.filter (fun y => ¬ μ₂ y ≤ μ₁ y), (μ₂ y - μ₁ y) ≤
          ∑ y ∈ Finset.univ.filter (fun y => ¬ μ₂ y ≤ μ₁ y), (μ₂ y - μ₁ y) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact hy.2)
          (fun y hy _ => by have := not_le.mp (Finset.mem_filter.mp hy).2; linarith)
      have h2 : ∑ y ∈ A.filter (fun y => ¬ ¬ μ₂ y ≤ μ₁ y), (μ₂ y - μ₁ y) ≤ 0 :=
        Finset.sum_nonpos fun y hy => by
          have := not_not.mp (Finset.mem_filter.mp hy).2; linarith
      linarith [hpos_neg]
    exact abs_le.mpr ⟨by linarith, hA_le⟩
  linarith

lemma condExp_indicator_add {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (P : Matrix 𝒴 𝒴 ℝ) (G : Filtration ℕ mΩ) (Y : ℕ → Ω → 𝒴)
    (hmarkov : IsMarkovWrt Pr P G Y) :
    ∀ m t : ℕ, ∀ y : 𝒴,
      Pr[{ω | Y (m + t) ω = y}.indicator (fun _ => (1 : ℝ)) | G m] =ᵐ[Pr]
        fun ω => (P ^ t) (Y m ω) y := by
  intro m t
  induction t with
  | zero =>
    intro y
    have hm : Measurable[G m] ({ω | Y m ω = y}.indicator (fun _ => (1 : ℝ))) :=
      (measurable_const.indicator (measurableSet_singleton y)).comp (hmarkov.1 m)
    have heq : ({ω | Y (m + 0) ω = y}.indicator (fun _ => (1 : ℝ))) =
        fun ω => (P ^ 0) (Y m ω) y := by
      ext ω
      simp only [Nat.add_zero, Set.indicator_apply, Set.mem_ofPred_eq, pow_zero, Matrix.one_apply,
        eq_comm]
    have hce := condExp_of_stronglyMeasurable (μ := Pr) (G.le m) hm.stronglyMeasurable
      (Integrable.of_bound ((hm.mono (G.le m) le_rfl).aestronglyMeasurable) 1
        (Eventually.of_forall fun ω => by
          simp [Set.indicator_apply]; split_ifs <;> norm_num))
    rw [← heq]
    exact EventuallyEq.of_eq hce
  | succ t ih =>
    intro y
    have hle : G m ≤ G (m + t) := G.mono (by omega)
    have htower : Pr[{ω | Y (m + (t + 1)) ω = y}.indicator (fun _ => (1 : ℝ)) | G m] =ᵐ[Pr]
        Pr[Pr[{ω | Y (m + (t + 1)) ω = y}.indicator (fun _ => (1 : ℝ)) | G (m + t)] | G m] :=
      (condExp_condExp_of_le hle (G.le (m + t))).symm
    have h1 : Pr[{ω | Y (m + t + 1) ω = y}.indicator (fun _ => (1 : ℝ)) | G (m + t)] =ᵐ[Pr]
        fun ω => P (Y (m + t) ω) y := hmarkov.2 (m + t) y
    have hdec : (fun ω => P (Y (m + t) ω) y) =
        ∑ z : 𝒴, (fun ω => P z y • ({ω' | Y (m + t) ω' = z}.indicator (fun _ => (1 : ℝ)) ω)) := by
      ext ω
      simp only [Finset.sum_apply, smul_eq_mul, Set.indicator_apply, Set.mem_ofPred_eq, mul_ite,
        mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      simp
    have hint : ∀ z : 𝒴, Integrable (fun ω => P z y •
        ({ω' | Y (m + t) ω' = z}.indicator (fun _ => (1 : ℝ)) ω)) Pr := fun z => by
      have hm : Measurable ({ω' | Y (m + t) ω' = z}.indicator (fun _ => (1 : ℝ))) :=
        (measurable_const.indicator (measurableSet_singleton z)).comp
          ((hmarkov.1 (m + t)).mono (G.le (m + t)) le_rfl)
      exact (Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
        simp [Set.indicator_apply]; split_ifs <;> norm_num)).smul (P z y)
    have hce_sum : Pr[fun ω => P (Y (m + t) ω) y | G m] =ᵐ[Pr]
        fun ω => ∑ z : 𝒴, P z y * Pr[{ω' | Y (m + t) ω' = z}.indicator (fun _ => (1 : ℝ)) | G m] ω := by
      rw [hdec]
      refine (condExp_finsetSum (fun z _ => hint z) (G m)).trans ?_
      have hsmul : ∀ z : 𝒴,
          Pr[fun ω => P z y • ({ω' | Y (m + t) ω' = z}.indicator (fun _ => (1 : ℝ)) ω) | G m] =ᵐ[Pr]
          fun ω => P z y * Pr[{ω' | Y (m + t) ω' = z}.indicator (fun _ => (1 : ℝ)) | G m] ω := fun z =>
        condExp_smul (P z y) _ (G m)
      have hall := eventually_all.mpr hsmul
      filter_upwards [hall] with ω hω
      simp only [Finset.sum_apply, hω]
    have hall_ih := eventually_all.mpr ih
    refine htower.trans ((condExp_congr_ae h1).trans (hce_sum.trans ?_))
    filter_upwards [hall_ih] with ω hω
    simp only [hω, pow_succ, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ => mul_comm _ _

/-! ### Part 4: Integrability, Gradient Continuity, and `lemma_A_3`, `lemma_A_4`, `lemma_A_6` -/

lemma dualSeminorm_gradient_moreauM_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (s : E → ℝ) (L θ : ℝ) (hs : IsSmoothNorm s L) (hθ : 0 < θ)
    (x₁ x₂ v : E) :
    |fderiv ℝ (moreauM s θ) x₁ v - fderiv ℝ (moreauM s θ) x₂ v| ≤
      (L / θ) * s (x₁ - x₂) * s v := by
  set e := toEucEquiv E
  set normC := normSeminormPull e
  set normS := normFunSeminormPull e s hs.1
  have hc_def : ∀ z, normC z = 0 → z = 0 := fun z hz => by
    have h0 : e.symm z = 0 := norm_eq_zero.mp hz
    simpa using congrArg e h0
  have hs_def : ∀ z, normS z = 0 → z = 0 := fun z hz => by
    have h0 : e.symm z = 0 := (hs.1.1 (e.symm z)).mp hz
    simpa using congrArg e h0
  have hg := isSmoothWrtNorm_of_isSmoothNorm s L hs
  have hMsm := isSmoothWrtNorm_moreauEnvelope normC normS hθ hs.2.1 hc_def hg
  have hMeq : moreauM s θ = (moreauEnvelope normC normS θ) ∘ e := by
    ext z; exact (moreauEnvelope_eq_moreauM s hs.1 θ z).symm
  have hf : ∀ x : E, fderiv ℝ (moreauM s θ) x v =
      inner ℝ (gradient (moreauEnvelope normC normS θ) (e x)) (e v) := fun x => by
    have hfd : HasFDerivAt (moreauM s θ)
        (fderiv ℝ (moreauEnvelope normC normS θ) (e x) ∘L e.toContinuousLinearMap) x := by
      rw [hMeq]
      exact (hMsm.2.1 (e x)).hasFDerivAt.comp x e.hasFDerivAt
    rw [hfd.fderiv, ContinuousLinearMap.comp_apply, ← toDual_gradient,
      InnerProductSpace.toDual_apply_apply]
    rfl
  rw [hf x₁, hf x₂, ← inner_sub_left]
  have hcs := abs_inner_le_dualSeminorm_mul normS hs_def
    (gradient (moreauEnvelope normC normS θ) (e x₁) - gradient (moreauEnvelope normC normS θ) (e x₂))
    (e v)
  have hlip := dualSeminorm_gradient_sub_le normS hs_def (div_pos hs.2.1 hθ) hMsm (e x₁) (e x₂)
  have hsn : normS (e x₁ - e x₂) = s (x₁ - x₂) := by
    rw [← map_sub, normFunSeminormPull_apply, ContinuousLinearEquiv.symm_apply_apply]
  have hsv : normS (e v) = s v := by
    rw [normFunSeminormPull_apply, ContinuousLinearEquiv.symm_apply_apply]
  rw [hsn] at hlip
  rw [hsv] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right hlip (by
    have := apply_nonneg normS (e v); rwa [hsv] at this))

lemma fderiv_moreauM_sub_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (s : E → ℝ) (L θ : ℝ) (hs : IsSmoothNorm s L) (hθ : 0 < θ)
    (x v : E) :
    |fderiv ℝ (moreauM s θ) x v| ≤ (L / θ) * s x * s v := by
  have h0 : fderiv ℝ (moreauM s θ) 0 v = 0 := by
    set e := toEucEquiv E
    set normC := normSeminormPull e
    set normS := normFunSeminormPull e s hs.1
    have hc_def : ∀ z, normC z = 0 → z = 0 := fun z hz => by
      have h0 : e.symm z = 0 := norm_eq_zero.mp hz
      simpa using congrArg e h0
    have hg := isSmoothWrtNorm_of_isSmoothNorm s L hs
    have hMsm := isSmoothWrtNorm_moreauEnvelope normC normS hθ hs.2.1 hc_def hg
    have hMeq : moreauM s θ = (moreauEnvelope normC normS θ) ∘ e := by
      ext z; exact (moreauEnvelope_eq_moreauM s hs.1 θ z).symm
    have hfd : HasFDerivAt (moreauM s θ)
        (fderiv ℝ (moreauEnvelope normC normS θ) (e 0) ∘L e.toContinuousLinearMap) 0 := by
      rw [hMeq]
      exact (hMsm.2.1 (e 0)).hasFDerivAt.comp 0 e.hasFDerivAt
    rw [hfd.fderiv, ContinuousLinearMap.comp_apply, ← toDual_gradient,
      InnerProductSpace.toDual_apply_apply, map_zero,
      gradient_moreauEnvelope_zero normC normS hθ hs.2.1 hc_def hg, inner_zero_left]
  simpa [h0, sub_zero] using dualSeminorm_gradient_moreauM_le s L θ hs hθ x 0 v

lemma continuous_fderiv_moreauM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (s : E → ℝ) (L θ : ℝ) (hs : IsSmoothNorm s L) (hθ : 0 < θ) :
    Continuous (fun x : E => fderiv ℝ (moreauM s θ) x) := by
  have hL : 0 < L := hs.2.1
  let normS : Seminorm ℝ E := Seminorm.of s hs.1.2.1 (fun c x => by simpa using hs.1.2.2 c x)
  obtain ⟨C, hC0, hC⟩ := normS.bound_of_continuous_normedSpace (seminorm_continuous_of_finiteDimensional normS)
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hLip : ∀ x₁ x₂ : E, ‖fderiv ℝ (moreauM s θ) x₁ - fderiv ℝ (moreauM s θ) x₂‖ ≤
      (L / θ) * C ^ 2 * ‖x₁ - x₂‖ := fun x₁ x₂ => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [sub_apply, Real.norm_eq_abs]
    have h1 := dualSeminorm_gradient_moreauM_le s L θ hs hθ x₁ x₂ v
    have hs1 : s (x₁ - x₂) ≤ C * ‖x₁ - x₂‖ := hC (x₁ - x₂)
    have hs2 : s v ≤ C * ‖v‖ := hC v
    have hnnv : 0 ≤ s v := apply_nonneg normS v
    calc |fderiv ℝ (moreauM s θ) x₁ v - fderiv ℝ (moreauM s θ) x₂ v|
        ≤ (L / θ) * s (x₁ - x₂) * s v := h1
      _ ≤ (L / θ) * (C * ‖x₁ - x₂‖) * (C * ‖v‖) := by gcongr
      _ = (L / θ) * C ^ 2 * ‖x₁ - x₂‖ * ‖v‖ := by ring
  refine ⟨ε / ((L / θ) * C ^ 2 + 1), by positivity, fun {x} hx => ?_⟩
  rw [dist_eq_norm] at hx ⊢
  have hpos_coef : 0 < (L / θ) * C ^ 2 := by positivity
  calc ‖fderiv ℝ (moreauM s θ) x - fderiv ℝ (moreauM s θ) x₀‖
      ≤ (L / θ) * C ^ 2 * ‖x - x₀‖ := hLip x x₀
    _ < (L / θ) * C ^ 2 * (ε / ((L / θ) * C ^ 2 + 1)) :=
        mul_lt_mul_of_pos_left hx hpos_coef
    _ ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

lemma exists_ae_norm_saIter_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (Pr : Measure Ω) (P : Matrix 𝒴 𝒴 ℝ) (μ : 𝒴 → ℝ)
    (β A₁ B₁ A₂ B₂ : ℝ) (α : ℕ → ℝ)
    (F : E → 𝒴 → E) (x₀ xstar : E) (Y : ℕ → Ω → 𝒴) (G : Filtration ℕ mΩ) (w : ℕ → Ω → E)
    (hinst : IsSAInstance Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ ω ∂Pr, ‖saIter F α x₀ Y w k ω‖ ≤ M := by
  have hae : ∀ᵐ ω ∂Pr, ∀ j, ‖w j ω‖ ≤ A₂ * ‖saIter F α x₀ Y w j ω‖ + B₂ :=
    ae_all_iff.mpr hinst.2.2.2.2.2.2.2.2.2
  have hA₁ : 0 < A₁ := hinst.1.1
  have hB₁ : 0 < B₁ := hinst.1.2.1
  have hA₂ : 0 < A₂ := hinst.2.2.2.2.2.1
  have hB₂ : 0 < B₂ := hinst.2.2.2.2.2.2.1
  have hF_norm : ∀ z y, ‖F z y‖ ≤ A₁ * ‖z‖ + B₁ := fun z y => by
    have h1 := norm_add_le (F z y - F 0 y) (F 0 y)
    rw [sub_add_cancel] at h1
    have h2 := hinst.1.2.2.1 z 0 y
    rw [sub_zero] at h2
    linarith [hinst.1.2.2.2 y]
  induction k with
  | zero => exact ⟨‖x₀‖, norm_nonneg _, Eventually.of_forall fun _ => le_rfl⟩
  | succ k ih =>
    obtain ⟨M, hM0, hM⟩ := ih
    refine ⟨M + |α k| * ((A₁ + A₂ + 1) * M + (B₁ + B₂)), by positivity, ?_⟩
    filter_upwards [hae, hM] with ω hω hMk
    rw [saIter]
    set xk := saIter F α x₀ Y w k ω
    have h1 := norm_add_le (F xk (Y k ω) - xk) (w k ω)
    have h2 := norm_sub_le (F xk (Y k ω)) xk
    have hstep : ‖F xk (Y k ω) - xk + w k ω‖ ≤ (A₁ + A₂ + 1) * M + (B₁ + B₂) := by
      have hk := hω k
      nlinarith [hF_norm xk (Y k ω)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact add_le_add hMk (mul_le_mul_of_nonneg_left hstep (abs_nonneg _))

lemma memLp_top_comp_saIter {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (Pr : Measure Ω) (P : Matrix 𝒴 𝒴 ℝ) (μ : 𝒴 → ℝ)
    (β A₁ B₁ A₂ B₂ : ℝ) (α : ℕ → ℝ)
    (F : E → 𝒴 → E) (x₀ xstar : E) (Y : ℕ → Ω → 𝒴) (G : Filtration ℕ mΩ) (w : ℕ → Ω → E)
    (hinst : IsSAInstance Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w)
    {g : E → E'} (hg : Continuous g) (k : ℕ) :
    MemLp (fun ω => g (saIter F α x₀ Y w k ω)) ⊤ Pr := by
  obtain ⟨M, _hM0, hM⟩ := exists_ae_norm_saIter_le Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w hinst k
  obtain ⟨Cg, hCg⟩ := (isCompact_closedBall (0 : E) M).exists_bound_of_continuousOn hg.continuousOn
  have hm : AEStronglyMeasurable (fun ω => g (saIter F α x₀ Y w k ω)) Pr :=
    hg.comp_aestronglyMeasurable ((hinst.2.2.2.2.1 k).mono (G.le k) le_rfl).aestronglyMeasurable
  refine memLp_top_of_bound hm Cg ?_
  filter_upwards [hM] with ω hω
  exact hCg _ (mem_closedBall_zero_iff.mpr hω)

lemma integrable_comp_saIter {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (Pr : Measure Ω) [IsFiniteMeasure Pr] (P : Matrix 𝒴 𝒴 ℝ) (μ : 𝒴 → ℝ)
    (β A₁ B₁ A₂ B₂ : ℝ) (α : ℕ → ℝ)
    (F : E → 𝒴 → E) (x₀ xstar : E) (Y : ℕ → Ω → 𝒴) (G : Filtration ℕ mΩ) (w : ℕ → Ω → E)
    (hinst : IsSAInstance Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w)
    {g : E → E'} (hg : Continuous g) (k : ℕ) :
    Integrable (fun ω => g (saIter F α x₀ Y w k ω)) Pr :=
  (memLp_top_comp_saIter Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w hinst hg k).integrable le_top

lemma integrable_w {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (Pr : Measure Ω) [IsFiniteMeasure Pr] (P : Matrix 𝒴 𝒴 ℝ) (μ : 𝒴 → ℝ)
    (β A₁ B₁ A₂ B₂ : ℝ) (α : ℕ → ℝ)
    (F : E → 𝒴 → E) (x₀ xstar : E) (Y : ℕ → Ω → 𝒴) (G : Filtration ℕ mΩ) (w : ℕ → Ω → E)
    (hinst : IsSAInstance Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w) (k : ℕ) :
    Integrable (w k) Pr := by
  obtain ⟨M, _hM0, hM⟩ := exists_ae_norm_saIter_le Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w hinst k
  have hm : Measurable (w k) := hinst.2.2.2.2.2.2.2.1 k
  have hA₂ : 0 ≤ A₂ := hinst.2.2.2.2.2.1.le
  refine (memLp_top_of_bound hm.aestronglyMeasurable (A₂ * M + B₂) ?_).integrable le_top
  filter_upwards [hinst.2.2.2.2.2.2.2.2.2 k, hM] with ω hω hMk
  exact hω.trans (by nlinarith)

lemma integrable_eval_saIter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (Pr : Measure Ω) [IsFiniteMeasure Pr] (P : Matrix 𝒴 𝒴 ℝ) (μ : 𝒴 → ℝ)
    (β A₁ B₁ A₂ B₂ : ℝ) (α : ℕ → ℝ)
    (F : E → 𝒴 → E) (x₀ xstar : E) (Y : ℕ → Ω → 𝒴) (G : Filtration ℕ mΩ) (w : ℕ → Ω → E)
    (hinst : IsSAInstance Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w) (j m : ℕ) :
    Integrable (fun ω => F (saIter F α x₀ Y w j ω) (Y m ω)) Pr := by
  have heq : (fun ω => F (saIter F α x₀ Y w j ω) (Y m ω)) = fun ω =>
      ∑ y : 𝒴, ({ω' | Y m ω' = y}.indicator (fun _ => (1 : ℝ)) ω) •
        F (saIter F α x₀ Y w j ω) y := by
    ext ω
    simp [Set.indicator_apply]
  rw [heq]
  refine integrable_finsetSum Finset.univ fun y _ => ?_
  have hind : Measurable (fun ω => ({ω' | Y m ω' = y}.indicator (fun _ => (1 : ℝ)) ω)) :=
    (measurable_const.indicator (measurableSet_singleton y)).comp
      ((hinst.2.2.2.1.1 m).mono (G.le m) le_rfl)
  have hFy : Continuous (fun z => F z y) := by
    rw [Metric.continuous_iff]
    intro z₀ ε hε
    refine ⟨ε / (A₁ + 1), div_pos hε (by linarith [hinst.1.1]), fun {z} hz => ?_⟩
    rw [dist_eq_norm] at hz ⊢
    calc ‖F z y - F z₀ y‖ ≤ A₁ * ‖z - z₀‖ := hinst.1.2.2.1 z z₀ y
      _ < A₁ * (ε / (A₁ + 1)) := mul_lt_mul_of_pos_left hz hinst.1.1
      _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by linarith [hinst.1.1])]; nlinarith
  exact (integrable_comp_saIter Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w hinst hFy j).bdd_smul
    1 hind.aestronglyMeasurable (Eventually.of_forall fun ω => by
      simp [Set.indicator_apply]; split_ifs <;> norm_num)

lemma integrable_fderiv_moreauM_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (Pr : Measure Ω) [IsFiniteMeasure Pr] (P : Matrix 𝒴 𝒴 ℝ) (μ : 𝒴 → ℝ)
    (β A₁ B₁ A₂ B₂ : ℝ) (s : E → ℝ) (L ℓ u θ : ℝ) (hsm : IsSmoothingData s L ℓ u θ β)
    (α : ℕ → ℝ) (F : E → 𝒴 → E) (x₀ xstar : E) (Y : ℕ → Ω → 𝒴) (G : Filtration ℕ mΩ) (w : ℕ → Ω → E)
    (hinst : IsSAInstance Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w)
    (j : ℕ) {Z : Ω → E} (hZ : Integrable Z Pr) :
    Integrable (fun ω => fderiv ℝ (moreauM s θ) (saIter F α x₀ Y w j ω - xstar) (Z ω)) Pr := by
  have hc : Continuous (fun z : E => fderiv ℝ (moreauM s θ) (z - xstar)) :=
    (continuous_fderiv_moreauM s L θ hsm.1 hsm.2.2.2.2.1).comp (continuous_id.sub continuous_const)
  have hmem := memLp_top_comp_saIter Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w hinst hc j
  exact memLp_one_iff_integrable.mp
    ((ContinuousLinearMap.apply ℝ ℝ (E := E)).memLp_of_bilin 1 (memLp_one_iff_integrable.mpr hZ) hmem)

lemma sigmaF_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (Pr : Measure Ω) (P : Matrix 𝒴 𝒴 ℝ) (μ : 𝒴 → ℝ)
    (β A₁ B₁ A₂ B₂ : ℝ) (α : ℕ → ℝ)
    (F : E → 𝒴 → E) (x₀ xstar : E) (Y : ℕ → Ω → 𝒴) (G : Filtration ℕ mΩ) (w : ℕ → Ω → E)
    (hinst : IsSAInstance Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w) (k : ℕ) :
    sigmaF (saIter F α x₀ Y w) Y w k ≤ mΩ := by
  refine sup_le ?_ ((hinst.2.2.2.2.1 k).mono (G.le k) le_rfl).comap_le
  refine iSup₂_le fun i _ => sup_le (sup_le ?_ ?_) ?_
  · exact ((hinst.2.2.2.2.1 i).mono (G.le i) le_rfl).comap_le
  · exact ((hinst.2.2.2.1.1 i).mono (G.le i) le_rfl).comap_le
  · exact (hinst.2.2.2.2.2.2.2.1 i).comap_le

lemma integral_T2_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (Pr : Measure Ω) [IsProbabilityMeasure Pr] (P : Matrix 𝒴 𝒴 ℝ) (μ : 𝒴 → ℝ)
    (β A₁ B₁ A₂ B₂ : ℝ) (s : E → ℝ) (L ℓ u θ : ℝ) (hsm : IsSmoothingData s L ℓ u θ β)
    (α : ℕ → ℝ) (F : E → 𝒴 → E) (x₀ xstar : E) (Y : ℕ → Ω → 𝒴) (G : Filtration ℕ mΩ) (w : ℕ → Ω → E)
    (hinst : IsSAInstance Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w) (k : ℕ) :
    ∫ ω, α k * fderiv ℝ (moreauM s θ) (saIter F α x₀ Y w k ω - xstar) (w k ω) ∂Pr = 0 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let b := Module.finBasis ℝ E
  have hdec : ∀ ω, fderiv ℝ (moreauM s θ) (saIter F α x₀ Y w k ω - xstar) (w k ω) =
      ∑ i, (fderiv ℝ (moreauM s θ) (saIter F α x₀ Y w k ω - xstar) (b i)) *
        (b.equivFun (w k ω) i) := fun ω => by
    conv_lhs => rw [← b.sum_equivFun (w k ω)]
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  rw [integral_const_mul]
  simp_rw [hdec]
  have hm_le : sigmaF (saIter F α x₀ Y w) Y w k ≤ mΩ :=
    sigmaF_le Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w hinst k
  have hwi := integrable_w Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w hinst k
  have hcoord : ∀ i, ∫ ω, fderiv ℝ (moreauM s θ) (saIter F α x₀ Y w k ω - xstar) (b i) *
      (b.equivFun (w k ω) i) ∂Pr = 0 := by
    intro i
    let Li : E →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp (b.equivFunL.toContinuousLinearMap)
    have hce_Li : Pr[fun ω => b.equivFun (w k ω) i | sigmaF (saIter F α x₀ Y w) Y w k] =ᵐ[Pr] 0 := by
      have hcomp := Li.comp_condExp_comm hwi (m := sigmaF (saIter F α x₀ Y w) Y w k)
      have hw0 := hinst.2.2.2.2.2.2.2.2.1 k
      filter_upwards [hcomp, hw0] with ω hc h0
      change Pr[Li ∘ w k | sigmaF (saIter F α x₀ Y w) Y w k] ω = 0
      rw [← hc]
      simp [Function.comp_apply, h0]
    let gi : Ω → ℝ := fun ω => fderiv ℝ (moreauM s θ) (saIter F α x₀ Y w k ω - xstar) (b i)
    have hgi_sm : StronglyMeasurable[sigmaF (saIter F α x₀ Y w) Y w k] gi := by
      have hx_meas : Measurable[sigmaF (saIter F α x₀ Y w) Y w k] (saIter F α x₀ Y w k) :=
        measurable_iff_comap_le.mpr le_sup_right
      have hcont : Continuous (fun z : E => fderiv ℝ (moreauM s θ) (z - xstar) (b i)) :=
        ((ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp
          (continuous_fderiv_moreauM s L θ hsm.1 hsm.2.2.2.2.1)).comp
            (continuous_id.sub continuous_const)
      exact (hcont.measurable.comp hx_meas).stronglyMeasurable
    have hci_int : Integrable (fun ω => b.equivFun (w k ω) i) Pr := Li.integrable_comp hwi
    have hmul_int : Integrable (fun ω => gi ω * b.equivFun (w k ω) i) Pr := by
      have hcont : Continuous (fun z : E => fderiv ℝ (moreauM s θ) (z - xstar) (b i)) :=
        ((ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp
          (continuous_fderiv_moreauM s L θ hsm.1 hsm.2.2.2.2.1)).comp
            (continuous_id.sub continuous_const)
      have hmem := memLp_top_comp_saIter Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w hinst hcont k
      exact memLp_one_iff_integrable.mp
        ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hmem (memLp_one_iff_integrable.mpr hci_int))
    have hpull := condExp_mul_of_stronglyMeasurable_left hgi_sm hmul_int hci_int
    rw [← integral_condExp hm_le]
    have hzero_ae : Pr[fun ω => gi ω * b.equivFun (w k ω) i | sigmaF (saIter F α x₀ Y w) Y w k] =ᵐ[Pr] 0 := by
      filter_upwards [hpull, hce_Li] with ω hp hc
      change Pr[gi * (fun ω' => b.equivFun (w k ω') i) | sigmaF (saIter F α x₀ Y w) Y w k] ω = 0
      rw [hp, Pi.mul_apply, hc, Pi.zero_apply, mul_zero]
    rw [integral_congr_ae hzero_ae]
    simp
  have hint_sum : ∀ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ E))),
      Integrable (fun ω => fderiv ℝ (moreauM s θ) (saIter F α x₀ Y w k ω - xstar) (b i) *
        b.equivFun (w k ω) i) Pr := fun i _ => by
    let Li : E →L[ℝ] ℝ := (ContinuousLinearMap.proj i).comp (b.equivFunL.toContinuousLinearMap)
    have hcont : Continuous (fun z : E => fderiv ℝ (moreauM s θ) (z - xstar) (b i)) :=
      ((ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp
        (continuous_fderiv_moreauM s L θ hsm.1 hsm.2.2.2.2.1)).comp
          (continuous_id.sub continuous_const)
    have hmem := memLp_top_comp_saIter Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w hinst hcont k
    exact memLp_one_iff_integrable.mp
      ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hmem
        (memLp_one_iff_integrable.mpr (Li.integrable_comp hwi)))
  rw [integral_finsetSum _ hint_sum]
  simp_rw [hcoord]
  simp


/-! ### Part 5: `lemma_A_3`, `lemma_A_4`, `lemma_A_6`, `theorem_A_1`, `theorem_2_1` -/

lemma norm_sq_le_moreauM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (s : E → ℝ) (L ℓ u θ : ℝ) (hs : IsSmoothNorm s L) (hℓ : 0 < ℓ) (hu : 0 < u)
    (hcmp : ∀ x, ℓ * s x ≤ ‖x‖ ∧ ‖x‖ ≤ u * s x) (hθ : 0 < θ) (z : E) :
    ‖z‖ ^ 2 ≤ 2 * (1 + θ * u ^ 2) * moreauM s θ z := by
  obtain ⟨_, m, _, hm_eq, hm_bd⟩ := proposition_A_1 s L ℓ u θ hs hℓ hu hcmp hθ
  have h1 := pow_le_pow_left₀ (norm_nonneg z) (hm_bd z).2 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
  rw [hm_eq]
  linarith

lemma moreauM_le_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (s : E → ℝ) (L ℓ u θ : ℝ) (hs : IsSmoothNorm s L) (hℓ : 0 < ℓ) (hu : 0 < u)
    (hcmp : ∀ x, ℓ * s x ≤ ‖x‖ ∧ ‖x‖ ≤ u * s x) (hθ : 0 < θ) (z : E) :
    2 * (1 + θ * ℓ ^ 2) * moreauM s θ z ≤ ‖z‖ ^ 2 := by
  obtain ⟨_, m, hm_nf, hm_eq, hm_bd⟩ := proposition_A_1 s L ℓ u θ hs hℓ hu hcmp hθ
  have hm_nn : 0 ≤ m z := by
    have h0 : m 0 = 0 := (hm_nf.1 0).mpr rfl
    have hadd := hm_nf.2.1 z (-z)
    rw [add_neg_cancel, h0] at hadd
    have hneg : m (-z) = m z := by
      have := hm_nf.2.2 (-1) z
      simpa using this
    linarith
  have h1 := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hm_nn) (hm_bd z).1 2
  rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
  rw [hm_eq]
  linarith

lemma moreauM_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (s : E → ℝ) (L ℓ u θ : ℝ) (hs : IsSmoothNorm s L) (hℓ : 0 < ℓ) (hu : 0 < u)
    (hcmp : ∀ x, ℓ * s x ≤ ‖x‖ ∧ ‖x‖ ≤ u * s x) (hθ : 0 < θ) (z : E) :
    0 ≤ moreauM s θ z := by
  obtain ⟨_, m, _, hm_eq, _⟩ := proposition_A_1 s L ℓ u θ hs hℓ hu hcmp hθ
  rw [hm_eq]
  exact mul_nonneg (by positivity) (sq_nonneg _)

lemma isNormFun_nonneg_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : E → ℝ} (hs : IsNormFun s) (x : E) : 0 ≤ s x := by
  have h0 : s 0 = 0 := (hs.1 0).mpr rfl
  have hadd := hs.2.1 x (-x)
  rw [add_neg_cancel, h0] at hadd
  have hneg : s (-x) = s x := by
    have := hs.2.2 (-1) x
    simpa using this
  linarith

lemma quad_moreauM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (s : E → ℝ) (L ℓ u θ : ℝ) (hs : IsSmoothNorm s L) (hℓ : 0 < ℓ) (hu : 0 < u)
    (hcmp : ∀ x, ℓ * s x ≤ ‖x‖ ∧ ‖x‖ ≤ u * s x) (hθ : 0 < θ)
    {c A B : ℝ} (hc : 0 ≤ c) (x xstar : E) :
    c * (A * ‖x - xstar‖ + (A * ‖xstar‖ + B)) ^ 2 ≤
      (4 * c * A ^ 2 * (1 + θ * u ^ 2)) * moreauM s θ (x - xstar) +
        (2 * c) * (A * ‖xstar‖ + B) ^ 2 := by
  have hq : (A * ‖x - xstar‖ + (A * ‖xstar‖ + B)) ^ 2 ≤
      4 * A ^ 2 * (1 + θ * u ^ 2) * moreauM s θ (x - xstar) + 2 * (A * ‖xstar‖ + B) ^ 2 := by
    have hm := norm_sq_le_moreauM s L ℓ u θ hs hℓ hu hcmp hθ (x - xstar)
    nlinarith [sq_nonneg (A * ‖x - xstar‖ - (A * ‖xstar‖ + B)), sq_nonneg A]
  exact (mul_le_mul_of_nonneg_left hq hc).trans_eq (by ring)

lemma s_le_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : E → ℝ) (ℓ : ℝ) (hℓ : 0 < ℓ) (hcmp : ∀ x, ℓ * s x ≤ ‖x‖) {v : E} {r : ℝ}
    (hv : ‖v‖ ≤ r) : s v ≤ r / ℓ :=
  ((le_div_iff₀' hℓ).mpr (hcmp v)).trans (div_le_div_of_nonneg_right hv hℓ.le)

lemma pathwise_T31_T32 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (Pr : Measure Ω) (P : Matrix 𝒴 𝒴 ℝ) (μ : 𝒴 → ℝ)
    (β A₁ B₁ A₂ B₂ : ℝ) (s : E → ℝ) (L ℓ u θ : ℝ) (hsm : IsSmoothingData s L ℓ u θ β)
    (α : ℕ → ℝ) (hpos : ∀ k, 0 < α k)
    (F : E → 𝒴 → E) (x₀ xstar : E) (Y : ℕ → Ω → 𝒴) (G : Filtration ℕ mΩ) (w : ℕ → Ω → E)
    (hinst : IsSAInstance Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w)
    (hchain : IsStochastic P ∧ IsDist μ)
    (k t : ℕ) (_htk : t ≤ k) (hwin : winSum α (k - t) k ≤ 1 / (4 * Aconst A₁ A₂))
    (ω : Ω) (hw : ∀ j, ‖w j ω‖ ≤ A₂ * ‖saIter F α x₀ Y w j ω‖ + B₂) :
    T31 s θ F μ (saIter F α x₀ Y w) Y xstar k (k - t) ω ≤
      16 * L * Aconst A₁ A₂ ^ 2 * (1 + θ * u ^ 2) * winSum α (k - t) k / (θ * ℓ ^ 2) *
          moreauM s θ (saIter F α x₀ Y w k ω - xstar) +
        8 * L * winSum α (k - t) k / (θ * ℓ ^ 2) * (Aconst A₁ A₂ * ‖xstar‖ + Bconst B₁ B₂) ^ 2 ∧
    T32 s θ F μ (saIter F α x₀ Y w) Y xstar k (k - t) ω ≤
      64 * L * Aconst A₁ A₂ ^ 2 * (1 + θ * u ^ 2) * winSum α (k - t) k / (θ * ℓ ^ 2) *
          moreauM s θ (saIter F α x₀ Y w k ω - xstar) +
        32 * L * winSum α (k - t) k / (θ * ℓ ^ 2) * (Aconst A₁ A₂ * ‖xstar‖ + Bconst B₁ B₂) ^ 2 := by
  have hL : 0 < L := hsm.1.2.1
  have hℓ : 0 < ℓ := hsm.2.1
  have hu : 0 < u := hsm.2.2.1
  have hcmp := hsm.2.2.2.1
  have hθ : 0 < θ := hsm.2.2.2.2.1
  have hA₁ : 0 < A₁ := hinst.1.1
  have hB₁ : 0 < B₁ := hinst.1.2.1
  have hA₂ : 0 < A₂ := hinst.2.2.2.2.2.1
  have hB₂ : 0 < B₂ := hinst.2.2.2.2.2.2.1
  let A := Aconst A₁ A₂
  let B := Bconst B₁ B₂
  have hA : 0 < A := by dsimp [A, Aconst]; linarith
  have hB : 0 ≤ B := by dsimp [B, Bconst]; linarith
  let W := winSum α (k - t) k
  have hW : 0 ≤ W := Finset.sum_nonneg fun j _ => (hpos j).le
  set xk := saIter F α x₀ Y w k ω
  set xm := saIter F α x₀ Y w (k - t) ω
  let Q := A * ‖xk - xstar‖ + (A * ‖xstar‖ + B)
  have hQ : 0 ≤ Q := by positivity
  have htri : ‖xk‖ ≤ ‖xk - xstar‖ + ‖xstar‖ := by
    have h := norm_add_le (xk - xstar) xstar
    rwa [sub_add_cancel] at h
  have hdrift := pathwise_window_drift F x₀ Y w α A₁ B₁ A₂ B₂ hinst.1 hA₂ hB₂
    (fun j => (hpos j).le) ω hw (Nat.sub_le k t) hwin
  have hdk_xm : ‖xk - xm‖ ≤ 4 * W * Q := by
    have h4 := (hdrift k (Finset.mem_Icc.mpr ⟨Nat.sub_le k t, le_rfl⟩)).2
    refine h4.trans ?_
    gcongr
    dsimp [Q]; linarith [mul_le_mul_of_nonneg_left htri hA.le]
  have hF_norm : ∀ z y, ‖F z y‖ ≤ A₁ * ‖z‖ + B₁ := fun z y => by
    have h1 := norm_add_le (F z y - F 0 y) (F 0 y)
    rw [sub_add_cancel] at h1
    have h2 := hinst.1.2.2.1 z 0 y
    rw [sub_zero] at h2
    linarith [hinst.1.2.2.2 y]
  have hFbar_norm : ∀ z, ‖Fbar F μ z‖ ≤ A₁ * ‖z‖ + B₁ := fun z => by
    rw [Fbar]
    refine (norm_sum_le _ _).trans ?_
    have hsum1 : ∑ y : 𝒴, ‖μ y • F z y‖ ≤ ∑ y : 𝒴, μ y * (A₁ * ‖z‖ + B₁) := by
      refine Finset.sum_le_sum fun y _ => ?_
      rw [norm_smul, Real.norm_of_nonneg (hchain.2.1 y)]
      exact mul_le_mul_of_nonneg_left (hF_norm z y) (hchain.2.1 y)
    refine hsum1.trans ?_
    rw [← Finset.sum_mul, hchain.2.2, one_mul]
  have hFbar_lip : ∀ z₁ z₂, ‖Fbar F μ z₁ - Fbar F μ z₂‖ ≤ A₁ * ‖z₁ - z₂‖ := fun z₁ z₂ => by
    rw [Fbar, Fbar, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hsum1 : ∑ y : 𝒴, ‖μ y • F z₁ y - μ y • F z₂ y‖ ≤ ∑ y : 𝒴, μ y * (A₁ * ‖z₁ - z₂‖) := by
      refine Finset.sum_le_sum fun y _ => ?_
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hchain.2.1 y)]
      exact mul_le_mul_of_nonneg_left (hinst.1.2.2.1 z₁ z₂ y) (hchain.2.1 y)
    refine hsum1.trans ?_
    rw [← Finset.sum_mul, hchain.2.2, one_mul]
  have hFd : ‖F xk (Y k ω) - Fbar F μ xk‖ ≤ Q := by
    have h1 := norm_sub_le (F xk (Y k ω)) (Fbar F μ xk)
    have h2 := hF_norm xk (Y k ω)
    have h3 : ‖Fbar F μ xk‖ ≤ β * ‖xk - xstar‖ + ‖xstar‖ := by
      have ha := norm_add_le (Fbar F μ xk - Fbar F μ xstar) (Fbar F μ xstar)
      rw [sub_add_cancel] at ha
      have h3' := ha.trans (add_le_add (hinst.2.1.2.2 xk xstar) le_rfl)
      rwa [hinst.2.2.1] at h3'
    have hA1_le : A₁ ≤ A := by dsimp [A, Aconst]; linarith
    have hB1_le : B₁ ≤ B := by dsimp [B, Bconst]; linarith
    have hβ_lt : β < 1 := hinst.2.1.2.1
    have hAb : A₁ + β ≤ A := by dsimp [A, Aconst]; linarith
    have hA1_1 : A₁ + 1 ≤ A := by dsimp [A, Aconst]; linarith
    dsimp [Q]
    nlinarith [norm_nonneg (xk - xstar), norm_nonneg xstar, htri]
  have hT31 : T31 s θ F μ (saIter F α x₀ Y w) Y xstar k (k - t) ω ≤
      16 * L * A ^ 2 * (1 + θ * u ^ 2) * W / (θ * ℓ ^ 2) * moreauM s θ (xk - xstar) +
        8 * L * W / (θ * ℓ ^ 2) * (A * ‖xstar‖ + B) ^ 2 := by
    unfold T31
    have hgrad := dualSeminorm_gradient_moreauM_le s L θ hsm.1 hθ (xk - xstar) (xm - xstar)
      (F xk (Y k ω) - Fbar F μ xk)
    rw [sub_sub_sub_cancel_right] at hgrad
    have hs1 : s (xk - xm) ≤ (4 * W * Q) / ℓ :=
      s_le_div s ℓ hℓ (fun z => (hcmp z).1) hdk_xm
    have hs2 : s (F xk (Y k ω) - Fbar F μ xk) ≤ Q / ℓ :=
      s_le_div s ℓ hℓ (fun z => (hcmp z).1) hFd
    have hsn1 : 0 ≤ s (xk - xm) := isNormFun_nonneg_local hsm.1.1 _
    have hsn2 : 0 ≤ s (F xk (Y k ω) - Fbar F μ xk) := isNormFun_nonneg_local hsm.1.1 _
    have hle1 : |fderiv ℝ (moreauM s θ) (xk - xstar) (F xk (Y k ω) - Fbar F μ xk) -
        fderiv ℝ (moreauM s θ) (xm - xstar) (F xk (Y k ω) - Fbar F μ xk)| ≤
        (4 * L * W / (θ * ℓ ^ 2)) * Q ^ 2 := by
      refine hgrad.trans ?_
      have hmul : (L / θ) * s (xk - xm) * s (F xk (Y k ω) - Fbar F μ xk) ≤
          (L / θ) * ((4 * W * Q) / ℓ) * (Q / ℓ) := by gcongr
      have heq : (L / θ) * ((4 * W * Q) / ℓ) * (Q / ℓ) = (4 * L * W / (θ * ℓ ^ 2)) * Q ^ 2 := by
        field_simp [hθ.ne', hℓ.ne']
      exact hmul.trans_eq heq
    exact (le_abs_self _).trans (hle1.trans ((quad_moreauM s L ℓ u θ hsm.1 hℓ hu hcmp hθ
      (by positivity : 0 ≤ 4 * L * W / (θ * ℓ ^ 2)) xk xstar).trans_eq (by ring)))
  have hT32 : T32 s θ F μ (saIter F α x₀ Y w) Y xstar k (k - t) ω ≤
      64 * L * A ^ 2 * (1 + θ * u ^ 2) * W / (θ * ℓ ^ 2) * moreauM s θ (xk - xstar) +
        32 * L * W / (θ * ℓ ^ 2) * (A * ‖xstar‖ + B) ^ 2 := by
    unfold T32
    have h4AS : 4 * A * W ≤ 1 := by
      rw [mul_comm]
      exact (le_div_iff₀ (by positivity : 0 < 4 * A)).mp hwin
    have hxmk_div : ‖xk - xm‖ ≤ ‖xk‖ + B / A := by
      have h4B : 4 * W * B ≤ B / A := by
        rw [le_div_iff₀ hA]; nlinarith
      have h4 := (hdrift k (Finset.mem_Icc.mpr ⟨Nat.sub_le k t, le_rfl⟩)).2
      nlinarith [norm_nonneg xk]
    have hxm_xs : A * ‖xm - xstar‖ ≤ 2 * Q := by
      have htri_m : ‖xm - xstar‖ ≤ ‖xk - xm‖ + ‖xk - xstar‖ := by
        have h := norm_add_le (xm - xk) (xk - xstar)
        rw [sub_add_sub_cancel, norm_sub_rev xm xk] at h
        exact h
      have h1 : A * ‖xm - xstar‖ ≤ A * (‖xk‖ + B / A + ‖xk - xstar‖) :=
        mul_le_mul_of_nonneg_left (htri_m.trans (add_le_add hxmk_div le_rfl)) hA.le
      rw [mul_add, mul_add, mul_div_cancel₀ _ hA.ne'] at h1
      dsimp [Q]
      nlinarith [mul_le_mul_of_nonneg_left htri hA.le, mul_nonneg hA.le (norm_nonneg xstar)]
    have hs_xm : s (xm - xstar) ≤ (2 * Q) / (ℓ * A) :=
      s_le_div s ℓ hℓ (fun z => (hcmp z).1) ((le_div_iff₀' hA).mpr hxm_xs) |>.trans_eq
        (by field_simp [hℓ.ne', hA.ne'])
    let Δ := F xk (Y k ω) - F xm (Y k ω) + Fbar F μ xm - Fbar F μ xk
    have hΔ_norm : ‖Δ‖ ≤ 2 * A * ‖xk - xm‖ := by
      have heq : Δ = (F xk (Y k ω) - F xm (Y k ω)) + (Fbar F μ xm - Fbar F μ xk) := by
        dsimp [Δ]; abel
      rw [heq]
      have h1 := norm_add_le (F xk (Y k ω) - F xm (Y k ω)) (Fbar F μ xm - Fbar F μ xk)
      have h2 := hinst.1.2.2.1 xk xm (Y k ω)
      have h3 : ‖Fbar F μ xm - Fbar F μ xk‖ ≤ A₁ * ‖xk - xm‖ :=
        (hFbar_lip xm xk).trans_eq (by rw [norm_sub_rev])
      have hA1_le : A₁ ≤ A := by dsimp [A, Aconst]; linarith
      nlinarith [norm_nonneg (xk - xm)]
    have hs_Δ : s Δ ≤ (8 * A * W * Q) / ℓ :=
      s_le_div s ℓ hℓ (fun z => (hcmp z).1)
        (hΔ_norm.trans ((mul_le_mul_of_nonneg_left hdk_xm (by positivity)).trans_eq (by ring)))
    have hgrad := fderiv_moreauM_sub_zero s L θ hsm.1 hθ (xm - xstar) Δ
    have hsn1 : 0 ≤ s (xm - xstar) := isNormFun_nonneg_local hsm.1.1 _
    have hsn2 : 0 ≤ s Δ := isNormFun_nonneg_local hsm.1.1 _
    have hle1 : |fderiv ℝ (moreauM s θ) (xm - xstar) Δ| ≤ (16 * L * W / (θ * ℓ ^ 2)) * Q ^ 2 := by
      refine hgrad.trans ?_
      have hmul : (L / θ) * s (xm - xstar) * s Δ ≤ (L / θ) * ((2 * Q) / (ℓ * A)) * ((8 * A * W * Q) / ℓ) := by
        gcongr
      exact hmul.trans_eq (by field_simp [hθ.ne', hℓ.ne', hA.ne']; ring)
    exact (le_abs_self _).trans (hle1.trans ((quad_moreauM s L ℓ u θ hsm.1 hℓ hu hcmp hθ
      (by positivity : 0 ≤ 16 * L * W / (θ * ℓ ^ 2)) xk xstar).trans_eq (by ring)))
  exact ⟨hT31, hT32⟩

lemma integral_T33_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (P : Matrix 𝒴 𝒴 ℝ) (μ : 𝒴 → ℝ) (C σ : ℝ) (hchain : Assumption23 P μ C σ)
    (β A₁ B₁ A₂ B₂ : ℝ) (s : E → ℝ) (L ℓ u θ : ℝ) (hsm : IsSmoothingData s L ℓ u θ β)
    (α : ℕ → ℝ) (hpos : ∀ k, 0 < α k)
    (F : E → 𝒴 → E) (x₀ xstar : E) (Y : ℕ → Ω → 𝒴) (G : Filtration ℕ mΩ) (w : ℕ → Ω → E)
    (hinst : IsSAInstance Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w)
    (k t : ℕ) (htk : t ≤ k) (δ : ℝ) (hδ0 : 0 ≤ δ) (htv : distStationary P μ t ≤ δ)
    (hwin : winSum α (k - t) k ≤ 1 / (4 * Aconst A₁ A₂)) :
    ∫ ω, T33 s θ F μ (saIter F α x₀ Y w) Y xstar k (k - t) ω ∂Pr ≤
      32 * L * Aconst A₁ A₂ ^ 2 * (1 + θ * u ^ 2) * δ / (θ * ℓ ^ 2) *
          ∫ ω, moreauM s θ (saIter F α x₀ Y w k ω - xstar) ∂Pr +
        16 * L * δ / (θ * ℓ ^ 2) * (Aconst A₁ A₂ * ‖xstar‖ + Bconst B₁ B₂) ^ 2 := by
  have hL : 0 < L := hsm.1.2.1
  have hℓ : 0 < ℓ := hsm.2.1
  have hu : 0 < u := hsm.2.2.1
  have hcmp := hsm.2.2.2.1
  have hθ : 0 < θ := hsm.2.2.2.2.1
  have hA₁ : 0 < A₁ := hinst.1.1
  have hB₁ : 0 < B₁ := hinst.1.2.1
  have hA₂ : 0 < A₂ := hinst.2.2.2.2.2.1
  have hB₂ : 0 < B₂ := hinst.2.2.2.2.2.2.1
  let A := Aconst A₁ A₂
  let B := Bconst B₁ B₂
  have hA1 : 1 < A := by dsimp [A, Aconst]; linarith
  have hA : 0 < A := by linarith
  have hB : 0 ≤ B := by dsimp [B, Bconst]; linarith
  let x := saIter F α x₀ Y w
  let m := k - t
  have hmk : m + t = k := Nat.sub_add_cancel htk
  let φ : 𝒴 → Ω → ℝ := fun y ω =>
    fderiv ℝ (moreauM s θ) (x m ω - xstar) (F (x m ω) y)
  let indY : 𝒴 → Ω → ℝ := fun y =>
    {ω | Y (m + t) ω = y}.indicator (fun _ => (1 : ℝ))
  let ψ : 𝒴 → Ω → ℝ := fun y ω => indY y ω - μ y
  let pt : 𝒴 → Ω → ℝ := fun y ω => (P ^ t) (Y m ω) y - μ y
  have hcont_φ : ∀ y : 𝒴, Continuous (fun z : E =>
      fderiv ℝ (moreauM s θ) (z - xstar) (F z y)) := fun y => by
    have hFy : Continuous (fun z : E => F z y) := by
      rw [Metric.continuous_iff]
      intro z₀ ε hε
      refine ⟨ε / (A₁ + 1), div_pos hε (by linarith), fun {z} hz => ?_⟩
      rw [dist_eq_norm] at hz ⊢
      calc ‖F z y - F z₀ y‖ ≤ A₁ * ‖z - z₀‖ := hinst.1.2.2.1 z z₀ y
        _ < A₁ * (ε / (A₁ + 1)) := mul_lt_mul_of_pos_left hz hA₁
        _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    have hcM : Continuous (fun z : E => fderiv ℝ (moreauM s θ) (z - xstar)) :=
      (continuous_fderiv_moreauM s L θ hsm.1 hθ).comp ((continuous_id (X := E)).sub continuous_const)
    exact hcM.clm_apply hFy
  have hφ_sm : ∀ y : 𝒴, StronglyMeasurable[G m] (φ y) := fun y =>
    ((hcont_φ y).measurable.comp (hinst.2.2.2.2.1 m)).stronglyMeasurable
  have hφ_top : ∀ y : 𝒴, MemLp (φ y) ⊤ Pr := fun y =>
    memLp_top_comp_saIter Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w hinst (hcont_φ y) m
  have hIi : ∀ y : 𝒴, Integrable (indY y) Pr := fun y => by
    have hm : Measurable (indY y) :=
      (measurable_const.indicator (measurableSet_singleton y)).comp
        ((hinst.2.2.2.1.1 (m + t)).mono (G.le (m + t)) le_rfl)
    exact Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun ω => by
      simp [indY, Set.indicator_apply]; split_ifs <;> norm_num)
  have hψi : ∀ y : 𝒴, Integrable (ψ y) Pr := fun y =>
    (hIi y).sub (integrable_const (μ y))
  have hPi : ∀ y : 𝒴, Integrable (pt y) Pr := fun y => by
    have hm : Measurable (pt y) :=
      ((Measurable.of_discrete (f := fun z => (P ^ t) z y)).comp
        ((hinst.2.2.2.1.1 m).mono (G.le m) le_rfl)).sub measurable_const
    exact Integrable.of_bound hm.aestronglyMeasurable (1 + |μ y|) (Eventually.of_forall fun ω => by
      have hstoch := rowDist_isDist hchain.1 t (Y m ω)
      have h0 : 0 ≤ (P ^ t) (Y m ω) y := hstoch.1 y
      have h1 : (P ^ t) (Y m ω) y ≤ 1 := by
        calc (P ^ t) (Y m ω) y ≤ ∑ z : 𝒴, (P ^ t) (Y m ω) z :=
              Finset.single_le_sum (fun z _ => hstoch.1 z) (Finset.mem_univ y)
          _ = 1 := hstoch.2
      rw [Real.norm_eq_abs]
      calc |(P ^ t) (Y m ω) y - μ y| ≤ |(P ^ t) (Y m ω) y| + |μ y| := abs_sub _ _
        _ ≤ 1 + |μ y| := by rw [abs_of_nonneg h0]; linarith)
  have hmi : ∀ {f : Ω → ℝ}, Integrable f Pr → ∀ y : 𝒴, Integrable (fun ω => φ y ω * f ω) Pr :=
    fun hf y => memLp_one_iff_integrable.mp
      ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 (hφ_top y) (memLp_one_iff_integrable.mpr hf))
  have hdec : ∀ ω : Ω, T33 s θ F μ x Y xstar k m ω = ∑ y : 𝒴, φ y ω * ψ y ω := fun ω => by
    unfold T33
    have hFk : F (x m ω) (Y k ω) = ∑ y : 𝒴, indY y ω • F (x m ω) y := by
      rw [← hmk]
      simp [indY, Set.indicator_apply]
    have hFb : Fbar F μ (x m ω) = ∑ y : 𝒴, μ y • F (x m ω) y := rfl
    rw [hFk, hFb, ← Finset.sum_sub_distrib]
    simp_rw [← sub_smul, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun y _ => mul_comm _ _
  have hteq : ∀ y : 𝒴, ∫ ω, φ y ω * ψ y ω ∂Pr = ∫ ω, φ y ω * pt y ω ∂Pr := fun y => by
    have hce_ind := condExp_indicator_add Pr P G Y hinst.2.2.2.1 m t y
    have hce : Pr[ψ y | G m] =ᵐ[Pr] pt y := by
      have hsub := condExp_sub (hIi y) (integrable_const (μ y)) (G m)
      have hcc := condExp_const (μ := Pr) (G.le m) (μ y)
      filter_upwards [hsub, hce_ind] with ω hs hi
      change Pr[indY y - (fun _ => μ y) | G m] ω = pt y ω
      rw [hs, Pi.sub_apply, hi, hcc]
    have hpull := condExp_mul_of_stronglyMeasurable_left (hφ_sm y) (hmi (hψi y) y) (hψi y)
    have hce_mul : Pr[fun ω => φ y ω * ψ y ω | G m] =ᵐ[Pr] fun ω => φ y ω * pt y ω := by
      filter_upwards [hpull, hce] with ω hm hc
      change Pr[φ y * ψ y | G m] ω = φ y ω * pt y ω
      rw [hm, Pi.mul_apply, hc]
    rw [← integral_condExp (G.le m), integral_congr_ae hce_mul]
  have hint_T33 : ∫ ω, T33 s θ F μ x Y xstar k m ω ∂Pr =
      ∫ ω, ∑ y : 𝒴, φ y ω * pt y ω ∂Pr := by
    simp_rw [hdec]
    rw [integral_finsetSum _ (fun y _ => hmi (hψi y) y)]
    simp_rw [hteq]
    rw [← integral_finsetSum _ (fun y _ => hmi (hPi y) y)]
  have hint_pt : Integrable (fun ω => ∑ y : 𝒴, φ y ω * pt y ω) Pr :=
    integrable_finsetSum _ (fun y _ => hmi (hPi y) y)
  have hcont_M : Continuous (fun z : E => moreauM s θ (z - xstar)) := by
    obtain ⟨_, mN, hmN_nf, hmN_eq, _⟩ := proposition_A_1 s L ℓ u θ hsm.1 hℓ hu hcmp hθ
    have hmN_cont : Continuous mN := by
      let sn : Seminorm ℝ E := Seminorm.of mN hmN_nf.2.1 (fun c z => by simpa using hmN_nf.2.2 c z)
      exact seminorm_continuous_of_finiteDimensional sn
    have hM_eq : (fun z : E => moreauM s θ (z - xstar)) = fun z => (1 / 2 : ℝ) * mN (z - xstar) ^ 2 := by
      ext z; exact hmN_eq (z - xstar)
    rw [hM_eq]
    exact continuous_const.mul ((hmN_cont.comp ((continuous_id (X := E)).sub continuous_const)).pow 2)
  have hMi : Integrable (fun ω => moreauM s θ (x k ω - xstar)) Pr :=
    integrable_comp_saIter Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w hinst hcont_M k
  have hae : ∀ᵐ ω ∂Pr, ∀ j, ‖w j ω‖ ≤ A₂ * ‖x j ω‖ + B₂ :=
    ae_all_iff.mpr hinst.2.2.2.2.2.2.2.2.2
  have hpt_ae : ∀ᵐ ω ∂Pr, (∑ y : 𝒴, φ y ω * pt y ω) ≤
      32 * L * A ^ 2 * (1 + θ * u ^ 2) * δ / (θ * ℓ ^ 2) * moreauM s θ (x k ω - xstar) +
        16 * L * δ / (θ * ℓ ^ 2) * (A * ‖xstar‖ + B) ^ 2 := by
    filter_upwards [hae] with ω hω
    set xk := x k ω
    set xm := x m ω
    let Q := A * ‖xk - xstar‖ + (A * ‖xstar‖ + B)
    have htri : ‖xk‖ ≤ ‖xk - xstar‖ + ‖xstar‖ := by
      have h := norm_add_le (xk - xstar) xstar; rwa [sub_add_cancel] at h
    have h4AS : 4 * A * winSum α m k ≤ 1 := by
      rw [mul_comm]; exact (le_div_iff₀ (by positivity : 0 < 4 * A)).mp hwin
    have hdrift := pathwise_window_drift F x₀ Y w α A₁ B₁ A₂ B₂ hinst.1 hA₂ hB₂
      (fun j => (hpos j).le) ω hω (Nat.sub_le k t) hwin
    have hxmk_div : ‖xk - xm‖ ≤ ‖xk‖ + B / A := by
      have h4B : 4 * winSum α m k * B ≤ B / A := by rw [le_div_iff₀ hA]; nlinarith
      have h4 := (hdrift k (Finset.mem_Icc.mpr ⟨Nat.sub_le k t, le_rfl⟩)).2
      nlinarith [norm_nonneg xk]
    have hxm_xs : A * ‖xm - xstar‖ ≤ 2 * Q := by
      have htri_m : ‖xm - xstar‖ ≤ ‖xk - xm‖ + ‖xk - xstar‖ := by
        have h := norm_add_le (xm - xk) (xk - xstar)
        rw [sub_add_sub_cancel, norm_sub_rev xm xk] at h
        exact h
      have h1 : A * ‖xm - xstar‖ ≤ A * (‖xk‖ + B / A + ‖xk - xstar‖) :=
        mul_le_mul_of_nonneg_left (htri_m.trans (add_le_add hxmk_div le_rfl)) hA.le
      rw [mul_add, mul_add, mul_div_cancel₀ _ hA.ne'] at h1
      dsimp [Q]
      nlinarith [mul_le_mul_of_nonneg_left htri hA.le, mul_nonneg hA.le (norm_nonneg xstar)]
    have hs_xm : s (xm - xstar) ≤ (2 * Q) / (ℓ * A) :=
      s_le_div s ℓ hℓ (fun z => (hcmp z).1) ((le_div_iff₀' hA).mpr hxm_xs) |>.trans_eq
        (by field_simp [hℓ.ne', hA.ne'])
    let Δm := ∑ y : 𝒴, pt y ω • F xm y
    have hF_norm : ∀ z y, ‖F z y‖ ≤ A₁ * ‖z‖ + B₁ := fun z y => by
      have h1 := norm_add_le (F z y - F 0 y) (F 0 y)
      rw [sub_add_cancel] at h1
      have h2 := hinst.1.2.2.1 z 0 y
      rw [sub_zero] at h2
      linarith [hinst.1.2.2.2 y]
    have htv_sum : ∑ y : 𝒴, |pt y ω| ≤ 2 * δ := by
      have htv_row : tvDist (rowDist P t (Y m ω)) μ ≤ δ := by
        refine le_trans ?_ htv
        have hbdd : BddAbove (Set.range fun y : 𝒴 => tvDist (rowDist P t y) μ) :=
          Set.Finite.bddAbove (Set.finite_range _)
        exact le_ciSup hbdd (Y m ω)
      have h2 := tvDist_eq_half_sum_abs (rowDist_isDist hchain.1 t (Y m ω)) hchain.2.1.1
      change ∑ y : 𝒴, |rowDist P t (Y m ω) y - μ y| ≤ 2 * δ
      linarith
    have hxmb : A₁ * ‖xm‖ + B₁ ≤ 2 * Q := by
      have hxm_le : ‖xm‖ ≤ ‖xk - xm‖ + ‖xk‖ := by
        have h := norm_add_le (xm - xk) xk
        rw [sub_add_cancel, norm_sub_rev xm xk] at h
        exact h
      have hA1_le : A₁ ≤ A := by dsimp [A, Aconst]; linarith
      have hB1_le : B₁ ≤ B := by dsimp [B, Bconst]; linarith
      have hA1B : A₁ * (B / A) ≤ B := by
        rw [mul_div_assoc', div_le_iff₀ hA]; nlinarith
      dsimp [Q]
      nlinarith [norm_nonneg (xk - xstar), norm_nonneg xstar, htri, hxmk_div]
    have hΔm_norm : ‖Δm‖ ≤ 4 * δ * Q := by
      have h1 : ‖Δm‖ ≤ (∑ y : 𝒴, |pt y ω|) * (A₁ * ‖xm‖ + B₁) := by
        refine (norm_sum_le _ _).trans ?_
        have h2 : ∑ y : 𝒴, ‖pt y ω • F xm y‖ ≤ ∑ y : 𝒴, |pt y ω| * (A₁ * ‖xm‖ + B₁) := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hF_norm xm y) (abs_nonneg _)
        exact h2.trans_eq (Finset.sum_mul _ _ _).symm
      exact h1.trans ((mul_le_mul htv_sum hxmb
        (add_nonneg (mul_nonneg hA₁.le (norm_nonneg _)) hB₁.le) (by positivity)).trans_eq (by ring))
    have hs_Δm : s Δm ≤ (4 * δ * Q) / ℓ := s_le_div s ℓ hℓ (fun z => (hcmp z).1) hΔm_norm
    have hsum_eq : ∑ y : 𝒴, φ y ω * pt y ω = fderiv ℝ (moreauM s θ) (xm - xstar) Δm := by
      dsimp [Δm, φ]
      rw [map_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [hsum_eq]
    have hgrad := fderiv_moreauM_sub_zero s L θ hsm.1 hθ (xm - xstar) Δm
    have hsn1 : 0 ≤ s (xm - xstar) := isNormFun_nonneg_local hsm.1.1 _
    have hsn2 : 0 ≤ s Δm := isNormFun_nonneg_local hsm.1.1 _
    have hle1 : |fderiv ℝ (moreauM s θ) (xm - xstar) Δm| ≤ (8 * L * δ / (θ * ℓ ^ 2)) * Q ^ 2 := by
      refine hgrad.trans ?_
      have hmul : (L / θ) * s (xm - xstar) * s Δm ≤
          (L / θ) * ((2 * Q) / (ℓ * A)) * ((4 * δ * Q) / ℓ) := by gcongr
      refine hmul.trans ?_
      have heq : (L / θ) * ((2 * Q) / (ℓ * A)) * ((4 * δ * Q) / ℓ) =
          (8 * L * δ / (θ * ℓ ^ 2 * A)) * Q ^ 2 := by
        field_simp [hθ.ne', hℓ.ne', hA.ne']; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (le_mul_of_one_le_right (by positivity) hA1.le)) (sq_nonneg Q)
    exact (le_abs_self _).trans (hle1.trans ((quad_moreauM s L ℓ u θ hsm.1 hℓ hu hcmp hθ
      (by positivity : 0 ≤ 8 * L * δ / (θ * ℓ ^ 2)) xk xstar).trans_eq (by ring)))
  rw [hint_T33]
  refine (integral_mono_ae hint_pt ((hMi.const_mul _).add (integrable_const _)) hpt_ae).trans_eq ?_
  have heq_int : ∫ ω, (32 * L * A ^ 2 * (1 + θ * u ^ 2) * δ / (θ * ℓ ^ 2) * moreauM s θ (x k ω - xstar) +
      16 * L * δ / (θ * ℓ ^ 2) * (A * ‖xstar‖ + B) ^ 2) ∂Pr =
      32 * L * A ^ 2 * (1 + θ * u ^ 2) * δ / (θ * ℓ ^ 2) * ∫ ω, moreauM s θ (x k ω - xstar) ∂Pr +
        16 * L * δ / (θ * ℓ ^ 2) * (A * ‖xstar‖ + B) ^ 2 := by
    rw [integral_add (hMi.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
  exact heq_int

theorem lemma_A_3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (P : Matrix 𝒴 𝒴 ℝ) (μ : 𝒴 → ℝ) (C σ : ℝ) (hchain : Assumption23 P μ C σ)
    (β A₁ B₁ A₂ B₂ : ℝ) (s : E → ℝ) (L ℓ u θ : ℝ) (hsm : IsSmoothingData s L ℓ u θ β)
    (α : ℕ → ℝ) (hpos : ∀ k, 0 < α k)
    (hA1 : ConditionA1 (stepMix P μ α) α (phi2 β ℓ u θ) (phi3 L ℓ u θ) (Aconst A₁ A₂))
    (F : E → 𝒴 → E) (x₀ xstar : E) (Y : ℕ → Ω → 𝒴) (G : Filtration ℕ mΩ) (w : ℕ → Ω → E)
    (hinst : IsSAInstance Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w)
    (k : ℕ) (hk : stepMix P μ α k ≤ k) :
    (∀ᵐ ω ∂Pr, T31 s θ F μ (saIter F α x₀ Y w) Y xstar k (k - stepMix P μ α k) ω ≤
      16 * L * Aconst A₁ A₂ ^ 2 * (1 + θ * u ^ 2) * winSum α (k - stepMix P μ α k) k / (θ * ℓ ^ 2) * moreauM s θ (saIter F α x₀ Y w k ω - xstar) +
        8 * L * winSum α (k - stepMix P μ α k) k / (θ * ℓ ^ 2) * (Aconst A₁ A₂ * ‖xstar‖ + Bconst B₁ B₂) ^ 2) ∧
    (∀ᵐ ω ∂Pr, T32 s θ F μ (saIter F α x₀ Y w) Y xstar k (k - stepMix P μ α k) ω ≤
      64 * L * Aconst A₁ A₂ ^ 2 * (1 + θ * u ^ 2) * winSum α (k - stepMix P μ α k) k / (θ * ℓ ^ 2) * moreauM s θ (saIter F α x₀ Y w k ω - xstar) +
        32 * L * winSum α (k - stepMix P μ α k) k / (θ * ℓ ^ 2) * (Aconst A₁ A₂ * ‖xstar‖ + Bconst B₁ B₂) ^ 2) ∧
    (∫ ω, T33 s θ F μ (saIter F α x₀ Y w) Y xstar k (k - stepMix P μ α k) ω ∂Pr ≤
      32 * L * Aconst A₁ A₂ ^ 2 * (1 + θ * u ^ 2) * α k / (θ * ℓ ^ 2) * ∫ ω, moreauM s θ (saIter F α x₀ Y w k ω - xstar) ∂Pr +
        16 * L * α k / (θ * ℓ ^ 2) * (Aconst A₁ A₂ * ‖xstar‖ + Bconst B₁ B₂) ^ 2) := by
  have hwin : winSum α (k - stepMix P μ α k) k ≤ 1 / (4 * Aconst A₁ A₂) :=
    (hA1.2 k hk).trans (min_le_right _ _)
  have hae : ∀ᵐ ω ∂Pr, ∀ j, ‖w j ω‖ ≤ A₂ * ‖saIter F α x₀ Y w j ω‖ + B₂ :=
    ae_all_iff.mpr hinst.2.2.2.2.2.2.2.2.2
  have h12 : (∀ᵐ ω ∂Pr, T31 s θ F μ (saIter F α x₀ Y w) Y xstar k (k - stepMix P μ α k) ω ≤
      16 * L * Aconst A₁ A₂ ^ 2 * (1 + θ * u ^ 2) * winSum α (k - stepMix P μ α k) k / (θ * ℓ ^ 2) * moreauM s θ (saIter F α x₀ Y w k ω - xstar) +
        8 * L * winSum α (k - stepMix P μ α k) k / (θ * ℓ ^ 2) * (Aconst A₁ A₂ * ‖xstar‖ + Bconst B₁ B₂) ^ 2) ∧
      (∀ᵐ ω ∂Pr, T32 s θ F μ (saIter F α x₀ Y w) Y xstar k (k - stepMix P μ α k) ω ≤
      64 * L * Aconst A₁ A₂ ^ 2 * (1 + θ * u ^ 2) * winSum α (k - stepMix P μ α k) k / (θ * ℓ ^ 2) * moreauM s θ (saIter F α x₀ Y w k ω - xstar) +
        32 * L * winSum α (k - stepMix P μ α k) k / (θ * ℓ ^ 2) * (Aconst A₁ A₂ * ‖xstar‖ + Bconst B₁ B₂) ^ 2) := by
    refine ⟨?_, ?_⟩
    · filter_upwards [hae] with ω hω
      exact (pathwise_T31_T32 Pr P μ β A₁ B₁ A₂ B₂ s L ℓ u θ hsm α hpos F x₀ xstar Y G w hinst
        ⟨hchain.1, hchain.2.1.1⟩ k (stepMix P μ α k) hk hwin ω hω).1
    · filter_upwards [hae] with ω hω
      exact (pathwise_T31_T32 Pr P μ β A₁ B₁ A₂ B₂ s L ℓ u θ hsm α hpos F x₀ xstar Y G w hinst
        ⟨hchain.1, hchain.2.1.1⟩ k (stepMix P μ α k) hk hwin ω hω).2
  have htv : distStationary P μ (stepMix P μ α k) ≤ α k :=
    distStationary_mixingTime_le hchain (hpos k)
  refine ⟨h12.1, h12.2, integral_T33_le Pr P μ C σ hchain β A₁ B₁ A₂ B₂ s L ℓ u θ hsm α hpos
    F x₀ xstar Y G w hinst k (stepMix P μ α k) hk (α k) (hpos k).le htv hwin⟩

lemma integrable_Fbar_saIter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (Pr : Measure Ω) [IsFiniteMeasure Pr] (P : Matrix 𝒴 𝒴 ℝ) (μ : 𝒴 → ℝ)
    (β A₁ B₁ A₂ B₂ : ℝ) (α : ℕ → ℝ)
    (F : E → 𝒴 → E) (x₀ xstar : E) (Y : ℕ → Ω → 𝒴) (G : Filtration ℕ mΩ) (w : ℕ → Ω → E)
    (hinst : IsSAInstance Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w) (j : ℕ) :
    Integrable (fun ω => Fbar F μ (saIter F α x₀ Y w j ω)) Pr := by
  have heq : (fun ω => Fbar F μ (saIter F α x₀ Y w j ω)) =
      fun ω => ∑ y : 𝒴, μ y • F (saIter F α x₀ Y w j ω) y := rfl
  rw [heq]
  refine integrable_finsetSum Finset.univ fun y _ => ?_
  have hFy : Continuous (fun z => F z y) := by
    rw [Metric.continuous_iff]
    intro z₀ ε hε
    refine ⟨ε / (A₁ + 1), div_pos hε (by linarith [hinst.1.1]), fun {z} hz => ?_⟩
    rw [dist_eq_norm] at hz ⊢
    calc ‖F z y - F z₀ y‖ ≤ A₁ * ‖z - z₀‖ := hinst.1.2.2.1 z z₀ y
      _ < A₁ * (ε / (A₁ + 1)) := mul_lt_mul_of_pos_left hz hinst.1.1
      _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by linarith [hinst.1.1])]; nlinarith
  exact (integrable_comp_saIter Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w hinst hFy j).smul (μ y)

lemma integrable_moreauM_saIter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (Pr : Measure Ω) [IsFiniteMeasure Pr] (P : Matrix 𝒴 𝒴 ℝ) (μ : 𝒴 → ℝ)
    (β A₁ B₁ A₂ B₂ : ℝ) (s : E → ℝ) (L ℓ u θ : ℝ) (hsm : IsSmoothingData s L ℓ u θ β)
    (α : ℕ → ℝ) (F : E → 𝒴 → E) (x₀ xstar : E) (Y : ℕ → Ω → 𝒴) (G : Filtration ℕ mΩ) (w : ℕ → Ω → E)
    (hinst : IsSAInstance Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w) (k : ℕ) :
    Integrable (fun ω => moreauM s θ (saIter F α x₀ Y w k ω - xstar)) Pr := by
  obtain ⟨_, mN, hmN_nf, hmN_eq, _⟩ :=
    proposition_A_1 s L ℓ u θ hsm.1 hsm.2.1 hsm.2.2.1 hsm.2.2.2.1 hsm.2.2.2.2.1
  have hmN_cont : Continuous mN := by
    let sn : Seminorm ℝ E := Seminorm.of mN hmN_nf.2.1 (fun c z => by simpa using hmN_nf.2.2 c z)
    exact seminorm_continuous_of_finiteDimensional sn
  have hcont : Continuous (fun z : E => moreauM s θ (z - xstar)) := by
    have hM_eq : (fun z : E => moreauM s θ (z - xstar)) = fun z => (1 / 2 : ℝ) * mN (z - xstar) ^ 2 := by
      ext z; exact hmN_eq (z - xstar)
    rw [hM_eq]
    exact continuous_const.mul ((hmN_cont.comp ((continuous_id (X := E)).sub continuous_const)).pow 2)
  exact integrable_comp_saIter Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w hinst hcont k

theorem lemma_A_4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (P : Matrix 𝒴 𝒴 ℝ) (μ : 𝒴 → ℝ) (C σ : ℝ) (hchain : Assumption23 P μ C σ)
    (β A₁ B₁ A₂ B₂ : ℝ) (s : E → ℝ) (L ℓ u θ : ℝ) (hsm : IsSmoothingData s L ℓ u θ β)
    (α : ℕ → ℝ) (hpos : ∀ k, 0 < α k)
    (hA1 : ConditionA1 (stepMix P μ α) α (phi2 β ℓ u θ) (phi3 L ℓ u θ) (Aconst A₁ A₂))
    (F : E → 𝒴 → E) (x₀ xstar : E) (Y : ℕ → Ω → 𝒴) (G : Filtration ℕ mΩ) (w : ℕ → Ω → E)
    (hinst : IsSAInstance Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w)
    (k : ℕ) (ht1 : 1 ≤ stepMix P μ α k) (hk : stepMix P μ α k ≤ k) :
    ∫ ω, T3 s θ F μ α (saIter F α x₀ Y w) Y xstar k ω ∂Pr ≤
      112 * L * Aconst A₁ A₂ ^ 2 * (1 + θ * u ^ 2) * α k * winSum α (k - stepMix P μ α k) k / (θ * ℓ ^ 2) * ∫ ω, moreauM s θ (saIter F α x₀ Y w k ω - xstar) ∂Pr +
        56 * L * α k * winSum α (k - stepMix P μ α k) k / (θ * ℓ ^ 2) * (Aconst A₁ A₂ * ‖xstar‖ + Bconst B₁ B₂) ^ 2 := by
  have hL : 0 < L := hsm.1.2.1
  have hℓ : 0 < ℓ := hsm.2.1
  have hu : 0 < u := hsm.2.2.1
  have hθ : 0 < θ := hsm.2.2.2.2.1
  have hA₁ : 0 < A₁ := hinst.1.1
  have hA₂ : 0 < A₂ := hinst.2.2.2.2.2.1
  have hB₁ : 0 < B₁ := hinst.1.2.1
  have hB₂ : 0 < B₂ := hinst.2.2.2.2.2.2.1
  let x := saIter F α x₀ Y w
  let m := k - stepMix P μ α k
  let t1 := T31 s θ F μ x Y xstar k m
  let t2 := T32 s θ F μ x Y xstar k m
  let t3 := T33 s θ F μ x Y xstar k m
  have hFk := integrable_eval_saIter Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w hinst k k
  have hFmt := integrable_eval_saIter Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w hinst m k
  have hexpk := integrable_Fbar_saIter Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w hinst k
  have hexpmt := integrable_Fbar_saIter Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w hinst m
  have hIn : ∀ j {Z : Ω → E}, Integrable Z Pr →
      Integrable (fun ω => fderiv ℝ (moreauM s θ) (x j ω - xstar) (Z ω)) Pr := fun j {_Z} hZ =>
    integrable_fderiv_moreauM_comp Pr P μ β A₁ B₁ A₂ B₂ s L ℓ u θ hsm α F x₀ xstar Y G w hinst j hZ
  have ht1i : Integrable t1 Pr :=
    (hIn k (hFk.sub hexpk)).sub (hIn m (hFk.sub hexpk))
  have ht2i : Integrable t2 Pr :=
    hIn m (((hFk.sub hFmt).add hexpmt).sub hexpk)
  have ht3i : Integrable t3 Pr :=
    hIn m (hFmt.sub hexpmt)
  have hdecomp : (fun ω => T3 s θ F μ α x Y xstar k ω) =
      fun ω => α k * (t1 ω + t2 ω + t3 ω) := by
    ext ω
    simp only [T3, t1, t2, t3, T31, T32, T33, map_add, map_sub]
    ring
  rw [hdecomp, integral_const_mul]
  have hadd_eq : ∫ ω, (t1 ω + t2 ω + t3 ω) ∂Pr = ∫ ω, t1 ω ∂Pr + ∫ ω, t2 ω ∂Pr + ∫ ω, t3 ω ∂Pr := by
    have h1 : ∫ ω, ((t1 + t2) + t3) ω ∂Pr = ∫ ω, (t1 + t2) ω ∂Pr + ∫ ω, t3 ω ∂Pr :=
      integral_add (ht1i.add ht2i) ht3i
    have h2 : ∫ ω, (t1 + t2) ω ∂Pr = ∫ ω, t1 ω ∂Pr + ∫ ω, t2 ω ∂Pr :=
      integral_add ht1i ht2i
    change ∫ ω, ((t1 + t2) + t3) ω ∂Pr = _
    rw [h1, h2]
  rw [hadd_eq]
  obtain ⟨ht31_ae, ht32_ae, ht33⟩ :=
    lemma_A_3 Pr P μ C σ hchain β A₁ B₁ A₂ B₂ s L ℓ u θ hsm α hpos hA1 F x₀ xstar Y G w hinst k hk
  have hMi := integrable_moreauM_saIter Pr P μ β A₁ B₁ A₂ B₂ s L ℓ u θ hsm α F x₀ xstar Y G w hinst k
  have hlin : ∀ a b : ℝ, ∫ ω, (a * moreauM s θ (x k ω - xstar) + b) ∂Pr =
      a * ∫ ω, moreauM s θ (x k ω - xstar) ∂Pr + b := fun a b => by
    rw [integral_add (hMi.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul]
  have h1 : ∫ ω, t1 ω ∂Pr ≤
      16 * L * Aconst A₁ A₂ ^ 2 * (1 + θ * u ^ 2) * winSum α m k / (θ * ℓ ^ 2) *
          ∫ ω, moreauM s θ (x k ω - xstar) ∂Pr +
        8 * L * winSum α m k / (θ * ℓ ^ 2) * (Aconst A₁ A₂ * ‖xstar‖ + Bconst B₁ B₂) ^ 2 := by
    refine (integral_mono_ae ht1i ((hMi.const_mul _).add (integrable_const _)) ht31_ae).trans_eq ?_
    exact hlin _ _
  have h2 : ∫ ω, t2 ω ∂Pr ≤
      64 * L * Aconst A₁ A₂ ^ 2 * (1 + θ * u ^ 2) * winSum α m k / (θ * ℓ ^ 2) *
          ∫ ω, moreauM s θ (x k ω - xstar) ∂Pr +
        32 * L * winSum α m k / (θ * ℓ ^ 2) * (Aconst A₁ A₂ * ‖xstar‖ + Bconst B₁ B₂) ^ 2 := by
    refine (integral_mono_ae ht2i ((hMi.const_mul _).add (integrable_const _)) ht32_ae).trans_eq ?_
    exact hlin _ _
  have hαW : α k ≤ winSum α m k :=
    le_winSum_of_antitone (fun j => (hpos j).le) hA1.1 ht1 hk
  have hIM_nn : 0 ≤ ∫ ω, moreauM s θ (x k ω - xstar) ∂Pr :=
    integral_nonneg fun ω => moreauM_nonneg s L ℓ u θ hsm.1 hℓ hu hsm.2.2.2.1 hθ _
  set K₁ := L * Aconst A₁ A₂ ^ 2 * (1 + θ * u ^ 2) / (θ * ℓ ^ 2)
  set K₂ := L / (θ * ℓ ^ 2)
  set IM := ∫ ω, moreauM s θ (x k ω - xstar) ∂Pr
  set W := winSum α m k
  set c2 := (Aconst A₁ A₂ * ‖xstar‖ + Bconst B₁ B₂) ^ 2
  have hK1_nn : 0 ≤ K₁ := by positivity
  have hK2_nn : 0 ≤ K₂ := by positivity
  have hc2_nn : 0 ≤ c2 := by positivity
  have hm1 : 32 * K₁ * α k * IM ≤ 32 * K₁ * W * IM := by gcongr
  have hm2 : 16 * K₂ * α k * c2 ≤ 16 * K₂ * W * c2 := by gcongr
  have hsum_le : (∫ ω, t1 ω ∂Pr + ∫ ω, t2 ω ∂Pr) + ∫ ω, t3 ω ∂Pr ≤
      (112 * K₁ * W) * IM + (56 * K₂ * W) * c2 := by
    have h1' : ∫ ω, t1 ω ∂Pr ≤ 16 * K₁ * W * IM + 8 * K₂ * W * c2 :=
      h1.trans_eq (by dsimp [K₁, K₂, W, c2]; ring)
    have h2' : ∫ ω, t2 ω ∂Pr ≤ 64 * K₁ * W * IM + 32 * K₂ * W * c2 :=
      h2.trans_eq (by dsimp [K₁, K₂, W, c2]; ring)
    have h3' : ∫ ω, t3 ω ∂Pr ≤ 32 * K₁ * α k * IM + 16 * K₂ * α k * c2 :=
      ht33.trans_eq (by dsimp [K₁, K₂, c2]; ring)
    linarith
  exact (mul_le_mul_of_nonneg_left hsum_le (hpos k).le).trans_eq (by dsimp [K₁, K₂, W, c2]; ring)

theorem lemma_A_6 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (P : Matrix 𝒴 𝒴 ℝ) (μ : 𝒴 → ℝ) (C σ : ℝ) (hchain : Assumption23 P μ C σ)
    (β A₁ B₁ A₂ B₂ : ℝ) (s : E → ℝ) (L ℓ u θ : ℝ) (hsm : IsSmoothingData s L ℓ u θ β)
    (α : ℕ → ℝ) (hpos : ∀ k, 0 < α k)
    (hA1 : ConditionA1 (stepMix P μ α) α (phi2 β ℓ u θ) (phi3 L ℓ u θ) (Aconst A₁ A₂))
    (F : E → 𝒴 → E) (x₀ xstar : E) (Y : ℕ → Ω → 𝒴) (G : Filtration ℕ mΩ) (w : ℕ → Ω → E)
    (hinst : IsSAInstance Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w)
    (k : ℕ) (ht1 : 1 ≤ stepMix P μ α k) (hk : stepMix P μ α k ≤ k) :
    ∫ ω, moreauM s θ (saIter F α x₀ Y w (k + 1) ω - xstar) ∂Pr ≤
      (1 - 2 * (1 - β * (Real.sqrt (1 + θ * u ^ 2) / Real.sqrt (1 + θ * ℓ ^ 2))) * α k +
          114 * L * Aconst A₁ A₂ ^ 2 * (1 + θ * u ^ 2) * α k * winSum α (k - stepMix P μ α k) k / (θ * ℓ ^ 2)) * ∫ ω, moreauM s θ (saIter F α x₀ Y w k ω - xstar) ∂Pr +
        57 * L * α k * winSum α (k - stepMix P μ α k) k / (θ * ℓ ^ 2) * (Aconst A₁ A₂ * ‖xstar‖ + Bconst B₁ B₂) ^ 2 := by
  have hL : 0 < L := hsm.1.2.1
  have hℓ : 0 < ℓ := hsm.2.1
  have hu : 0 < u := hsm.2.2.1
  have hθ : 0 < θ := hsm.2.2.2.2.1
  have hcmp := hsm.2.2.2.1
  let x := saIter F α x₀ Y w
  let A := Aconst A₁ A₂
  let B := Bconst B₁ B₂
  let c2 := (A * ‖xstar‖ + B) ^ 2
  let ψ₂ := 1 - β * (Real.sqrt (1 + θ * u ^ 2) / Real.sqrt (1 + θ * ℓ ^ 2))
  let cDet := 1 - 2 * ψ₂ * α k + 2 * L * A ^ 2 * (1 + θ * u ^ 2) * α k ^ 2 / (θ * ℓ ^ 2)
  let cAdd := L * α k ^ 2 / (θ * ℓ ^ 2) * c2
  let t2fn : Ω → ℝ := fun ω => α k * fderiv ℝ (moreauM s θ) (x k ω - xstar) (w k ω)
  let t3fn : Ω → ℝ := fun ω => T3 s θ F μ α x Y xstar k ω
  have hMk := integrable_moreauM_saIter Pr P μ β A₁ B₁ A₂ B₂ s L ℓ u θ hsm α F x₀ xstar Y G w hinst k
  have hMk1 := integrable_moreauM_saIter Pr P μ β A₁ B₁ A₂ B₂ s L ℓ u θ hsm α F x₀ xstar Y G w hinst (k + 1)
  have ht2i : Integrable t2fn Pr :=
    (integrable_fderiv_moreauM_comp Pr P μ β A₁ B₁ A₂ B₂ s L ℓ u θ hsm α F x₀ xstar Y G w hinst k
      (integrable_w Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w hinst k)).const_mul (α k)
  have ht3i : Integrable t3fn Pr :=
    (integrable_fderiv_moreauM_comp Pr P μ β A₁ B₁ A₂ B₂ s L ℓ u θ hsm α F x₀ xstar Y G w hinst k
      ((integrable_eval_saIter Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w hinst k k).sub
        (integrable_Fbar_saIter Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w hinst k))).const_mul (α k)
  have hsm_prop := (proposition_A_1 s L ℓ u θ hsm.1 hℓ hu hcmp hθ).1.2.2
  have hT1 := lemma_A_1 Pr P μ β A₁ B₁ A₂ B₂ s L ℓ u θ hsm α hpos F x₀ xstar Y G w hinst
  have hT4 := lemma_A_5 Pr P μ β A₁ B₁ A₂ B₂ s L ℓ u θ hsm α hpos F x₀ xstar Y G w hinst
  have hpt : ∀ᵐ ω ∂Pr, moreauM s θ (x (k + 1) ω - xstar) - t2fn ω - t3fn ω ≤
      cDet * moreauM s θ (x k ω - xstar) + cAdd := by
    filter_upwards [hT4 k] with ω hT4_ω
    have hsmo := hsm_prop (x k ω - xstar) (x (k + 1) ω - xstar)
    have hdiff : x (k + 1) ω - xstar - (x k ω - xstar) =
        α k • (F (x k ω) (Y k ω) - x k ω + w k ω) := by
      dsimp [x, saIter]; abel
    have hdiff_rev : x k ω - xstar - (x (k + 1) ω - xstar) =
        -(α k • (F (x k ω) (Y k ω) - x k ω + w k ω)) := by
      rw [← neg_sub, hdiff]
    rw [hdiff, hdiff_rev, isNormFun_neg hsm.1.1,
      show s (α k • (F (x k ω) (Y k ω) - x k ω + w k ω)) =
        |α k| * s (F (x k ω) (Y k ω) - x k ω + w k ω) from hsm.1.1.2.2 _ _,
      abs_of_pos (hpos k), mul_pow, map_smul, smul_eq_mul] at hsmo
    have hsplit : α k * fderiv ℝ (moreauM s θ) (x k ω - xstar) (F (x k ω) (Y k ω) - x k ω + w k ω) =
        T1 s θ F μ α x xstar k ω + t2fn ω + t3fn ω := by
      have hvec : F (x k ω) (Y k ω) - x k ω + w k ω =
          (Fbar F μ (x k ω) - x k ω) + w k ω + (F (x k ω) (Y k ω) - Fbar F μ (x k ω)) := by abel
      rw [hvec, map_add, map_add]
      simp only [T1, t2fn, t3fn, T3]
      ring
    have hT1_ω := hT1 k ω
    have hT4_eq : L / (2 * θ) * (α k ^ 2 * s (F (x k ω) (Y k ω) - x k ω + w k ω) ^ 2) =
        T4 s L θ F α x Y w k ω := by
      simp [T4]; ring
    rw [hsplit, hT4_eq] at hsmo
    dsimp [cDet, cAdd, ψ₂, A, B, c2] at *
    linarith
  have hsle : ∫ ω, moreauM s θ (x (k + 1) ω - xstar) ∂Pr - ∫ ω, t2fn ω ∂Pr - ∫ ω, t3fn ω ∂Pr ≤
      cDet * ∫ ω, moreauM s θ (x k ω - xstar) ∂Pr + cAdd := by
    have hi := integral_mono_ae ((hMk1.sub ht2i).sub ht3i) ((hMk.const_mul _).add (integrable_const _)) hpt
    have hsub1 : ∫ ω, ((moreauM s θ (x (k + 1) ω - xstar) - t2fn ω) - t3fn ω) ∂Pr =
        ∫ ω, (moreauM s θ (x (k + 1) ω - xstar) - t2fn ω) ∂Pr - ∫ ω, t3fn ω ∂Pr := by
      have h := integral_sub (hMk1.sub ht2i) ht3i
      exact h
    have hsub2 : ∫ ω, (moreauM s θ (x (k + 1) ω - xstar) - t2fn ω) ∂Pr =
        ∫ ω, moreauM s θ (x (k + 1) ω - xstar) ∂Pr - ∫ ω, t2fn ω ∂Pr :=
      integral_sub hMk1 ht2i
    have hrhs : ∫ ω, (cDet * moreauM s θ (x k ω - xstar) + cAdd) ∂Pr =
        cDet * ∫ ω, moreauM s θ (x k ω - xstar) ∂Pr + cAdd := by
      rw [integral_add (hMk.const_mul _) (integrable_const _), integral_const_mul,
        integral_const, probReal_univ, one_smul]
    change ∫ ω, ((moreauM s θ (x (k + 1) ω - xstar) - t2fn ω) - t3fn ω) ∂Pr ≤
      ∫ ω, (cDet * moreauM s θ (x k ω - xstar) + cAdd) ∂Pr at hi
    linarith
  have ht2_zero : ∫ ω, t2fn ω ∂Pr = 0 :=
    integral_T2_eq_zero Pr P μ β A₁ B₁ A₂ B₂ s L ℓ u θ hsm α F x₀ xstar Y G w hinst k
  have ht3_le := lemma_A_4 Pr P μ C σ hchain β A₁ B₁ A₂ B₂ s L ℓ u θ hsm α hpos hA1
    F x₀ xstar Y G w hinst k ht1 hk
  have hαW : α k ≤ winSum α (k - stepMix P μ α k) k :=
    le_winSum_of_antitone (fun j => (hpos j).le) hA1.1 ht1 hk
  have hsq : α k ^ 2 ≤ α k * winSum α (k - stepMix P μ α k) k := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hαW (hpos k).le
  have hIM_nn : 0 ≤ ∫ ω, moreauM s θ (x k ω - xstar) ∂Pr :=
    integral_nonneg fun ω => moreauM_nonneg s L ℓ u θ hsm.1 hℓ hu hsm.2.2.2.1 hθ _
  have hc2_nn : 0 ≤ c2 := by dsimp [c2]; positivity
  set IM := ∫ ω, moreauM s θ (x k ω - xstar) ∂Pr
  set W := winSum α (k - stepMix P μ α k) k
  have hcDet_le : cDet ≤ 1 - 2 * ψ₂ * α k + 2 * L * A ^ 2 * (1 + θ * u ^ 2) * α k * W / (θ * ℓ ^ 2) := by
    have hmul : 2 * L * A ^ 2 * (1 + θ * u ^ 2) * α k ^ 2 ≤
        2 * L * A ^ 2 * (1 + θ * u ^ 2) * (α k * W) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    have hdiv : 2 * L * A ^ 2 * (1 + θ * u ^ 2) * α k ^ 2 / (θ * ℓ ^ 2) ≤
        2 * L * A ^ 2 * (1 + θ * u ^ 2) * α k * W / (θ * ℓ ^ 2) :=
      (div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ θ * ℓ ^ 2)).trans_eq (by ring)
    dsimp [cDet]
    linarith
  have hcAdd_le : cAdd ≤ L * α k * W / (θ * ℓ ^ 2) * c2 := by
    have hmul : L * α k ^ 2 ≤ L * (α k * W) := mul_le_mul_of_nonneg_left hsq hL.le
    have hdiv := div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ θ * ℓ ^ 2)
    have hmul2 : L * α k ^ 2 / (θ * ℓ ^ 2) * c2 ≤ L * α k * W / (θ * ℓ ^ 2) * c2 :=
      (mul_le_mul_of_nonneg_right hdiv hc2_nn).trans_eq (by ring)
    dsimp [cAdd]
    linarith
  have hmul_IM := mul_le_mul_of_nonneg_right hcDet_le hIM_nn
  change ∫ ω, moreauM s θ (x (k + 1) ω - xstar) ∂Pr - ∫ ω, t2fn ω ∂Pr -
    ∫ ω, T3 s θ F μ α x Y xstar k ω ∂Pr ≤ cDet * IM + cAdd at hsle
  rw [ht2_zero, sub_zero] at hsle
  change ∫ ω, T3 s θ F μ α x Y xstar k ω ∂Pr ≤
    112 * L * A ^ 2 * (1 + θ * u ^ 2) * α k * W / (θ * ℓ ^ 2) * IM +
      56 * L * α k * W / (θ * ℓ ^ 2) * c2 at ht3_le
  have hfinal_eq1 : (1 - 2 * ψ₂ * α k + 2 * L * A ^ 2 * (1 + θ * u ^ 2) * α k * W / (θ * ℓ ^ 2)) * IM +
      (112 * L * A ^ 2 * (1 + θ * u ^ 2) * α k * W / (θ * ℓ ^ 2)) * IM =
      (1 - 2 * ψ₂ * α k + 114 * L * A ^ 2 * (1 + θ * u ^ 2) * α k * W / (θ * ℓ ^ 2)) * IM := by ring
  have hfinal_eq2 : L * α k * W / (θ * ℓ ^ 2) * c2 + 56 * L * α k * W / (θ * ℓ ^ 2) * c2 =
      57 * L * α k * W / (θ * ℓ ^ 2) * c2 := by ring
  linarith

private lemma affine_rec_unroll {u r b : ℕ → ℝ} {c : ℝ} {K₀ k : ℕ} (hk : K₀ ≤ k)
    (hr : ∀ j ∈ Finset.Ico K₀ k, 0 ≤ r j)
    (hstep : ∀ j ∈ Finset.Ico K₀ k, u (j + 1) ≤ r j * u j + c * b j) :
    u k ≤ u K₀ * (∏ j ∈ Finset.Ico K₀ k, r j) +
      c * ∑ i ∈ Finset.Ico K₀ k, b i * ∏ j ∈ Finset.Ico (i + 1) k, r j := by
  suffices h : ∀ m, K₀ ≤ m → m ≤ k →
      u m ≤ u K₀ * (∏ j ∈ Finset.Ico K₀ m, r j) +
        c * ∑ i ∈ Finset.Ico K₀ m, b i * ∏ j ∈ Finset.Ico (i + 1) m, r j from
    h k hk le_rfl
  intro m hm₀ hmk
  induction m, hm₀ using Nat.le_induction with
  | base => simp
  | succ j hj₀ ih =>
    have hj : j ∈ Finset.Ico K₀ k := Finset.mem_Ico.mpr ⟨hj₀, Nat.lt_of_succ_le hmk⟩
    refine ((hstep j hj).trans (add_le_add (mul_le_mul_of_nonneg_left
      (ih (Nat.lt_of_succ_le hmk).le) (hr j hj)) le_rfl)).trans_eq ?_
    rw [Finset.prod_Ico_succ_top hj₀, Finset.sum_Ico_succ_top hj₀, Finset.Ico_self,
      Finset.prod_empty, mul_one, mul_add, mul_left_comm (r j) c, Finset.mul_sum]
    have hsum : ∑ i ∈ Finset.Ico K₀ j, r j * (b i * ∏ m₁ ∈ Finset.Ico (i + 1) j, r m₁) =
        ∑ i ∈ Finset.Ico K₀ j, b i * ∏ m₁ ∈ Finset.Ico (i + 1) (j + 1), r m₁ :=
      Finset.sum_congr rfl fun i hi => by
        rw [Finset.prod_Ico_succ_top (Nat.succ_le_of_lt (Finset.mem_Ico.mp hi).2)]
        ring
    rw [hsum]
    ring

private lemma Kidx_self_eq {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴]
    (P : Matrix 𝒴 𝒴 ℝ) (μ : 𝒴 → ℝ) (C σ : ℝ) (hchain : Assumption23 P μ C σ)
    (α : ℕ → ℝ) (hpos : ∀ k, 0 < α k) (hanti : Antitone α)
    (ht1 : ∀ k, Kidx (stepMix P μ α) ≤ k → 1 ≤ stepMix P μ α k)
    (hK : ∃ K₀ : ℕ, ∀ k, K₀ ≤ k → stepMix P μ α k ≤ k) :
    1 ≤ Kidx (stepMix P μ α) ∧
    (∀ k, Kidx (stepMix P μ α) ≤ k → stepMix P μ α k ≤ k) ∧
    stepMix P μ α (Kidx (stepMix P μ α)) = Kidx (stepMix P μ α) := by
  let t := stepMix P μ α
  let K := Kidx t
  have hK_mem : ∀ k, K ≤ k → t k ≤ k := Nat.sInf_mem hK
  have htK1 : 1 ≤ t K := ht1 K le_rfl
  have hK1 : 1 ≤ K := htK1.trans (hK_mem K le_rfl)
  have htK_eq : t K = K := by
    rcases eq_or_lt_of_le hK1 with h1 | h1
    · have := hK_mem K le_rfl; omega
    · have hnot : ¬ (∀ k, K - 1 ≤ k → t k ≤ k) := by
        intro hm
        have hle : K ≤ K - 1 := Nat.sInf_le (s := {K₀ : ℕ | ∀ k, K₀ ≤ k → t k ≤ k}) hm
        have hlt : K - 1 < K := Nat.sub_lt (by omega) zero_lt_one
        exact hlt.not_ge hle
      push Not at hnot
      obtain ⟨j, hj1, hj2⟩ := hnot
      have hj_eq : j = K - 1 := by
        by_contra hne
        have := hK_mem j (by omega)
        omega
      rw [hj_eq] at hj2
      have hmono : t (K - 1) ≤ t K := mixingTime_antitone_on hchain (hpos K) (hanti (Nat.sub_le K 1))
      have := hK_mem K le_rfl
      omega
  exact ⟨hK1, hK_mem, htK_eq⟩

theorem theorem_A_1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (P : Matrix 𝒴 𝒴 ℝ) (μ : 𝒴 → ℝ) (C σ : ℝ) (hchain : Assumption23 P μ C σ)
    (β A₁ B₁ A₂ B₂ : ℝ) (s : E → ℝ) (L ℓ u θ : ℝ) (hsm : IsSmoothingData s L ℓ u θ β)
    (α : ℕ → ℝ) (hpos : ∀ k, 0 < α k)
    (hA1 : ConditionA1 (stepMix P μ α) α (phi2 β ℓ u θ) (phi3 L ℓ u θ) (Aconst A₁ A₂))
    (F : E → 𝒴 → E) (x₀ xstar : E) (Y : ℕ → Ω → 𝒴) (G : Filtration ℕ mΩ) (w : ℕ → Ω → E)
    (hinst : IsSAInstance Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w)
    (ht1 : ∀ k, Kidx (stepMix P μ α) ≤ k → 1 ≤ stepMix P μ α k)
    (hK : ∃ K₀ : ℕ, ∀ k, K₀ ≤ k → stepMix P μ α k ≤ k) :
    (∀ k : ℕ, k < Kidx (stepMix P μ α) →
      ∀ᵐ ω ∂Pr, ‖saIter F α x₀ Y w k ω - xstar‖ ^ 2 ≤ c1 x₀ xstar (Aconst A₁ A₂) (Bconst B₁ B₂)) ∧
    ∀ k : ℕ, Kidx (stepMix P μ α) ≤ k →
      ∫ ω, ‖saIter F α x₀ Y w k ω - xstar‖ ^ 2 ∂Pr ≤
        phi1 ℓ u θ * c1 x₀ xstar (Aconst A₁ A₂) (Bconst B₁ B₂) *
            ∏ j ∈ Finset.Ico (Kidx (stepMix P μ α)) k, (1 - phi2 β ℓ u θ * α j) +
          phi3 L ℓ u θ * c2 xstar (Aconst A₁ A₂) (Bconst B₁ B₂) *
            ∑ i ∈ Finset.Ico (Kidx (stepMix P μ α)) k,
              α i * winSum α (i - stepMix P μ α i) i * ∏ j ∈ Finset.Ico (i + 1) k, (1 - phi2 β ℓ u θ * α j) := by
  have hL : 0 < L := hsm.1.2.1
  have hℓ : 0 < ℓ := hsm.2.1
  have hu : 0 < u := hsm.2.2.1
  have hcmp := hsm.2.2.2.1
  have hθ : 0 < θ := hsm.2.2.2.2.1
  have hβ : 0 < β := hinst.2.1.1
  have hA₁ : 0 < A₁ := hinst.1.1
  have hB₁ : 0 < B₁ := hinst.1.2.1
  have hA₂ : 0 < A₂ := hinst.2.2.2.2.2.1
  have hB₂ : 0 < B₂ := hinst.2.2.2.2.2.2.1
  let A := Aconst A₁ A₂
  let B := Bconst B₁ B₂
  have hA1_gt : 1 < A := by dsimp [A, Aconst]; linarith
  have hA : 0 < A := by linarith
  have hB : 0 ≤ B := by dsimp [B, Bconst]; linarith
  let t := stepMix P μ α
  let K := Kidx t
  obtain ⟨hK1, hK_mem, htK_eq⟩ := Kidx_self_eq P μ C σ hchain α hpos hA1.1 ht1 hK
  have hsum0 : winSum α 0 K ≤ 1 / (4 * A) := by
    have hK_bd := (hA1.2 K (hK_mem K le_rfl)).trans (min_le_right _ _)
    have hsub0 : K - t K = 0 := by
      dsimp [K, t]
      rw [htK_eq, Nat.sub_self]
    change winSum α (K - t K) K ≤ 1 / (4 * A) at hK_bd
    rwa [hsub0] at hK_bd
  have hae : ∀ᵐ ω ∂Pr, ∀ j, ‖w j ω‖ ≤ A₂ * ‖saIter F α x₀ Y w j ω‖ + B₂ :=
    ae_all_iff.mpr hinst.2.2.2.2.2.2.2.2.2
  have hle_c1 : ∀ k ≤ K, ∀ᵐ ω ∂Pr,
      ‖saIter F α x₀ Y w k ω - xstar‖ ^ 2 ≤ c1 x₀ xstar A B := fun k hk => by
    filter_upwards [hae] with ω hω
    have h2 := (pathwise_window_drift F x₀ Y w α A₁ B₁ A₂ B₂ hinst.1 hA₂ hB₂
      (fun j => (hpos j).le) ω hω (Nat.zero_le K) hsum0 k
      (Finset.mem_Icc.mpr ⟨Nat.zero_le k, hk⟩)).1
    change ‖saIter F α x₀ Y w k ω - x₀‖ ≤
      2 * winSum α 0 K * (Aconst A₁ A₂ * ‖x₀‖ + Bconst B₁ B₂) at h2
    have h4 : 4 * A * winSum α 0 K ≤ 1 := by
      rw [mul_comm]; exact (le_div_iff₀ (by positivity : 0 < 4 * A)).mp hsum0
    have hS_nn : 0 ≤ winSum α 0 K := Finset.sum_nonneg fun _ _ => (hpos _).le
    have hinit : ‖saIter F α x₀ Y w k ω - x₀‖ ≤ (1 / 2 : ℝ) * ‖x₀‖ + 2 * winSum α 0 K * B := by
      nlinarith [norm_nonneg x₀]
    have h4B : 4 * winSum α 0 K * B ≤ B / A := by
      rw [le_div_iff₀ hA]; nlinarith
    have htri : ‖saIter F α x₀ Y w k ω - xstar‖ ≤ ‖x₀ - xstar‖ + ‖saIter F α x₀ Y w k ω - x₀‖ := by
      have h := norm_add_le (x₀ - xstar) (saIter F α x₀ Y w k ω - x₀)
      rwa [show (x₀ - xstar) + (saIter F α x₀ Y w k ω - x₀) = saIter F α x₀ Y w k ω - xstar by abel] at h
    rw [c1]
    exact pow_le_pow_left₀ (norm_nonneg _) (htri.trans (by nlinarith [norm_nonneg x₀])) 2
  refine ⟨fun k hk => hle_c1 k hk.le, fun k hk => ?_⟩
  let φ₁ := phi1 ℓ u θ
  let φ₂ := phi2 β ℓ u θ
  let φ₃ := phi3 L ℓ u θ
  have hφ₂_pos : 0 < φ₂ := phi2_pos_of_smoothing hsm
  have hφ₂_lt2 : φ₂ < 2 := phi2_lt_two_of_smoothing hsm
  have h1nn : ∀ j ∈ Finset.Ico K k, 0 ≤ 1 - φ₂ * α j := fun j hj => by
    have hjK : K ≤ j := (Finset.mem_Ico.mp hj).1
    have hα4 : α j ≤ 1 / 4 :=
      ((le_winSum_of_antitone (fun m => (hpos m).le) hA1.1 (ht1 j hjK) (hK_mem j hjK)).trans
        ((hA1.2 j (hK_mem j hjK)).trans (min_le_right _ _))).trans
        (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
    nlinarith [(hpos j).le]
  let u₂ := 2 * (1 + θ * u ^ 2)
  let seq : ℕ → ℝ := fun j => u₂ * ∫ ω, moreauM s θ (saIter F α x₀ Y w j ω - xstar) ∂Pr
  have hu_step : ∀ j ∈ Finset.Ico K k,
      seq (j + 1) ≤ (1 - φ₂ * α j) * seq j +
        (φ₃ * c2 xstar A B) * (α j * winSum α (j - t j) j) := fun j hj => by
    have hjK : K ≤ j := (Finset.mem_Ico.mp hj).1
    have h6 := lemma_A_6 Pr P μ C σ hchain β A₁ B₁ A₂ B₂ s L ℓ u θ hsm α hpos hA1
      F x₀ xstar Y G w hinst j (ht1 j hjK) (hK_mem j hjK)
    have hIM_nn : 0 ≤ ∫ ω, moreauM s θ (saIter F α x₀ Y w j ω - xstar) ∂Pr :=
      integral_nonneg fun ω => moreauM_nonneg s L ℓ u θ hsm.1 hℓ hu hcmp hθ _
    let W := winSum α (j - t j) j
    have hW_nn : 0 ≤ W := Finset.sum_nonneg fun _ _ => (hpos _).le
    have hW_bd := (hA1.2 j (hK_mem j hjK)).trans (min_le_left _ _)
    have hφ₃_pos : 0 < φ₃ := by dsimp [φ₃]; rw [phi3]; positivity
    have hdrift : φ₂ + φ₃ * A ^ 2 * W ≤
        2 * (1 - β * (Real.sqrt (1 + θ * u ^ 2) / Real.sqrt (1 + θ * ℓ ^ 2))) := by
      have h1 : φ₃ * A ^ 2 * W ≤ φ₂ := by
        rw [mul_comm (φ₃ * A ^ 2) W]
        exact (le_div_iff₀ (mul_pos hφ₃_pos (sq_pos_of_pos hA))).mp hW_bd
      have h2 : φ₂ = 1 - β * (Real.sqrt (1 + θ * u ^ 2) / Real.sqrt (1 + θ * ℓ ^ 2)) := by
        dsimp [φ₂, phi2, phi1]
        rw [Real.sqrt_div (by positivity)]
      linarith
    have hrate : 1 - 2 * (1 - β * (Real.sqrt (1 + θ * u ^ 2) / Real.sqrt (1 + θ * ℓ ^ 2))) * α j +
        114 * L * A ^ 2 * (1 + θ * u ^ 2) * α j * W / (θ * ℓ ^ 2) ≤ 1 - φ₂ * α j := by
      have hφ₃_eq : 114 * L * A ^ 2 * (1 + θ * u ^ 2) * α j * W / (θ * ℓ ^ 2) =
          φ₃ * A ^ 2 * W * α j := by
        dsimp [φ₃, phi3]; ring
      rw [hφ₃_eq]
      linarith [mul_le_mul_of_nonneg_right hdrift (hpos j).le]
    have h6' := h6.trans (add_le_add (mul_le_mul_of_nonneg_right hrate hIM_nn) le_rfl)
    have hmul := mul_le_mul_of_nonneg_left h6' (by positivity : 0 ≤ u₂)
    have h57_eq : u₂ * (57 * L * α j * winSum α (j - stepMix P μ α j) j / (θ * ℓ ^ 2) *
        (Aconst A₁ A₂ * ‖xstar‖ + Bconst B₁ B₂) ^ 2) =
        φ₃ * c2 xstar A B * (α j * winSum α (j - t j) j) := by
      dsimp [u₂, φ₃, phi3, c2, t, A, B]
      ring
    change seq (j + 1) ≤ (1 - φ₂ * α j) * seq j + φ₃ * c2 xstar A B * (α j * winSum α (j - t j) j)
    dsimp [seq]
    nlinarith [h57_eq]
  have hrec := affine_rec_unroll hk h1nn hu_step
  have hcont_sq : Continuous (fun z : E => ‖z - xstar‖ ^ 2) :=
    (continuous_norm.comp (continuous_id.sub continuous_const)).pow 2
  have hni : ∀ j : ℕ, Integrable (fun ω => ‖saIter F α x₀ Y w j ω - xstar‖ ^ 2) Pr := fun j =>
    integrable_comp_saIter Pr P μ β A₁ B₁ A₂ B₂ α F x₀ xstar Y G w hinst hcont_sq j
  have hMi : ∀ j : ℕ, Integrable (fun ω => moreauM s θ (saIter F α x₀ Y w j ω - xstar)) Pr := fun j =>
    integrable_moreauM_saIter Pr P μ β A₁ B₁ A₂ B₂ s L ℓ u θ hsm α F x₀ xstar Y G w hinst j
  have hlo : ∫ ω, ‖saIter F α x₀ Y w k ω - xstar‖ ^ 2 ∂Pr ≤ seq k := by
    dsimp [seq, u₂]
    rw [← integral_const_mul]
    exact integral_mono_ae (hni k) ((hMi k).const_mul _) (Eventually.of_forall fun ω =>
      norm_sq_le_moreauM s L ℓ u θ hsm.1 hℓ hu hcmp hθ _)
  have hhi : seq K ≤ φ₁ * c1 x₀ xstar A B := by
    have h2 : 2 * (1 + θ * ℓ ^ 2) * ∫ ω, moreauM s θ (saIter F α x₀ Y w K ω - xstar) ∂Pr ≤
        ∫ ω, ‖saIter F α x₀ Y w K ω - xstar‖ ^ 2 ∂Pr := by
      rw [← integral_const_mul]
      exact integral_mono_ae ((hMi K).const_mul _) (hni K) (Eventually.of_forall fun ω =>
        moreauM_le_norm_sq s L ℓ u θ hsm.1 hℓ hu hcmp hθ _)
    have h1ℓ : 0 < 1 + θ * ℓ ^ 2 := by positivity
    have hseq_le : seq K ≤ φ₁ * ∫ ω, ‖saIter F α x₀ Y w K ω - xstar‖ ^ 2 ∂Pr := by
      dsimp [seq, u₂, φ₁, phi1]
      rw [show 2 * (1 + θ * u ^ 2) = (1 + θ * u ^ 2) / (1 + θ * ℓ ^ 2) * (2 * (1 + θ * ℓ ^ 2)) by
        field_simp [h1ℓ.ne']]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have hIK : ∫ ω, ‖saIter F α x₀ Y w K ω - xstar‖ ^ 2 ∂Pr ≤ c1 x₀ xstar A B := by
      refine (integral_mono_ae (hni K) (integrable_const _) (hle_c1 K le_rfl)).trans_eq ?_
      rw [integral_const, probReal_univ, one_smul]
    exact hseq_le.trans (mul_le_mul_of_nonneg_left hIK (by dsimp [φ₁, phi1]; positivity))
  have hp_nn : 0 ≤ ∏ j ∈ Finset.Ico K k, (1 - φ₂ * α j) := Finset.prod_nonneg h1nn
  exact hlo.trans (hrec.trans (add_le_add (mul_le_mul_of_nonneg_right hhi hp_nn) le_rfl))

lemma sum_constStep_geom_le {φ₂ a : ℝ} (hφ₂ : 0 < φ₂) (ha : 0 < a) (hprod : φ₂ * a ≤ 1)
    (T : ℕ) {K₀ k : ℕ} (hk : K₀ ≤ k) :
    ∑ i ∈ Finset.Ico K₀ k, a ^ 2 * (T : ℝ) * (1 - φ₂ * a) ^ (k - 1 - i) ≤ a * (T : ℝ) / φ₂ := by
  let r : ℝ := 1 - φ₂ * a
  have hsum : ∑ i ∈ Finset.Ico K₀ k, a ^ 2 * (T : ℝ) * r ^ (k - 1 - i) =
      (a * (T : ℝ) / φ₂) * (1 - r ^ (k - K₀)) := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hs : ∑ i ∈ Finset.Ico K₀ m, a ^ 2 * (T : ℝ) * r ^ (m + 1 - 1 - i) =
          r * ∑ i ∈ Finset.Ico K₀ m, a ^ 2 * (T : ℝ) * r ^ (m - 1 - i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have := (Finset.mem_Ico.mp hi).2
        rw [show m + 1 - 1 - i = (m - 1 - i) + 1 by omega, pow_succ]
        ring
      rw [Finset.sum_Ico_succ_top hm, hs, ih, show m + 1 - 1 - m = 0 by omega, pow_zero, mul_one,
        show m + 1 - K₀ = (m - K₀) + 1 by omega, pow_succ]
      dsimp [r]
      field_simp [hφ₂.ne']
      ring
  rw [hsum]
  have hr_nn : 0 ≤ r := by dsimp [r]; linarith
  have := pow_nonneg hr_nn (k - K₀)
  exact (mul_le_of_le_one_right (by positivity) (by linarith)).trans_eq (by ring)

theorem theorem_2_1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    [Nontrivial 𝒴] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (P : Matrix 𝒴 𝒴 ℝ) (μ : 𝒴 → ℝ) (C σ : ℝ) (hchain : Assumption23 P μ C σ)
    (β A₁ B₁ A₂ B₂ : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (s : E → ℝ) (L ℓ u θ : ℝ) (hsm : IsSmoothingData s L ℓ u θ β)
    (F : E → 𝒴 → E) (x₀ xstar : E) (Y : ℕ → Ω → 𝒴) (G : Filtration ℕ mΩ) (w : ℕ → Ω → E) :
    ((∃ αbar : ℝ, 0 < αbar ∧ αbar < 1 ∧ ∀ a : ℝ, 0 < a → a < αbar →
        a * (MarkovMixing.mixingTime P μ a : ℝ) ≤ min (phi2 β ℓ u θ / (phi3 L ℓ u θ * Aconst A₁ A₂ ^ 2)) (1 / (4 * Aconst A₁ A₂))) ∧
      (∀ a : ℝ, 0 < a → ∃ hbar : ℝ, 0 < hbar ∧ ∀ h : ℝ, hbar ≤ h → Admissible P μ (phi2 β ℓ u θ) (phi3 L ℓ u θ) (Aconst A₁ A₂) a 1 h) ∧
      (∀ ξ : ℝ, 0 < ξ → ξ < 1 → ∀ a : ℝ, 0 < a →
        ∃ hbar : ℝ, 0 < hbar ∧ ∀ h : ℝ, hbar ≤ h → Admissible P μ (phi2 β ℓ u θ) (phi3 L ℓ u θ) (Aconst A₁ A₂) a ξ h)) ∧
    (∀ αbar : ℝ, 0 < αbar → αbar < 1 →
      (∀ a : ℝ, 0 < a → a < αbar → a * (MarkovMixing.mixingTime P μ a : ℝ) ≤ min (phi2 β ℓ u θ / (phi3 L ℓ u θ * Aconst A₁ A₂ ^ 2)) (1 / (4 * Aconst A₁ A₂))) →
      ∀ a : ℝ, 0 < a → a < αbar → IsSAInstance Pr P μ β A₁ B₁ A₂ B₂ (fun _ => a) F x₀ xstar Y G w →
        (∀ k : ℕ, k < MarkovMixing.mixingTime P μ a → ∀ᵐ ω ∂Pr, ‖saIter F (fun _ => a) x₀ Y w k ω - xstar‖ ^ 2 ≤ c1 x₀ xstar (Aconst A₁ A₂) (Bconst B₁ B₂)) ∧
        ∀ k : ℕ, MarkovMixing.mixingTime P μ a ≤ k →
          ∫ ω, ‖saIter F (fun _ => a) x₀ Y w k ω - xstar‖ ^ 2 ∂Pr ≤
            phi1 ℓ u θ * c1 x₀ xstar (Aconst A₁ A₂) (Bconst B₁ B₂) * (1 - phi2 β ℓ u θ * a) ^ (k - MarkovMixing.mixingTime P μ a) +
              phi3 L ℓ u θ * c2 xstar (Aconst A₁ A₂) (Bconst B₁ B₂) / phi2 β ℓ u θ * (a * (MarkovMixing.mixingTime P μ a : ℝ))) ∧
    (∀ a h : ℝ, 0 < a → 0 < h → Admissible P μ (phi2 β ℓ u θ) (phi3 L ℓ u θ) (Aconst A₁ A₂) a 1 h → IsSAInstance Pr P μ β A₁ B₁ A₂ B₂ (polyStep a h 1) F x₀ xstar Y G w →
      (∀ k : ℕ, k < Kidx (stepMix P μ (polyStep a h 1)) → ∀ᵐ ω ∂Pr, ‖saIter F (polyStep a h 1) x₀ Y w k ω - xstar‖ ^ 2 ≤ c1 x₀ xstar (Aconst A₁ A₂) (Bconst B₁ B₂)) ∧
      ∀ k : ℕ, Kidx (stepMix P μ (polyStep a h 1)) ≤ k →
        (a < 1 / phi2 β ℓ u θ →
          ∫ ω, ‖saIter F (polyStep a h 1) x₀ Y w k ω - xstar‖ ^ 2 ∂Pr ≤
            phi1 ℓ u θ * c1 x₀ xstar (Aconst A₁ A₂) (Bconst B₁ B₂) * (((Kidx (stepMix P μ (polyStep a h 1)) : ℕ) + h) / ((k : ℝ) + h)) ^ (phi2 β ℓ u θ * a) +
              8 * a ^ 2 * phi3 L ℓ u θ * c2 xstar (Aconst A₁ A₂) (Bconst B₁ B₂) / (1 - phi2 β ℓ u θ * a) * ((stepMix P μ (polyStep a h 1) k : ℝ) / ((k : ℝ) + h) ^ (phi2 β ℓ u θ * a))) ∧
        (a = 1 / phi2 β ℓ u θ →
          ∫ ω, ‖saIter F (polyStep a h 1) x₀ Y w k ω - xstar‖ ^ 2 ∂Pr ≤
            phi1 ℓ u θ * c1 x₀ xstar (Aconst A₁ A₂) (Bconst B₁ B₂) * (((Kidx (stepMix P μ (polyStep a h 1)) : ℕ) + h) / ((k : ℝ) + h)) +
              8 * a ^ 2 * phi3 L ℓ u θ * c2 xstar (Aconst A₁ A₂) (Bconst B₁ B₂) * ((stepMix P μ (polyStep a h 1) k : ℝ) * Real.log ((k : ℝ) + h) / ((k : ℝ) + h))) ∧
        (1 / phi2 β ℓ u θ < a →
          ∫ ω, ‖saIter F (polyStep a h 1) x₀ Y w k ω - xstar‖ ^ 2 ∂Pr ≤
            phi1 ℓ u θ * c1 x₀ xstar (Aconst A₁ A₂) (Bconst B₁ B₂) * (((Kidx (stepMix P μ (polyStep a h 1)) : ℕ) + h) / ((k : ℝ) + h)) ^ (phi2 β ℓ u θ * a) +
              8 * Real.exp 1 * a ^ 2 * phi3 L ℓ u θ * c2 xstar (Aconst A₁ A₂) (Bconst B₁ B₂) / (phi2 β ℓ u θ * a - 1) * ((stepMix P μ (polyStep a h 1) k : ℝ) / ((k : ℝ) + h)))) ∧
    (∀ ξ a h : ℝ, 0 < ξ → ξ < 1 → 0 < a → 0 < h → Admissible P μ (phi2 β ℓ u θ) (phi3 L ℓ u θ) (Aconst A₁ A₂) a ξ h → IsSAInstance Pr P μ β A₁ B₁ A₂ B₂ (polyStep a h ξ) F x₀ xstar Y G w →
      (∀ k : ℕ, k < Kidx (stepMix P μ (polyStep a h ξ)) → ∀ᵐ ω ∂Pr, ‖saIter F (polyStep a h ξ) x₀ Y w k ω - xstar‖ ^ 2 ≤ c1 x₀ xstar (Aconst A₁ A₂) (Bconst B₁ B₂)) ∧
      ∀ k : ℕ, Kidx (stepMix P μ (polyStep a h ξ)) ≤ k →
        ∫ ω, ‖saIter F (polyStep a h ξ) x₀ Y w k ω - xstar‖ ^ 2 ∂Pr ≤
          phi1 ℓ u θ * c1 x₀ xstar (Aconst A₁ A₂) (Bconst B₁ B₂) * Real.exp (-(phi2 β ℓ u θ * a / (1 - ξ)) * (((k : ℝ) + h) ^ (1 - ξ) - ((Kidx (stepMix P μ (polyStep a h ξ)) : ℕ) + h) ^ (1 - ξ))) +
            4 * phi3 L ℓ u θ * c2 xstar (Aconst A₁ A₂) (Bconst B₁ B₂) * a / phi2 β ℓ u θ * ((stepMix P μ (polyStep a h ξ) k : ℝ) / ((k : ℝ) + h) ^ ξ)) := by
  have hth := thresholds_exist P μ C σ hchain β A₁ A₂ hA₁ hA₂ s L ℓ u θ hsm
  have hA : 1 < Aconst A₁ A₂ := by dsimp [Aconst]; linarith
  have hφ₂_pos : 0 < phi2 β ℓ u θ := phi2_pos_of_smoothing hsm
  have hφ₂_lt2 : phi2 β ℓ u θ < 2 := phi2_lt_two_of_smoothing hsm
  have hφ₃_pos : 0 < phi3 L ℓ u θ := by
    have := hsm.1.2.1; have := hsm.2.1; have := hsm.2.2.1; have := hsm.2.2.2.2.1
    rw [phi3]; positivity
  refine ⟨hth.2, ?_, ?_, ?_⟩
  · intro αbar _hα0 _hα1 hcond a ha ha_lt hinst
    have hαbar_le : αbar ≤ 1 / (4 * Aconst A₁ A₂) := by
      by_contra! hgt
      let a' := (1 / (4 * Aconst A₁ A₂) + min (1 / 2) αbar) / 2
      have h14 : 1 / (4 * Aconst A₁ A₂) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have ha'1 : 1 / (4 * Aconst A₁ A₂) < a' := by dsimp [a']; linarith [lt_min h14 hgt]
      have ha'2 : a' < 1 / 2 := by dsimp [a']; linarith [min_le_left (1 / 2) αbar, lt_min h14 hgt]
      have ha'3 : a' < αbar := by dsimp [a']; linarith [min_le_right (1 / 2) αbar, lt_min h14 hgt]
      have ha'_pos : 0 < a' := lt_trans (by positivity) ha'1
      have ht1' : 1 ≤ MarkovMixing.mixingTime P μ a' :=
        one_le_mixingTime hchain ha'_pos ha'2
      have hmul' : a' * (MarkovMixing.mixingTime P μ a' : ℝ) ≤ 1 / (4 * Aconst A₁ A₂) :=
        (hcond a' ha'_pos ha'3).trans (min_le_right _ _)
      have hge' : a' ≤ a' * (MarkovMixing.mixingTime P μ a' : ℝ) :=
        le_mul_of_one_le_right ha'_pos.le (Nat.one_le_cast.mpr ht1')
      linarith
    have ha_half : a < 1 / 2 := by
      have h14 : 1 / (4 * Aconst A₁ A₂) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    have ht1_a : 1 ≤ MarkovMixing.mixingTime P μ a :=
      one_le_mixingTime hchain ha ha_half
    let t : ℕ → ℕ := stepMix P μ (fun _ => a)
    have ht_eq : ∀ j, t j = MarkovMixing.mixingTime P μ a := fun _ => rfl
    have hK_eq : Kidx t = MarkovMixing.mixingTime P μ a := by
      apply le_antisymm
      · exact Nat.sInf_le (fun j hj => by rw [ht_eq j]; exact hj)
      · have hne : {K₀ : ℕ | ∀ j, K₀ ≤ j → t j ≤ j}.Nonempty :=
          ⟨MarkovMixing.mixingTime P μ a, fun j hj => by rw [ht_eq j]; exact hj⟩
        have hmem := Nat.sInf_mem hne
        have := hmem (Kidx t) le_rfl
        rwa [ht_eq] at this
    have hA1 : ConditionA1 t (fun _ => a) (phi2 β ℓ u θ) (phi3 L ℓ u θ) (Aconst A₁ A₂) := by
      refine ⟨antitone_const, fun k _ => ?_⟩
      rw [ht_eq k, winSum, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      calc ((k - (k - MarkovMixing.mixingTime P μ a) : ℕ) : ℝ) * a
          ≤ (MarkovMixing.mixingTime P μ a : ℝ) * a := by
            gcongr; exact_mod_cast (by omega : k - (k - MarkovMixing.mixingTime P μ a) ≤ MarkovMixing.mixingTime P μ a)
        _ = a * (MarkovMixing.mixingTime P μ a : ℝ) := mul_comm _ _
        _ ≤ min (phi2 β ℓ u θ / (phi3 L ℓ u θ * Aconst A₁ A₂ ^ 2)) (1 / (4 * Aconst A₁ A₂)) :=
            hcond a ha ha_lt
    have hTA1 := theorem_A_1 Pr P μ C σ hchain β A₁ B₁ A₂ B₂ s L ℓ u θ hsm (fun _ => a)
      (fun _ => ha) hA1 F x₀ xstar Y G w hinst
      (fun k _ => by change 1 ≤ t k; rw [ht_eq k]; exact ht1_a)
      ⟨MarkovMixing.mixingTime P μ a, fun j hj => by change t j ≤ j; rw [ht_eq j]; exact hj⟩
    rw [hK_eq] at hTA1
    refine ⟨hTA1.1, fun k hk => ?_⟩
    have h2 := hTA1.2 k hk
    have hprod_eq : ∏ _j ∈ Finset.Ico (MarkovMixing.mixingTime P μ a) k, (1 - phi2 β ℓ u θ * a) =
        (1 - phi2 β ℓ u θ * a) ^ (k - MarkovMixing.mixingTime P μ a) := by
      rw [Finset.prod_const, Nat.card_Ico]
    have hsum_le : ∑ i ∈ Finset.Ico (MarkovMixing.mixingTime P μ a) k,
        a * winSum (fun _ => a) (i - t i) i * ∏ _j ∈ Finset.Ico (i + 1) k, (1 - phi2 β ℓ u θ * a) ≤
        a * (MarkovMixing.mixingTime P μ a : ℝ) / phi2 β ℓ u θ := by
      have hwin_eq : ∀ i ∈ Finset.Ico (MarkovMixing.mixingTime P μ a) k,
          a * winSum (fun _ => a) (i - t i) i * ∏ _j ∈ Finset.Ico (i + 1) k, (1 - phi2 β ℓ u θ * a) =
            a ^ 2 * (MarkovMixing.mixingTime P μ a : ℝ) * (1 - phi2 β ℓ u θ * a) ^ (k - 1 - i) := by
        intro i hi
        have hi1 : MarkovMixing.mixingTime P μ a ≤ i := (Finset.mem_Ico.mp hi).1
        have _hi2 : i < k := (Finset.mem_Ico.mp hi).2
        rw [ht_eq i, winSum, Finset.sum_const, Nat.card_Ico, Nat.sub_sub_self hi1, nsmul_eq_mul,
          Finset.prod_const, Nat.card_Ico, show k - (i + 1) = k - 1 - i by omega]
        ring
      rw [Finset.sum_congr rfl hwin_eq]
      have hprod1 : phi2 β ℓ u θ * a ≤ 1 := by
        have ha4 : a ≤ 1 / 4 := by
          have := le_mul_of_one_le_right ha.le (Nat.one_le_cast.mpr ht1_a)
          have := (this.trans (hcond a ha ha_lt)).trans (min_le_right _ _)
          have h4 : 1 / (4 * Aconst A₁ A₂) ≤ 1 / 4 :=
            div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
          linarith
        nlinarith
      exact sum_constStep_geom_le hφ₂_pos ha hprod1 (MarkovMixing.mixingTime P μ a) hk
    rw [hprod_eq] at h2
    have hc2_nn : 0 ≤ c2 xstar (Aconst A₁ A₂) (Bconst B₁ B₂) := by rw [c2]; positivity
    exact h2.trans (add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hφ₃_pos.le hc2_nn)).trans_eq (by ring)))
  · intro a h ha hh hadm hinst
    obtain ⟨_hK1, hK_mem, _, _⟩ := Kidx_polyStep_props hchain hφ₂_pos hφ₂_lt2.le hA ha hh zero_lt_one hadm
    have hTA1 := theorem_A_1 Pr P μ C σ hchain β A₁ B₁ A₂ B₂ s L ℓ u θ hsm (polyStep a h 1)
      (polyStep_pos ha hh 1) hadm.1 F x₀ xstar Y G w hinst (fun j _ => hadm.2.1 j)
      ⟨Kidx (stepMix P μ (polyStep a h 1)), hK_mem⟩
    refine ⟨hTA1.1, fun k hk => ?_⟩
    have hc1_nn : 0 ≤ c1 x₀ xstar (Aconst A₁ A₂) (Bconst B₁ B₂) := by rw [c1]; positivity
    have hc2_nn : 0 ≤ c2 xstar (Aconst A₁ A₂) (Bconst B₁ B₂) := by rw [c2]; positivity
    have hA7 := lemma_A_7 P μ C σ hchain β A₁ A₂ hA₁ hA₂ s L ℓ u θ hsm a h ha hh hadm
      (c1 x₀ xstar (Aconst A₁ A₂) (Bconst B₁ B₂)) (c2 xstar (Aconst A₁ A₂) (Bconst B₁ B₂))
      hc1_nn hc2_nn k hk
    have h2 := hTA1.2 k hk
    refine ⟨fun hlt => (h2.trans (hA7.1 hlt)).trans_eq (by ring),
      fun heq => (h2.trans (hA7.2.1 heq)).trans_eq (by ring),
      fun hgt => (h2.trans (hA7.2.2 hgt)).trans_eq (by ring)⟩
  · intro ξ a h hξ0 hξ1 ha hh hadm hinst
    obtain ⟨_hK1, hK_mem, _, _⟩ := Kidx_polyStep_props hchain hφ₂_pos hφ₂_lt2.le hA ha hh hξ0 hadm
    have hTA1 := theorem_A_1 Pr P μ C σ hchain β A₁ B₁ A₂ B₂ s L ℓ u θ hsm (polyStep a h ξ)
      (polyStep_pos ha hh ξ) hadm.1 F x₀ xstar Y G w hinst (fun j _ => hadm.2.1 j)
      ⟨Kidx (stepMix P μ (polyStep a h ξ)), hK_mem⟩
    refine ⟨hTA1.1, fun k hk => ?_⟩
    have hc1_nn : 0 ≤ c1 x₀ xstar (Aconst A₁ A₂) (Bconst B₁ B₂) := by rw [c1]; positivity
    have hc2_nn : 0 ≤ c2 xstar (Aconst A₁ A₂) (Bconst B₁ B₂) := by rw [c2]; positivity
    have hA8 := lemma_A_8 P μ C σ hchain β A₁ A₂ hA₁ hA₂ s L ℓ u θ hsm ξ a h hξ0 hξ1 ha hh hadm
      (c1 x₀ xstar (Aconst A₁ A₂) (Bconst B₁ B₂)) (c2 xstar (Aconst A₁ A₂) (Bconst B₁ B₂))
      hc1_nn hc2_nn k hk
    exact (hTA1.2 k hk).trans hA8

end MarkovSAGroup3
section
open MeasureTheory MarkovSA

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {𝒴 : Type*} [Fintype 𝒴] [DecidableEq 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [Nontrivial 𝒴] (Pr : Measure Ω) [IsProbabilityMeasure Pr]
    (P : Matrix 𝒴 𝒴 ℝ) (μ : 𝒴 → ℝ) (C σ : ℝ) (hchain : Assumption23 P μ C σ)
    (β A₁ B₁ A₂ B₂ : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂)
    (s : E → ℝ) (L ℓ u θ : ℝ) (hsm : IsSmoothingData s L ℓ u θ β)
    (F : E → 𝒴 → E) (x₀ xstar : E) (Y : ℕ → Ω → 𝒴) (G : Filtration ℕ mΩ) (w : ℕ → Ω → E) :
    ((∃ αbar : ℝ, 0 < αbar ∧ αbar < 1 ∧ ∀ a : ℝ, 0 < a → a < αbar →
        a * (MarkovMixing.mixingTime P μ a : ℝ) ≤ min (phi2 β ℓ u θ / (phi3 L ℓ u θ * Aconst A₁ A₂ ^ 2)) (1 / (4 * Aconst A₁ A₂))) ∧
      (∀ a : ℝ, 0 < a → ∃ hbar : ℝ, 0 < hbar ∧ ∀ h : ℝ, hbar ≤ h → Admissible P μ (phi2 β ℓ u θ) (phi3 L ℓ u θ) (Aconst A₁ A₂) a 1 h) ∧
      (∀ ξ : ℝ, 0 < ξ → ξ < 1 → ∀ a : ℝ, 0 < a →
        ∃ hbar : ℝ, 0 < hbar ∧ ∀ h : ℝ, hbar ≤ h → Admissible P μ (phi2 β ℓ u θ) (phi3 L ℓ u θ) (Aconst A₁ A₂) a ξ h)) ∧
    (∀ αbar : ℝ, 0 < αbar → αbar < 1 →
      (∀ a : ℝ, 0 < a → a < αbar → a * (MarkovMixing.mixingTime P μ a : ℝ) ≤ min (phi2 β ℓ u θ / (phi3 L ℓ u θ * Aconst A₁ A₂ ^ 2)) (1 / (4 * Aconst A₁ A₂))) →
      ∀ a : ℝ, 0 < a → a < αbar → IsSAInstance Pr P μ β A₁ B₁ A₂ B₂ (fun _ => a) F x₀ xstar Y G w →
        (∀ k : ℕ, k < MarkovMixing.mixingTime P μ a → ∀ᵐ ω ∂Pr, ‖saIter F (fun _ => a) x₀ Y w k ω - xstar‖ ^ 2 ≤ c1 x₀ xstar (Aconst A₁ A₂) (Bconst B₁ B₂)) ∧
        ∀ k : ℕ, MarkovMixing.mixingTime P μ a ≤ k →
          ∫ ω, ‖saIter F (fun _ => a) x₀ Y w k ω - xstar‖ ^ 2 ∂Pr ≤
            phi1 ℓ u θ * c1 x₀ xstar (Aconst A₁ A₂) (Bconst B₁ B₂) * (1 - phi2 β ℓ u θ * a) ^ (k - MarkovMixing.mixingTime P μ a) +
              phi3 L ℓ u θ * c2 xstar (Aconst A₁ A₂) (Bconst B₁ B₂) / phi2 β ℓ u θ * (a * (MarkovMixing.mixingTime P μ a : ℝ))) ∧
    (∀ a h : ℝ, 0 < a → 0 < h → Admissible P μ (phi2 β ℓ u θ) (phi3 L ℓ u θ) (Aconst A₁ A₂) a 1 h → IsSAInstance Pr P μ β A₁ B₁ A₂ B₂ (polyStep a h 1) F x₀ xstar Y G w →
      (∀ k : ℕ, k < Kidx (stepMix P μ (polyStep a h 1)) → ∀ᵐ ω ∂Pr, ‖saIter F (polyStep a h 1) x₀ Y w k ω - xstar‖ ^ 2 ≤ c1 x₀ xstar (Aconst A₁ A₂) (Bconst B₁ B₂)) ∧
      ∀ k : ℕ, Kidx (stepMix P μ (polyStep a h 1)) ≤ k →
        (a < 1 / phi2 β ℓ u θ →
          ∫ ω, ‖saIter F (polyStep a h 1) x₀ Y w k ω - xstar‖ ^ 2 ∂Pr ≤
            phi1 ℓ u θ * c1 x₀ xstar (Aconst A₁ A₂) (Bconst B₁ B₂) * (((Kidx (stepMix P μ (polyStep a h 1)) : ℕ) + h) / ((k : ℝ) + h)) ^ (phi2 β ℓ u θ * a) +
              8 * a ^ 2 * phi3 L ℓ u θ * c2 xstar (Aconst A₁ A₂) (Bconst B₁ B₂) / (1 - phi2 β ℓ u θ * a) * ((stepMix P μ (polyStep a h 1) k : ℝ) / ((k : ℝ) + h) ^ (phi2 β ℓ u θ * a))) ∧
        (a = 1 / phi2 β ℓ u θ →
          ∫ ω, ‖saIter F (polyStep a h 1) x₀ Y w k ω - xstar‖ ^ 2 ∂Pr ≤
            phi1 ℓ u θ * c1 x₀ xstar (Aconst A₁ A₂) (Bconst B₁ B₂) * (((Kidx (stepMix P μ (polyStep a h 1)) : ℕ) + h) / ((k : ℝ) + h)) +
              8 * a ^ 2 * phi3 L ℓ u θ * c2 xstar (Aconst A₁ A₂) (Bconst B₁ B₂) * ((stepMix P μ (polyStep a h 1) k : ℝ) * Real.log ((k : ℝ) + h) / ((k : ℝ) + h))) ∧
        (1 / phi2 β ℓ u θ < a →
          ∫ ω, ‖saIter F (polyStep a h 1) x₀ Y w k ω - xstar‖ ^ 2 ∂Pr ≤
            phi1 ℓ u θ * c1 x₀ xstar (Aconst A₁ A₂) (Bconst B₁ B₂) * (((Kidx (stepMix P μ (polyStep a h 1)) : ℕ) + h) / ((k : ℝ) + h)) ^ (phi2 β ℓ u θ * a) +
              8 * Real.exp 1 * a ^ 2 * phi3 L ℓ u θ * c2 xstar (Aconst A₁ A₂) (Bconst B₁ B₂) / (phi2 β ℓ u θ * a - 1) * ((stepMix P μ (polyStep a h 1) k : ℝ) / ((k : ℝ) + h)))) ∧
    (∀ ξ a h : ℝ, 0 < ξ → ξ < 1 → 0 < a → 0 < h → Admissible P μ (phi2 β ℓ u θ) (phi3 L ℓ u θ) (Aconst A₁ A₂) a ξ h → IsSAInstance Pr P μ β A₁ B₁ A₂ B₂ (polyStep a h ξ) F x₀ xstar Y G w →
      (∀ k : ℕ, k < Kidx (stepMix P μ (polyStep a h ξ)) → ∀ᵐ ω ∂Pr, ‖saIter F (polyStep a h ξ) x₀ Y w k ω - xstar‖ ^ 2 ≤ c1 x₀ xstar (Aconst A₁ A₂) (Bconst B₁ B₂)) ∧
      ∀ k : ℕ, Kidx (stepMix P μ (polyStep a h ξ)) ≤ k →
        ∫ ω, ‖saIter F (polyStep a h ξ) x₀ Y w k ω - xstar‖ ^ 2 ∂Pr ≤
          phi1 ℓ u θ * c1 x₀ xstar (Aconst A₁ A₂) (Bconst B₁ B₂) * Real.exp (-(phi2 β ℓ u θ * a / (1 - ξ)) * (((k : ℝ) + h) ^ (1 - ξ) - ((Kidx (stepMix P μ (polyStep a h ξ)) : ℕ) + h) ^ (1 - ξ))) +
            4 * phi3 L ℓ u θ * c2 xstar (Aconst A₁ A₂) (Bconst B₁ B₂) * a / phi2 β ℓ u θ * ((stepMix P μ (polyStep a h ξ) k : ℝ) / ((k : ℝ) + h) ^ ξ)) :=
  MarkovSAGroup3.theorem_2_1 Pr P μ C σ hchain β A₁ B₁ A₂ B₂ hA₁ hA₂ s L ℓ u θ hsm F x₀ xstar Y G w

end
