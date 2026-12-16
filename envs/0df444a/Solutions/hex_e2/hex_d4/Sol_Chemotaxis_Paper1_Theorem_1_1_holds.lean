-- Prove2me | solution 1 for Chemotaxis.Paper1.Theorem_1_1.holds
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:02:17.14859+00:00
-- url     : https://prove2.me/submissions/03a9d88d-f07c-40e7-9f66-cbac62ea98dd

import Definitions.hex_cb.hex_5c.Def_Chemotaxis_Paper1_WaveLocalUniformClosedGraph
import Definitions.hex_da.hex_98.Def_Chemotaxis_Paper1_WaveNegativePinnedOrbit
import Definitions.hex_74.hex_38.Def_Chemotaxis_Paper1_WaveNegativeRotheCore
import Definitions.hex_f3.hex_a2.Def_Chemotaxis_Paper1_WaveNegativeSelfStepSchauder
import Definitions.hex_38.hex_1f.Def_Chemotaxis_Paper1_WavePaperStationaryFloor
import Definitions.hex_56.hex_b6.Def_Chemotaxis_Paper1_WavePositiveStrictMaximum
import Definitions.hex_72.hex_5e.Def_Chemotaxis_Paper1_WaveRotheSchauderData
import Definitions.hex_c7.hex_b7.Def_Chemotaxis_Paper1_WaveTrapProps
import Mathlib
import Theorems.hex_de.hex_7d.Thm_Chemotaxis_Paper1_frozenElliptic_tendsto_atBot_of_U_tendsto
import Theorems.hex_11.hex_0d.Thm_Chemotaxis_Paper1_frozenElliptic_tendsto_atBot_of_profile_tendsto
import Theorems.hex_8e.hex_34.Thm_Chemotaxis_Paper1_frozenElliptic_tendsto_atTop_of_U_tendsto
import Theorems.hex_5e.hex_e1.Thm_Chemotaxis_Paper1_paperGreenSingleOrbitClosedGraph_of_stepAnalytic
import Theorems.hex_81.hex_dc.Thm_Chemotaxis_Paper1_paperImplicitStep_ge_lowerBarrierPlateau_positive_tailfree
import Theorems.hex_44.hex_46.Thm_Chemotaxis_Paper1_paperStepSource_locallyUniform_nonDiagonal
import Theorems.hex_b2.hex_19.Thm_Chemotaxis_Paper1_paperStepSource_locallyUniform_nonDiagonal_inWaveTrap
import Theorems.hex_42.hex_0b.Thm_Chemotaxis_Paper1_positiveStationary_eq_one_of_uniformlyPositive
import Theorems.hex_3c.hex_3d.Thm_Chemotaxis_Paper1_positiveStationary_leftTranslationCluster
import Theorems.hex_fb.hex_4b.Thm_Chemotaxis_Paper1_stationary_second_deriv_abs_le_of_trap

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
namespace Chemotaxis.Paper1
noncomputable section
theorem FrozenStationaryWaveProfile.mk_from_stationary
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (hc : 0 < c)
    (hU_pos : ∀ x, 0 < U x)
    (hU_bdd : IsCUnifBdd U)
    (hstat : ∀ x, frozenWaveOperator p c U U x = 0)
    (hlim_neg : Tendsto U atBot (𝓝 1) ∧ Tendsto (frozenElliptic p U) atBot (𝓝 1))
    (hlim_pos : Tendsto U atTop (𝓝 0) ∧ Tendsto (frozenElliptic p U) atTop (𝓝 0)) :
    FrozenStationaryWaveProfile p c U :=
  { hc
    U_pos := hU_pos
    stationary_eq := hstat
    elliptic_eq := frozenElliptic_ode p hU_bdd (fun x => (hU_pos x).le)
    lim_neg_inf := hlim_neg
    lim_pos_inf := hlim_pos }
theorem FrozenStationaryWaveProfile.mk_auto_limits
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (hc : 0 < c)
    (hU_pos : ∀ x, 0 < U x)
    (hU_bdd : IsCUnifBdd U)
    (hstat : ∀ x, frozenWaveOperator p c U U x = 0)
    (hU_lim_neg : Tendsto U atBot (𝓝 1))
    (hU_lim_pos : Tendsto U atTop (𝓝 0)) :
    FrozenStationaryWaveProfile p c U :=
  FrozenStationaryWaveProfile.mk_from_stationary hc hU_pos hU_bdd hstat
    ⟨hU_lim_neg, frozenElliptic_tendsto_atBot_of_U_tendsto p hU_bdd
      (fun x => (hU_pos x).le) hU_lim_neg⟩
    ⟨hU_lim_pos, frozenElliptic_tendsto_atTop_of_U_tendsto p hU_bdd
      (fun x => (hU_pos x).le) hU_lim_pos⟩
theorem FrozenStationaryWaveProfile.to_travelingWave
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (h : FrozenStationaryWaveProfile p c U) :
    IsTravelingWave p c U (frozenElliptic p U) := by
  refine
    { hc := h.hc
      U_pos := h.U_pos
      ode_U := ?_
      ode_V := h.elliptic_eq
      lim_neg_inf := h.lim_neg_inf
      lim_pos_inf := h.lim_pos_inf }
  intro x
  simpa [frozenWaveOperator] using h.stationary_eq x
theorem FrozenStationaryWaveProfile.to_monotoneTravelingWave
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (h : FrozenStationaryWaveProfile p c U)
    (hUmono : ∀ x, deriv U x ≤ 0)
    (hVmono : ∀ x, deriv (frozenElliptic p U) x ≤ 0) :
    IsMonotoneTravelingWave p c U (frozenElliptic p U) :=
  ⟨h.to_travelingWave, hUmono, hVmono⟩
theorem expDecay_tendsto_atTop {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (expDecay κ) atTop (𝓝 0) := by
  have hmul : Tendsto (fun x : ℝ => κ * x) atTop atTop :=
    (Filter.tendsto_id.atTop_mul_const hκ).congr (fun x => mul_comm x κ)
  have hneg : Tendsto (fun x : ℝ => -(κ * x)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hmul
  have hsimpa := Real.tendsto_exp_atBot.comp hneg
  exact hsimpa
theorem upperBarrier_mono_M {κ M₁ M₂ : ℝ} (hM : M₁ ≤ M₂) (x : ℝ) :
    upperBarrier κ M₁ x ≤ upperBarrier κ M₂ x :=
  min_le_min hM le_rfl
theorem upperBarrier_isBddFun {κ M : ℝ} (hM : 0 ≤ M) :
    IsBddFun (upperBarrier κ M) := by
  refine ⟨M, ?_⟩
  intro x
  rw [abs_of_nonneg (upperBarrier_nonneg hM x)]
  exact upperBarrier_le_M κ M x
theorem upperBarrier_cunif_bdd {κ M : ℝ} (hM : 0 ≤ M) :
    IsCUnifBdd (upperBarrier κ M) :=
  ⟨upperBarrier_continuous κ M, upperBarrier_isBddFun hM⟩
theorem lowerBarrierXPlus_of_exp_choice
    {κ κtilde x : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ) :
    lowerBarrierXPlus κ κtilde
        (κ / κtilde * Real.exp ((κtilde - κ) * x)) = x := by
  have hκtilde : 0 < κtilde := by linarith
  unfold lowerBarrierXPlus
  have harg :
      κtilde * (κ / κtilde * Real.exp ((κtilde - κ) * x)) / κ =
        Real.exp ((κtilde - κ) * x) := by
    field_simp [ne_of_gt hκ, ne_of_gt hκtilde]
  rw [harg, Real.log_exp]
  field_simp [ne_of_gt hgap]
theorem lowerBarrierXPlus_mono_D
    {κ κtilde D₁ D₂ : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ)
    (hD₁ : 0 < D₁) (hDle : D₁ ≤ D₂) :
    lowerBarrierXPlus κ κtilde D₁ ≤ lowerBarrierXPlus κ κtilde D₂ := by
  have hκtilde : 0 < κtilde := by linarith
  have harg₁ : 0 < κtilde * D₁ / κ := by positivity
  have hmul : κtilde * D₁ ≤ κtilde * D₂ :=
    mul_le_mul_of_nonneg_left hDle hκtilde.le
  have hargle : κtilde * D₁ / κ ≤ κtilde * D₂ / κ :=
    div_le_div_of_nonneg_right hmul hκ.le
  unfold lowerBarrierXPlus
  exact div_le_div_of_nonneg_right (Real.log_le_log harg₁ hargle) hgap.le
theorem lowerBarrierExpXPlus_antitone_D
    {κ κtilde D₁ D₂ : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ)
    (hD₁ : 0 < D₁) (hDle : D₁ ≤ D₂) :
    Real.exp (-κ * lowerBarrierXPlus κ κtilde D₂) ≤
      Real.exp (-κ * lowerBarrierXPlus κ κtilde D₁) := by
  apply Real.exp_le_exp.mpr
  have hx :=
    lowerBarrierXPlus_mono_D hκ hgap hD₁ hDle
  nlinarith [mul_nonneg hκ.le (sub_nonneg.mpr hx)]
theorem exists_D_gt_with_exp_xplus_le
    {κ κtilde M B : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ)
    (hM : 0 < M) :
    ∃ D > B, Real.exp (-κ * lowerBarrierXPlus κ κtilde D) ≤ M := by
  have hκtilde : 0 < κtilde := by linarith
  let x₀ : ℝ := max 0 (-(Real.log M) / κ)
  let Dneed : ℝ := κ / κtilde * Real.exp ((κtilde - κ) * x₀)
  let D : ℝ := max (B + 1) Dneed
  have hDneed_pos : 0 < Dneed := by
    dsimp [Dneed]
    positivity
  have hB_D : B < D := by
    have h : B < B + 1 := by linarith
    exact lt_of_lt_of_le h (le_max_left _ _)
  have hDneed_le_D : Dneed ≤ D := le_max_right _ _
  have hx₀_bound : Real.exp (-κ * x₀) ≤ M := by
    have hx₀_ge : -(Real.log M) / κ ≤ x₀ := le_max_right _ _
    have hmul : -κ * x₀ ≤ Real.log M := by
      rw [neg_mul]
      have hmul' := mul_le_mul_of_nonneg_left hx₀_ge hκ.le
      rw [mul_div_cancel₀ _ (ne_of_gt hκ)] at hmul'
      linarith
    calc
      Real.exp (-κ * x₀) ≤ Real.exp (Real.log M) :=
        Real.exp_le_exp.mpr hmul
      _ = M := Real.exp_log hM
  refine ⟨D, hB_D, ?_⟩
  calc
    Real.exp (-κ * lowerBarrierXPlus κ κtilde D) ≤
        Real.exp (-κ * lowerBarrierXPlus κ κtilde Dneed) :=
      lowerBarrierExpXPlus_antitone_D hκ hgap hDneed_pos hDneed_le_D
    _ = Real.exp (-κ * x₀) := by
      rw [lowerBarrierXPlus_of_exp_choice hκ hgap]
    _ ≤ M := hx₀_bound
theorem lowerBarrierRaw_antitoneOn_Ici_xplus
    {κ κtilde D : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ) (hD : 0 < D) :
    AntitoneOn (lowerBarrierRaw κ κtilde D)
      (Set.Ici (lowerBarrierXPlus κ κtilde D)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici _)
    (lowerBarrierRaw_continuous κ κtilde D).continuousOn ?_ ?_
  · intro x _hx
    exact (lowerBarrierRaw_hasDerivAt κ κtilde D x).differentiableAt.differentiableWithinAt
  · intro x hx
    exact lowerBarrierRaw_deriv_nonpos_of_xplus_le hκ hgap hD
      (by
        have hx' : lowerBarrierXPlus κ κtilde D < x := by
          simpa using hx
        exact hx'.le)
theorem lowerBarrierPlateau_continuous (κ κtilde D : ℝ) :
    Continuous (lowerBarrierPlateau κ κtilde D) := by
  unfold lowerBarrierPlateau
  exact continuous_if_le continuous_id continuous_const
    continuous_const.continuousOn
    (lowerBarrierRaw_continuous κ κtilde D).continuousOn
    (fun x hx => by rw [hx])
theorem lowerBarrierPlateau_isBddFun
    {κ κtilde D : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ) (hD : 0 < D) :
    IsBddFun (lowerBarrierPlateau κ κtilde D) := by
  refine ⟨Real.exp (-κ * lowerBarrierXPlus κ κtilde D), ?_⟩
  intro x
  rw [abs_of_nonneg (lowerBarrierPlateau_pos hκ hgap hD x).le]
  exact lowerBarrierPlateau_le_exp_xplus hκ.le hD.le x
theorem lowerBarrierPlateau_cunif_bdd
    {κ κtilde D : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ) (hD : 0 < D) :
    IsCUnifBdd (lowerBarrierPlateau κ κtilde D) :=
  ⟨lowerBarrierPlateau_continuous κ κtilde D,
    lowerBarrierPlateau_isBddFun hκ hgap hD⟩
theorem lowerBarrierPlateau_antitone
    {κ κtilde D : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ) (hD : 0 < D) :
    Antitone (lowerBarrierPlateau κ κtilde D) := by
  intro x y hxy
  by_cases hy : y ≤ lowerBarrierXPlus κ κtilde D
  · have hx : x ≤ lowerBarrierXPlus κ κtilde D := le_trans hxy hy
    rw [lowerBarrierPlateau_eq_const_of_le hx,
      lowerBarrierPlateau_eq_const_of_le hy]
  · have hylt : lowerBarrierXPlus κ κtilde D < y := lt_of_not_ge hy
    by_cases hx : x ≤ lowerBarrierXPlus κ κtilde D
    · rw [lowerBarrierPlateau_eq_const_of_le hx,
        lowerBarrierPlateau_eq_raw_of_xplus_lt hylt]
      exact lowerBarrierRaw_antitoneOn_Ici_xplus hκ hgap hD
        (le_rfl : lowerBarrierXPlus κ κtilde D ≤ lowerBarrierXPlus κ κtilde D)
        hylt.le hylt.le
    · have hxlt : lowerBarrierXPlus κ κtilde D < x := lt_of_not_ge hx
      rw [lowerBarrierPlateau_eq_raw_of_xplus_lt hxlt,
        lowerBarrierPlateau_eq_raw_of_xplus_lt hylt]
      exact lowerBarrierRaw_antitoneOn_Ici_xplus hκ hgap hD
        hxlt.le hylt.le hxy
theorem IsBddFun.convex_combo
    {u v : ℝ → ℝ} {θ : ℝ}
    (_hθ0 : 0 ≤ θ) (_hθ1 : θ ≤ 1)
    (hu : IsBddFun u) (hv : IsBddFun v) :
    IsBddFun (fun x => θ * u x + (1 - θ) * v x) := by
  rcases hu with ⟨Mu, hu⟩
  rcases hv with ⟨Mv, hv⟩
  refine ⟨|θ| * Mu + |1 - θ| * Mv, ?_⟩
  intro x
  calc
    |θ * u x + (1 - θ) * v x| ≤
        |θ * u x| + |(1 - θ) * v x| := abs_add_le _ _
    _ = |θ| * |u x| + |1 - θ| * |v x| := by rw [abs_mul, abs_mul]
    _ ≤ |θ| * Mu + |1 - θ| * Mv := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (hu x) (abs_nonneg θ))
        (mul_le_mul_of_nonneg_left (hv x) (abs_nonneg (1 - θ)))
theorem IsCUnifBdd.convex_combo
    {u v : ℝ → ℝ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hu : IsCUnifBdd u) (hv : IsCUnifBdd v) :
    IsCUnifBdd (fun x => θ * u x + (1 - θ) * v x) := by
  constructor
  · exact (continuous_const.mul hu.1).add (continuous_const.mul hv.1)
  · exact IsBddFun.convex_combo hθ0 hθ1 hu.2 hv.2
theorem InWaveTrapSet.tendsto_atTop_zero
    {κ M : ℝ} {u : ℝ → ℝ}
    (hκ : 0 < κ) (h : InWaveTrapSet κ M u) :
    Tendsto u atTop (𝓝 0) := by
  have hupper : Tendsto (fun x : ℝ => Real.exp (-κ * x)) atTop (𝓝 0) := by
    convert expDecay_tendsto_atTop hκ using 1
    ext x
    simp [expDecay]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hupper (fun x => h.nonneg x) (fun x => h.le_exp x)
theorem InWaveTrapSet.le_one_of_M_le_one {κ M : ℝ} {u : ℝ → ℝ}
    (h : InWaveTrapSet κ M u) (hM : M ≤ 1) (x : ℝ) :
    u x ≤ 1 :=
  le_trans (h.le_M x) hM
theorem upperBarrier_mem_InWaveTrapSet {κ M : ℝ} (hM : 0 ≤ M) :
    InWaveTrapSet κ M (upperBarrier κ M) := by
  refine ⟨upperBarrier_cunif_bdd hM, ?_⟩
  intro x
  exact ⟨upperBarrier_nonneg hM x, le_rfl⟩
theorem lowerBarrierPlateau_mem_InWaveTrapSet_exp_xplus
    {κ κtilde D : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ) (hD : 0 < D) :
    InWaveTrapSet κ
      (Real.exp (-κ * lowerBarrierXPlus κ κtilde D))
      (lowerBarrierPlateau κ κtilde D) := by
  refine ⟨lowerBarrierPlateau_cunif_bdd hκ hgap hD, ?_⟩
  intro x
  refine ⟨(lowerBarrierPlateau_pos hκ hgap hD x).le, ?_⟩
  exact le_min
    (lowerBarrierPlateau_le_exp_xplus hκ.le hD.le x)
    (lowerBarrierPlateau_le_exp hκ.le hD.le x)
theorem InWaveTrapSet.convex_combo
    {κ M : ℝ} {u v : ℝ → ℝ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hu : InWaveTrapSet κ M u) (hv : InWaveTrapSet κ M v) :
    InWaveTrapSet κ M (fun x => θ * u x + (1 - θ) * v x) := by
  refine ⟨IsCUnifBdd.convex_combo hθ0 hθ1 hu.cunif_bdd hv.cunif_bdd, ?_⟩
  intro x
  constructor
  · exact add_nonneg
      (mul_nonneg hθ0 (hu.nonneg x))
      (mul_nonneg (sub_nonneg.mpr hθ1) (hv.nonneg x))
  · calc
      θ * u x + (1 - θ) * v x ≤
          θ * upperBarrier κ M x + (1 - θ) * upperBarrier κ M x :=
        add_le_add
          (mul_le_mul_of_nonneg_left (hu.le_upperBarrier x) hθ0)
          (mul_le_mul_of_nonneg_left (hv.le_upperBarrier x) (sub_nonneg.mpr hθ1))
      _ = upperBarrier κ M x := by ring
theorem InWaveTrapSet.mono_M
    {κ M₁ M₂ : ℝ} {u : ℝ → ℝ}
    (hM : M₁ ≤ M₂) (h : InWaveTrapSet κ M₁ u) :
    InWaveTrapSet κ M₂ u := by
  refine ⟨h.cunif_bdd, ?_⟩
  intro x
  exact
    ⟨h.nonneg x,
      le_trans (h.le_upperBarrier x) (upperBarrier_mono_M hM x)⟩
theorem lowerBarrierPlateau_mem_InWaveTrapSet_of_exp_xplus_le
    {κ κtilde D M : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ)
    (hD : 0 < D)
    (hM : Real.exp (-κ * lowerBarrierXPlus κ κtilde D) ≤ M) :
    InWaveTrapSet κ M (lowerBarrierPlateau κ κtilde D) :=
  InWaveTrapSet.mono_M hM
    (lowerBarrierPlateau_mem_InWaveTrapSet_exp_xplus hκ hgap hD)
theorem lowerBarrierPlateau_mem_InMonotoneWaveTrapSet_of_exp_xplus_le
    {κ κtilde D M : ℝ} (hκ : 0 < κ) (hgap : 0 < κtilde - κ)
    (hD : 0 < D)
    (hM : Real.exp (-κ * lowerBarrierXPlus κ κtilde D) ≤ M) :
    InMonotoneWaveTrapSet κ M (lowerBarrierPlateau κ κtilde D) :=
  ⟨lowerBarrierPlateau_mem_InWaveTrapSet_of_exp_xplus_le hκ hgap hD hM,
    lowerBarrierPlateau_antitone hκ hgap hD⟩
theorem InWaveTrapSet.set_convex (κ M : ℝ) :
    Convex ℝ {u : ℝ → ℝ | InWaveTrapSet κ M u} := by
  rw [convex_iff_add_mem]
  intro u hu v hv a b ha hb hab
  have ha_le_one : a ≤ 1 := by nlinarith
  have hb_eq : b = 1 - a := by linarith
  have hfun : (a • u + b • v) = fun x => a * u x + (1 - a) * v x := by
    ext x
    simp [hb_eq, smul_eq_mul]
  change InWaveTrapSet κ M (a • u + b • v)
  rw [hfun]
  exact InWaveTrapSet.convex_combo ha ha_le_one hu hv
theorem InMonotoneWaveTrapSet.deriv_nonpos
    {κ M : ℝ} {u : ℝ → ℝ}
    (h : InMonotoneWaveTrapSet κ M u) (x : ℝ) :
    deriv u x ≤ 0 :=
  h.antitone.deriv_nonpos
theorem InMonotoneWaveTrapSet.le_M
    {κ M : ℝ} {u : ℝ → ℝ}
    (h : InMonotoneWaveTrapSet κ M u) (x : ℝ) :
    u x ≤ M :=
  h.trap.le_M x
theorem InMonotoneWaveTrapSet.le_exp
    {κ M : ℝ} {u : ℝ → ℝ}
    (h : InMonotoneWaveTrapSet κ M u) (x : ℝ) :
    u x ≤ Real.exp (-κ * x) :=
  h.trap.le_exp x
theorem InMonotoneWaveTrapSet.tendsto_atTop_zero
    {κ M : ℝ} {u : ℝ → ℝ}
    (hκ : 0 < κ) (h : InMonotoneWaveTrapSet κ M u) :
    Tendsto u atTop (𝓝 0) :=
  h.trap.tendsto_atTop_zero hκ
theorem InMonotoneWaveTrapSet.le_one_of_M_le_one
    {κ M : ℝ} {u : ℝ → ℝ}
    (h : InMonotoneWaveTrapSet κ M u) (hM : M ≤ 1) (x : ℝ) :
    u x ≤ 1 :=
  h.trap.le_one_of_M_le_one hM x
theorem upperBarrier_mem_InMonotoneWaveTrapSet
    {κ M : ℝ} (hκ : 0 ≤ κ) (hM : 0 ≤ M) :
    InMonotoneWaveTrapSet κ M (upperBarrier κ M) := by
  exact ⟨upperBarrier_mem_InWaveTrapSet hM, upperBarrier_antitone hκ⟩
theorem InMonotoneWaveTrapSet.convex_combo
    {κ M : ℝ} {u v : ℝ → ℝ} {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hu : InMonotoneWaveTrapSet κ M u)
    (hv : InMonotoneWaveTrapSet κ M v) :
    InMonotoneWaveTrapSet κ M
      (fun x => θ * u x + (1 - θ) * v x) := by
  refine
    ⟨InWaveTrapSet.convex_combo hθ0 hθ1 hu.trap hv.trap, ?_⟩
  intro x y hxy
  exact add_le_add
    (mul_le_mul_of_nonneg_left (hu.antitone hxy) hθ0)
    (mul_le_mul_of_nonneg_left (hv.antitone hxy) (sub_nonneg.mpr hθ1))
theorem InMonotoneWaveTrapSet.set_convex (κ M : ℝ) :
    Convex ℝ {u : ℝ → ℝ | InMonotoneWaveTrapSet κ M u} := by
  rw [convex_iff_add_mem]
  intro u hu v hv a b ha hb hab
  have ha_le_one : a ≤ 1 := by nlinarith
  have hb_eq : b = 1 - a := by linarith
  have hfun : (a • u + b • v) = fun x => a * u x + (1 - a) * v x := by
    ext x
    simp [hb_eq, smul_eq_mul]
  change InMonotoneWaveTrapSet κ M (a • u + b • v)
  rw [hfun]
  exact InMonotoneWaveTrapSet.convex_combo ha ha_le_one hu hv
theorem LocallyUniformConverges.comp_strictMono
    {fs : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {subseq : ℕ → ℕ}
    (h : LocallyUniformConverges fs f) (hsubseq : StrictMono subseq) :
    LocallyUniformConverges (fun n => fs (subseq n)) f := by
  intro R hR ε hε
  exact hsubseq.tendsto_atTop.eventually (h R hR ε hε)
theorem LocallyUniformConverges.le_of_forall_le
    {fs : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {b x : ℝ}
    (h : LocallyUniformConverges fs f)
    (hle : ∀ n, fs n x ≤ b) :
    f x ≤ b :=
  le_of_tendsto' (h.tendsto_at x) hle
theorem LocallyUniformConverges.nonneg_of_forall_nonneg
    {fs : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {x : ℝ}
    (h : LocallyUniformConverges fs f)
    (hnonneg : ∀ n, 0 ≤ fs n x) :
    0 ≤ f x :=
  le_of_tendsto_of_tendsto' tendsto_const_nhds (h.tendsto_at x) hnonneg
theorem LocallyUniformConverges.antitone_of_forall_antitone
    {fs : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h : LocallyUniformConverges fs f)
    (hanti : ∀ n, Antitone (fs n)) :
    Antitone f := by
  intro x y hxy
  exact le_of_tendsto_of_tendsto'
    (h.tendsto_at y) (h.tendsto_at x) (fun n => hanti n hxy)
end
end Chemotaxis.Paper1
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real
namespace Chemotaxis.Paper1
/-- **Main theorem.**  On a monotone wave trap the frozen elliptic field's
derivative is nonpositive everywhere. -/
theorem frozenElliptic_deriv_nonpos_of_monotone_trap
    (p : CMParams) (κ M : ℝ) (U : ℝ → ℝ)
    (hU : InMonotoneWaveTrapSet κ M U) (x : ℝ) :
    deriv (frozenElliptic p U) x ≤ 0 :=
  (frozenElliptic_antitone_of_monotone_trap p hU).deriv_nonpos
end Chemotaxis.Paper1
end

section
open Filter Topology Set
noncomputable section
namespace Chemotaxis.Paper1
/-- Compact range plus a sequentially closed, single-valued graph gives
sequential continuity in the compact-open topology.  This is the precise
topological reduction behind the difficult Rothe double-limit step. -/
theorem LocalUniformSequentiallyCompactRange.continuousOn_of_closedGraph
    {trap : (ℝ → ℝ) → Prop} {Tmap : (ℝ → ℝ) → ℝ → ℝ}
    (hcompact : LocalUniformSequentiallyCompactRange trap Tmap)
    (hgraph : LocalUniformSequentialClosedGraphOn trap Tmap) :
    LocalUniformContinuousOn trap Tmap := by
  intro seq u hseq hu hinput R hR ε hε
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  simp only [not_forall, not_lt] at hnot
  obtain ⟨sub, hsub, hbad⟩ :=
    Filter.extraction_of_frequently_atTop hnot
  obtain ⟨sub₂, hsub₂, V, hV, houtput⟩ :=
    hcompact (fun n => seq (sub n)) (fun n => hseq (sub n))
  have hsubcomp : StrictMono (sub ∘ sub₂) := hsub.comp hsub₂
  have hinput' :
      LocallyUniformConverges (fun n => seq (sub (sub₂ n))) u := by
    simpa [Function.comp_apply] using hinput.comp_strictMono hsubcomp
  have houtput' :
      LocallyUniformConverges
        (fun n => Tmap (seq (sub (sub₂ n)))) V := by
    simpa [Function.comp_apply] using houtput
  have hVU : V = Tmap u :=
    hgraph (fun n => seq (sub (sub₂ n))) u V
      (fun n => hseq (sub (sub₂ n))) hu hV hinput' houtput'
  have hgood : ∀ᶠ n in atTop,
      ∀ x : ℝ, x ∈ Set.Icc (-R) R →
        |Tmap (seq (sub (sub₂ n))) x - Tmap u x| < ε := by
    simpa [hVU] using houtput' R hR ε hε
  obtain ⟨n, hn⟩ := hgood.exists
  obtain ⟨x, hx, hge⟩ := hbad (sub₂ n)
  exact (not_lt_of_ge hge) (hn x hx)
end Chemotaxis.Paper1
end
end

section
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
variable {c lam : ℝ}
/-- A clean uniform-from-pointwise+equiLipschitz lemma (the bespoke finite-grid
`ε/3`).  We use an integer grid of spacing `η = ε/(3Λ)` (or any positive spacing
if `Λ = 0`); the `Int.floor` snaps each `x ∈ [−R,R]` to the nearest grid node. -/
theorem locallyUniform_of_pointwise_of_equiLipschitz
    {z : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hpt : ∀ x, Tendsto (fun k => z k x) atTop (𝓝 (f x)))
    (hzL : ∀ k, ∀ x y, |z k x - z k y| ≤ Λ * |x - y|)
    (hfL : ∀ x y, |f x - f y| ≤ Λ * |x - y|) :
    LocallyUniformConverges z f := by
  intro R hR ε hε
  -- grid spacing η > 0 with Λ·η ≤ ε/3
  set η : ℝ := ε / (3 * (Λ + 1)) with hη_def
  have hη_pos : 0 < η := by
    rw [hη_def]
    apply div_pos hε
    positivity
  have hΛη : Λ * η ≤ ε / 3 := by
    have h3 : (0:ℝ) < 3 * (Λ + 1) := by positivity
    have hηeq : η = ε / (3 * (Λ + 1)) := hη_def
    have hηval : Λ * η = Λ * ε / (3 * (Λ + 1)) := by rw [hηeq]; ring
    rw [hηval, div_le_iff₀ h3]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0:ℝ) < 3)]
    nlinarith [hΛ, hε]
  -- the finite set of grid nodes covering [−R,R]: g i = -R + i·η, i ∈ Finset.range (Nnode+1)
  obtain ⟨Nnode, hNnode⟩ := exists_nat_gt (2 * R / η)
  -- node positions
  set node : ℕ → ℝ := fun i => -R + (i : ℝ) * η with hnode_def
  -- every x ∈ [−R,R] is within η of some node i ≤ Nnode
  have hcover : ∀ x ∈ Set.Icc (-R) R, ∃ i : ℕ, i ≤ Nnode ∧ |x - node i| ≤ η := by
    intro x hx
    rw [Set.mem_Icc] at hx
    obtain ⟨hx1, hx2⟩ := hx
    -- i = ⌊(x+R)/η⌋
    set t : ℝ := (x + R) / η with ht_def
    have ht_nonneg : 0 ≤ t := by
      rw [ht_def]; apply div_nonneg _ hη_pos.le; linarith
    set i : ℕ := ⌊t⌋₊ with hi_def
    refine ⟨i, ?_, ?_⟩
    · -- i ≤ Nnode
      have hi_le_t : (i : ℝ) ≤ t := Nat.floor_le ht_nonneg
      have ht_le : t ≤ 2 * R / η := by
        rw [ht_def]
        have hnum : x + R ≤ 2 * R := by nlinarith [hx2]
        gcongr
      have hiR : (i : ℝ) < (Nnode : ℝ) := lt_of_le_of_lt (le_trans hi_le_t ht_le) hNnode
      have : i < Nnode := by exact_mod_cast hiR
      exact le_of_lt this
    · -- |x - node i| ≤ η : i = ⌊t⌋, so x+R ∈ [iη, (i+1)η)
      have hi_le_t : (i : ℝ) ≤ t := Nat.floor_le ht_nonneg
      have ht_lt : t < (i : ℝ) + 1 := Nat.lt_floor_add_one t
      have hlow : (i : ℝ) * η ≤ x + R := by
        have := mul_le_mul_of_nonneg_right hi_le_t hη_pos.le
        rwa [ht_def, div_mul_cancel₀ _ (ne_of_gt hη_pos)] at this
      have hhigh : x + R < ((i : ℝ) + 1) * η := by
        have := (mul_lt_mul_of_pos_right ht_lt hη_pos)
        rwa [ht_def, div_mul_cancel₀ _ (ne_of_gt hη_pos)] at this
      rw [hnode_def]
      rw [abs_le]
      constructor <;> [nlinarith [hlow]; nlinarith [hhigh]]
  -- For each node i ≤ Nnode, pointwise convergence gives N_i with |z k (node i) - f (node i)| < ε/3
  have hpt3 : ∀ i : ℕ, ∀ᶠ k in atTop, |z k (node i) - f (node i)| < ε / 3 := by
    intro i
    -- turn tendsto into |·| < ε/3
    have h2 := Metric.tendsto_atTop.mp (hpt (node i)) (ε/3) (by linarith)
    obtain ⟨N, hN⟩ := h2
    rw [eventually_atTop]
    exact ⟨N, fun k hk => by simpa [Real.dist_eq] using hN k hk⟩
  -- common N over the finite node set {0,…,Nnode}
  have hfin : ∀ᶠ k in atTop, ∀ i : ℕ, i ≤ Nnode → |z k (node i) - f (node i)| < ε / 3 := by
    have : ∀ᶠ k in atTop, ∀ i ∈ Finset.range (Nnode + 1),
        |z k (node i) - f (node i)| < ε / 3 := by
      apply (eventually_all_finset (Finset.range (Nnode + 1))).mpr
      intro i _; exact hpt3 i
    filter_upwards [this] with k hk i hi
    exact hk i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  -- finish: ε/3 triangle
  filter_upwards [hfin] with k hk x hx
  obtain ⟨i, hi_le, hxnode⟩ := hcover x hx
  have hnode_conv := hk i hi_le
  -- |z k x − f x| ≤ |z k x − z k node| + |z k node − f node| + |f node − f x|
  have hΛstep : Λ * |x - node i| ≤ ε / 3 :=
    le_trans (by gcongr) hΛη
  have hΛstep' : Λ * |node i - x| ≤ ε / 3 := by
    rw [abs_sub_comm]; exact hΛstep
  have hL1 : |z k x - z k (node i)| ≤ ε / 3 :=
    le_trans (hzL k x (node i)) hΛstep
  have hL3 : |f (node i) - f x| ≤ ε / 3 :=
    le_trans (hfL (node i) x) hΛstep'
  have htri1 : |z k x - f x|
      ≤ |z k x - z k (node i)| + |z k (node i) - f (node i)| + |f (node i) - f x| := by
    have e : z k x - f x
        = (z k x - z k (node i)) + (z k (node i) - f (node i)) + (f (node i) - f x) := by
      ring
    rw [e]
    calc |(z k x - z k (node i)) + (z k (node i) - f (node i)) + (f (node i) - f x)|
        ≤ |(z k x - z k (node i)) + (z k (node i) - f (node i))| + |f (node i) - f x| :=
          abs_add_le _ _
      _ ≤ |z k x - z k (node i)| + |z k (node i) - f (node i)| + |f (node i) - f x| := by
          have := abs_add_le (z k x - z k (node i)) (z k (node i) - f (node i))
          linarith
  have : |z k x - z k (node i)| + |z k (node i) - f (node i)| + |f (node i) - f x|
      < ε := by linarith [hL1, hL3, hnode_conv]
  linarith [htri1, this]
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set MeasureTheory
namespace Chemotaxis.Paper1
theorem not_profileNontrivial_zero :
    ¬ ProfileNontrivial (fun _ : ℝ => (0 : ℝ)) := by
  rintro ⟨x, hx⟩
  exact (lt_irrefl (0 : ℝ)) hx
 theorem stationaryJet_hasDerivWithinAt
    {U : ℝ → ℝ} (hU_diff : Differentiable ℝ U)
    (hUd_diff : Differentiable ℝ (deriv U)) (x : ℝ) :
    HasDerivWithinAt (stationaryJet U) (stationaryJetDeriv U x) (Ici x) x := by
  rw [hasDerivWithinAt_pi]
  intro i
  fin_cases i
  · simpa [stationaryJet, stationaryJetDeriv] using
      (hU_diff x).hasDerivAt.hasDerivWithinAt
  · simpa [stationaryJet, stationaryJetDeriv] using
      (hUd_diff x).hasDerivAt.hasDerivWithinAt
 theorem stationaryJet_continuous
    {U : ℝ → ℝ} (hU_diff : Differentiable ℝ U)
    (hUd_diff : Differentiable ℝ (deriv U)) :
    Continuous (stationaryJet U) := by
  refine continuous_pi ?_
  intro i
  fin_cases i
  · simpa [stationaryJet] using hU_diff.continuous
  · simpa [stationaryJet] using hUd_diff.continuous
/-- Grönwall zero-Cauchy uniqueness for a second-order scalar profile written
as the first-order jet `(U,U')`.

This is the direct linear-ODE uniqueness step used below.  The hypothesis
`hbound` is exactly the bounded-coefficient estimate
`‖(U',U'')‖ ≤ K ‖(U,U')‖` on the compact interval. -/
theorem stationaryJet_zero_of_gronwall_right
    {U : ℝ → ℝ} {a b K : ℝ}
    (_hab : a ≤ b)
    (hU_diff : Differentiable ℝ U)
    (hUd_diff : Differentiable ℝ (deriv U))
    (hbound : ∀ x ∈ Ico a b,
      ‖stationaryJetDeriv U x‖ ≤ K * ‖stationaryJet U x‖)
    (hUa : U a = 0) (hDa : deriv U a = 0) :
    ∀ x ∈ Icc a b, U x = 0 ∧ deriv U x = 0 := by
  have hjet0 : stationaryJet U a = 0 := by
    ext i
    fin_cases i <;> simp [stationaryJet, hUa, hDa]
  have hzero :
      ∀ x ∈ Icc a b, stationaryJet U x = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (f := stationaryJet U) (f' := stationaryJetDeriv U)
      (K := K) (a := a) (b := b)
      (stationaryJet_continuous hU_diff hUd_diff).continuousOn
      (fun x _hx => stationaryJet_hasDerivWithinAt hU_diff hUd_diff x)
      hjet0 hbound
  intro x hx
  have hxzero := hzero x hx
  constructor
  · have hcomp := congrFun hxzero 0
    simpa [stationaryJet] using hcomp
  · have hcomp := congrFun hxzero 1
    simpa [stationaryJet] using hcomp
/-- The strong maximum principle for one profile once its regularity and
linear Grönwall data are available. -/
theorem stationaryProfile_strictlyPositive_of_linearGronwall
    {U : ℝ → ℝ}
    (hU_nonneg : ∀ x, 0 ≤ U x)
    (hU_diff : Differentiable ℝ U)
    (hUd_diff : Differentiable ℝ (deriv U))
    (hlin : StationaryLinearGronwallProfileData U)
    (hnontriv : ProfileNontrivial U) :
    ∀ x, 0 < U x := by
  intro x₀
  by_contra hnot
  have hx₀_zero : U x₀ = 0 :=
    le_antisymm (not_lt.mp hnot) (hU_nonneg x₀)
  have hmin : IsLocalMin U x₀ := by
    dsimp [IsLocalMin, IsMinFilter]
    exact Eventually.of_forall fun x => by
      simpa [hx₀_zero] using hU_nonneg x
  have hx₀_deriv : deriv U x₀ = 0 :=
    hmin.hasDerivAt_eq_zero (hU_diff x₀).hasDerivAt
  rcases hlin x₀ hx₀_zero hx₀_deriv with ⟨hright, hleft⟩
  have hzero_all : ∀ y, U y = 0 := by
    intro y
    by_cases hxy : x₀ ≤ y
    · rcases hright y hxy with ⟨K, hK⟩
      exact (stationaryJet_zero_of_gronwall_right hxy
        hU_diff hUd_diff hK hx₀_zero hx₀_deriv y ⟨hxy, le_rfl⟩).1
    · have hyx : y ≤ x₀ := le_of_not_ge hxy
      rcases hleft y hyx with ⟨K, hK⟩
      let Urev : ℝ → ℝ := fun t => U (-t)
      have hneg_diff : Differentiable ℝ (fun t : ℝ => -t) :=
        differentiable_id.neg
      have hUrev_diff : Differentiable ℝ Urev := by
        intro t
        exact (hU_diff (-t)).comp t (hneg_diff t)
      have hUrev_deriv_eq :
          deriv Urev = fun t => -deriv U (-t) := by
        funext t
        simpa [Urev] using deriv_comp_neg (f := U) (x := t)
      have hUrev_deriv_diff : Differentiable ℝ (deriv Urev) := by
        rw [hUrev_deriv_eq]
        intro t
        exact ((hUd_diff (-t)).comp t (hneg_diff t)).neg
      have hrev0 : Urev (-x₀) = 0 := by
        simp [Urev, hx₀_zero]
      have hrevD : deriv Urev (-x₀) = 0 := by
        rw [hUrev_deriv_eq]
        simp [hx₀_deriv]
      have hle_rev : -x₀ ≤ -y := neg_le_neg hyx
      have hrez := stationaryJet_zero_of_gronwall_right hle_rev
        hUrev_diff hUrev_deriv_diff hK hrev0 hrevD (-y)
        ⟨hle_rev, le_rfl⟩
      simpa [Urev] using hrez.1
  have hUzero : U = fun _ : ℝ => (0 : ℝ) := funext hzero_all
  exact not_profileNontrivial_zero (by simpa [hUzero] using hnontriv)
 theorem stationaryJet_bound_of_second_deriv_abs_le
    {U : ℝ → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hsecond : ∀ x,
      |deriv (deriv U) x| ≤ A * |deriv U x| + B * |U x|) :
    ∃ K : ℝ, ∀ x,
      ‖stationaryJetDeriv U x‖ ≤ K * ‖stationaryJet U x‖ := by
  let K : ℝ := max 1 (A + B)
  have hK_nonneg : 0 ≤ K := by
    exact le_trans zero_le_one (le_max_left _ _)
  have hK_one : 1 ≤ K := le_max_left _ _
  have hK_AB : A + B ≤ K := le_max_right _ _
  refine ⟨K, ?_⟩
  intro x
  have htarget_nonneg : 0 ≤ K * ‖stationaryJet U x‖ :=
    mul_nonneg hK_nonneg (norm_nonneg _)
  rw [pi_norm_le_iff_of_nonneg htarget_nonneg]
  intro i
  fin_cases i
  · have hD_comp :
        |deriv U x| ≤ ‖stationaryJet U x‖ := by
      simpa [stationaryJet, Real.norm_eq_abs] using
        (norm_le_pi_norm (stationaryJet U x) (1 : Fin 2))
    have hscale :
        ‖stationaryJet U x‖ ≤ K * ‖stationaryJet U x‖ := by
      calc
        ‖stationaryJet U x‖ = 1 * ‖stationaryJet U x‖ := by ring
        _ ≤ K * ‖stationaryJet U x‖ :=
          mul_le_mul_of_nonneg_right hK_one (norm_nonneg _)
    simpa [stationaryJetDeriv, Real.norm_eq_abs] using
      le_trans hD_comp hscale
  · have hD_comp :
        |deriv U x| ≤ ‖stationaryJet U x‖ := by
      simpa [stationaryJet, Real.norm_eq_abs] using
        (norm_le_pi_norm (stationaryJet U x) (1 : Fin 2))
    have hU_comp :
        |U x| ≤ ‖stationaryJet U x‖ := by
      simpa [stationaryJet, Real.norm_eq_abs] using
        (norm_le_pi_norm (stationaryJet U x) (0 : Fin 2))
    have hlin :
        A * |deriv U x| + B * |U x| ≤
          (A + B) * ‖stationaryJet U x‖ := by
      nlinarith [mul_le_mul_of_nonneg_left hD_comp hA,
        mul_le_mul_of_nonneg_left hU_comp hB]
    have hscale :
        (A + B) * ‖stationaryJet U x‖ ≤
          K * ‖stationaryJet U x‖ :=
      mul_le_mul_of_nonneg_right hK_AB (norm_nonneg _)
    have hdd :
        |deriv (deriv U) x| ≤ K * ‖stationaryJet U x‖ :=
      le_trans (hsecond x) (le_trans hlin hscale)
    simpa [stationaryJetDeriv, Real.norm_eq_abs] using hdd
 theorem reflected_second_deriv_abs_le
    {U : ℝ → ℝ} {A B : ℝ}
    (hUd_diff : Differentiable ℝ (deriv U))
    (hsecond : ∀ x,
      |deriv (deriv U) x| ≤ A * |deriv U x| + B * |U x|) :
    ∀ x,
      |deriv (deriv (fun t => U (-t))) x| ≤
        A * |deriv (fun t => U (-t)) x| + B * |(fun t => U (-t)) x| := by
  let Urev : ℝ → ℝ := fun t => U (-t)
  have hneg_diff : Differentiable ℝ (fun t : ℝ => -t) := differentiable_id.neg
  have hUrev_deriv_eq :
      deriv Urev = fun t => -deriv U (-t) := by
    funext t
    simpa [Urev] using deriv_comp_neg (f := U) (x := t)
  have hUrev_deriv2_eq :
      deriv (deriv Urev) = fun t => deriv (deriv U) (-t) := by
    funext t
    have hbase :
        deriv (fun s => deriv U (-s)) t = -deriv (deriv U) (-t) := by
      simpa using deriv_comp_neg (f := deriv U) (x := t)
    rw [hUrev_deriv_eq]
    have hbase_at : HasDerivAt (fun s => deriv U (-s))
        (-deriv (deriv U) (-t)) t := by
      have hsimpa := ((hUd_diff (-t)).hasDerivAt.comp t
        ((hasDerivAt_id t).neg))
      simp only [mul_neg, mul_one] at hsimpa ⊢; exact hsimpa
    have hneg_at : HasDerivAt (fun s => -deriv U (-s))
        (deriv (deriv U) (-t)) t := by
      convert hbase_at.neg using 1 <;> (try rfl)
      ring
    exact hneg_at.deriv
  intro x
  rw [hUrev_deriv2_eq, hUrev_deriv_eq]
  simpa [Urev, abs_neg] using hsecond (-x)
/-- A global linear bound for the second derivative supplies the profile-wise
Grönwall zero-Cauchy data.  This is the reusable scalar ODE core behind both
strict positivity of `U` and, below, strict positivity of `1 - U`. -/
theorem stationaryLinearGronwallProfileData_of_second_deriv_abs_le
    {U : ℝ → ℝ} {A B : ℝ}
    (hUd_diff : Differentiable ℝ (deriv U))
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hsecond : ∀ x,
      |deriv (deriv U) x| ≤ A * |deriv U x| + B * |U x|) :
    StationaryLinearGronwallProfileData U := by
  obtain ⟨K, hK⟩ :=
    stationaryJet_bound_of_second_deriv_abs_le
      (U := U) hA hB hsecond
  have hsecond_rev :
      ∀ x,
        |deriv (deriv (fun t => U (-t))) x| ≤
          A * |deriv (fun t => U (-t)) x| +
            B * |(fun t => U (-t)) x| :=
    reflected_second_deriv_abs_le hUd_diff hsecond
  obtain ⟨Krev, hKrev⟩ :=
    stationaryJet_bound_of_second_deriv_abs_le
      (U := fun t => U (-t)) hA hB hsecond_rev
  intro x₀ _hx₀ _hDx₀
  constructor
  · intro y _hy
    exact ⟨K, fun x _hx => hK x⟩
  · intro y _hy
    exact ⟨Krev, fun x _hx => hKrev x⟩
/-- Build the real-exponent linear Grönwall payload for one stationary trapped
profile. -/
theorem stationaryLinearGronwallProfileData_of_trap
    {p : CMParams} {c κ M : ℝ} {U : ℝ → ℝ}
    (hM : 0 < M)
    (hU : InMonotoneWaveTrapSet κ M U)
    (hstat : ∀ x, frozenWaveOperator p c U U x = 0)
    (hU_diff : Differentiable ℝ U)
    (hUd_diff : Differentiable ℝ (deriv U)) :
    StationaryLinearGronwallProfileData U := by
  intro x₀ _hx₀ _hDx₀
  let A : ℝ := |c| + |p.χ| * |p.m| * M ^ (p.m - 1) * M ^ p.γ
  let B : ℝ := |p.χ| * M ^ (p.m - 1) * (M ^ p.γ + M ^ p.γ) +
    (1 + M ^ p.α)
  have hA_nonneg : 0 ≤ A := by
    dsimp [A]
    positivity
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    positivity
  have hsecond : ∀ x,
      |deriv (deriv U) x| ≤ A * |deriv U x| + B * |U x| := by
    intro x
    simpa [A, B] using
      stationary_second_deriv_abs_le_of_trap
        (p := p) (c := c) (κ := κ) (M := M) (U := U)
        hM hU hstat hU_diff x
  obtain ⟨K, hK⟩ :=
    stationaryJet_bound_of_second_deriv_abs_le
      (U := U) hA_nonneg hB_nonneg hsecond
  have hsecond_rev :
      ∀ x,
        |deriv (deriv (fun t => U (-t))) x| ≤
          A * |deriv (fun t => U (-t)) x| +
            B * |(fun t => U (-t)) x| :=
    reflected_second_deriv_abs_le hUd_diff hsecond
  obtain ⟨Krev, hKrev⟩ :=
    stationaryJet_bound_of_second_deriv_abs_le
      (U := fun t => U (-t)) hA_nonneg hB_nonneg hsecond_rev
  constructor
  · intro y _hy
    exact ⟨K, fun x _hx => hK x⟩
  · intro y _hy
    exact ⟨Krev, fun x _hx => hKrev x⟩
/-- Strict positivity for one nontrivial stationary profile, with its `C²`
regularity supplied by the construction. -/
theorem stationaryProfile_strictlyPositive_of_trap_regularity
    {p : CMParams} {c κ M : ℝ} {U : ℝ → ℝ}
    (hM : 0 < M)
    (hU : InMonotoneWaveTrapSet κ M U)
    (hstat : ∀ x, frozenWaveOperator p c U U x = 0)
    (hU_diff : Differentiable ℝ U)
    (hUd_diff : Differentiable ℝ (deriv U))
    (hnontriv : ProfileNontrivial U) :
    ∀ x, 0 < U x :=
  stationaryProfile_strictlyPositive_of_linearGronwall
    hU.nonneg hU_diff hUd_diff
      (stationaryLinearGronwallProfileData_of_trap
        hM hU hstat hU_diff hUd_diff)
    hnontriv
/-- A monotone-wave-trap profile has a finite left limit.

This is the monotone-convergence part of the route to the left endpoint:
antitonicity gives the `atBot` limit as the supremum of the range, while the
trap bounds place the limit in `[0, M]`. -/
theorem monotoneTrap_left_limit_exists {κ M : ℝ} {U : ℝ → ℝ}
    (hU : InMonotoneWaveTrapSet κ M U) :
    ∃ L : ℝ, Tendsto U atBot (𝓝 L) ∧ 0 ≤ L ∧ L ≤ M := by
  let L : ℝ := sSup (Set.range U)
  have hbdd : BddAbove (Set.range U) := by
    refine ⟨M, ?_⟩
    rintro y ⟨x, rfl⟩
    exact hU.le_M x
  have hlim : Tendsto U atBot (𝓝 L) := by
    have hsimpa := tendsto_atBot_ciSup hU.antitone hbdd
    simp only [L] at hsimpa ⊢; exact hsimpa
  have hL0 : 0 ≤ L := by
    have hU0_le : U 0 ≤ L := by
      simpa [L] using le_csSup hbdd (Set.mem_range_self (0 : ℝ))
    exact le_trans (hU.nonneg 0) hU0_le
  have hLM : L ≤ M := by
    have hne : (Set.range U).Nonempty := Set.range_nonempty U
    simpa [L] using csSup_le hne (by
      rintro y ⟨x, rfl⟩
      exact hU.le_M x)
  exact ⟨L, hlim, hL0, hLM⟩
/-- A genuine left lower pin makes a finite left limit strictly positive. -/
theorem StrictlyPositiveAtLeft.limit_pos {U : ℝ → ℝ} {L : ℝ}
    (hleft : StrictlyPositiveAtLeft U) (hlim : Tendsto U atBot (𝓝 L)) :
    0 < L := by
  rcases hleft with ⟨δ, hδ, hδle⟩
  exact lt_of_lt_of_le hδ (ge_of_tendsto hlim hδle)
/-- Positive roots of the logistic reaction `s ↦ s * (1 - s ^ a)` equal `1`. -/
theorem reactionFun_root_eq_one_of_pos {a L : ℝ}
    (ha : 0 < a) (hL : 0 < L) (hroot : reactionFun a L = 0) :
    L = 1 := by
  have hfactor : 1 - L ^ a = 0 := by
    unfold reactionFun at hroot
    rcases mul_eq_zero.mp hroot with hLzero | hfac
    · exact False.elim ((ne_of_gt hL) hLzero)
    · exact hfac
  have hpow : L ^ a = 1 := by linarith
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow_lt : L ^ a < 1 := by
      rw [← Real.one_rpow a]
      exact Real.rpow_lt_rpow hL.le hlt ha
    linarith
  · have hpow_gt : 1 < L ^ a := by
      rw [← Real.one_rpow a]
      exact Real.rpow_lt_rpow zero_le_one hgt ha
    linarith
/-- Route-b pin step: a left limit that is a positive reaction root is `1`. -/
theorem tendsto_atBot_one_of_reaction_root_pin
    {a L : ℝ} {U : ℝ → ℝ}
    (ha : 0 < a) (hlim : Tendsto U atBot (𝓝 L))
    (hL : 0 < L) (hroot : reactionFun a L = 0) :
    Tendsto U atBot (𝓝 1) := by
  have hLone : L = 1 := reactionFun_root_eq_one_of_pos ha hL hroot
  simpa [hLone] using hlim
/-- A lower pin that is positive at one point gives a strictly positive left
tail.  Monotonicity transports the positive value at `x₀` to every `x ≤ x₀`. -/
theorem InMonotoneWaveTrapSet.strictlyPositiveAtLeft_of_lower_pin_at
    {κ M : ℝ} {φ U : ℝ → ℝ} (hU : InMonotoneWaveTrapSet κ M U)
    (hlower : ∀ x, φ x ≤ U x) {x₀ : ℝ} (hφpos : 0 < φ x₀) :
    StrictlyPositiveAtLeft U := by
  refine ⟨φ x₀, hφpos, ?_⟩
  refine eventually_atBot.2 ⟨x₀, ?_⟩
  intro x hx
  exact le_trans (hlower x₀) (hU.antitone hx)
/-- Single-profile route (b) with an explicit lower pin `φ ≤ U`, assuming the
pin is positive at one point. -/
theorem InMonotoneWaveTrapSet.tendsto_atBot_one_of_limit_root_and_lower_pin_at
    {κ M : ℝ} {φ U : ℝ → ℝ} (p : CMParams)
    (hU : InMonotoneWaveTrapSet κ M U)
    (hlower : ∀ x, φ x ≤ U x) {x₀ : ℝ} (hφpos : 0 < φ x₀)
    (hroot : ∀ L : ℝ, Tendsto U atBot (𝓝 L) → reactionFun p.α L = 0) :
    Tendsto U atBot (𝓝 1) := by
  rcases monotoneTrap_left_limit_exists hU with ⟨L, hlim, _hL0, _hLM⟩
  have hα : 0 < p.α := lt_of_lt_of_le zero_lt_one p.hα
  have hleft : StrictlyPositiveAtLeft U :=
    hU.strictlyPositiveAtLeft_of_lower_pin_at hlower hφpos
  have hL : 0 < L := hleft.limit_pos hlim
  exact tendsto_atBot_one_of_reaction_root_pin hα hlim hL (hroot L hlim)
/-- Stationary-limit root step under the explicit flatness hypotheses at
`-∞`.  This isolates the analytic input still needed to derive `hroot` from
the stationary equation. -/
theorem reactionFun_root_of_stationary_flat_limit
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ} {L : ℝ}
    (hlim : Tendsto U atBot (𝓝 L))
    (hD2 : Tendsto (fun x => iteratedDeriv 2 U x) atBot (𝓝 0))
    (hD1 : Tendsto (fun x => deriv U x) atBot (𝓝 0))
    (hFlux : Tendsto
      (fun x => deriv
        (fun y => (U y) ^ p.m * deriv (frozenElliptic p U) y) x)
      atBot (𝓝 0))
    (hstat : ∀ x, frozenWaveOperator p c U U x = 0) :
    reactionFun p.α L = 0 := by
  have hα_nonneg : 0 ≤ p.α := le_trans zero_le_one p.hα
  have hpow :
      Tendsto (fun x => (U x) ^ p.α) atBot (𝓝 (L ^ p.α)) :=
    hlim.rpow_const (Or.inr hα_nonneg)
  have hreact :
      Tendsto (fun x => reactionFun p.α (U x)) atBot
        (𝓝 (reactionFun p.α L)) := by
    unfold reactionFun
    exact hlim.mul (tendsto_const_nhds.sub hpow)
  have hsum :
      Tendsto
        (fun x =>
          iteratedDeriv 2 U x + c * deriv U x -
            p.χ *
              deriv
                (fun y => (U y) ^ p.m * deriv (frozenElliptic p U) y) x +
            reactionFun p.α (U x))
        atBot (𝓝 (reactionFun p.α L)) := by
    have hsimpa := (((hD2.add (hD1.const_mul c)).add (hFlux.const_mul (-p.χ))).add hreact)
    simp only [neg_mul, mul_zero, add_zero, zero_add] at hsimpa ⊢; exact hsimpa
  have hop :
      Tendsto (fun x => frozenWaveOperator p c U U x) atBot
        (𝓝 (reactionFun p.α L)) := by
    simpa [frozenWaveOperator, reactionFun, sub_eq_add_neg, mul_assoc] using hsum
  have hzero : Tendsto (fun x => frozenWaveOperator p c U U x) atBot (𝓝 0) := by
    simp [hstat]
  exact tendsto_nhds_unique hop hzero
/-- Equilibrium step at the left endpoint: passing the stationary frozen
equation to an `atBot` profile limit leaves exactly the logistic reaction root. -/
theorem reactionFun_root_of_stationary_equation_atBot_limit
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ} {L : ℝ}
    (hlim : Tendsto U atBot (𝓝 L))
    (hstat : ∀ x, frozenWaveOperator p c U U x = 0)
    (hflat : FrozenStationaryFlatAtLeft p U) :
    reactionFun p.α L = 0 := by
  exact reactionFun_root_of_stationary_flat_limit hlim
    hflat.1 hflat.2.1 hflat.2.2 hstat
/-- Single-profile route (b) with an explicit lower pin and the stationary-flat
reaction-root step. -/
theorem InMonotoneWaveTrapSet.tendsto_atBot_one_of_stationary_flat_and_lower_pin_at
    {κ M : ℝ} {p : CMParams} {c : ℝ} {φ U : ℝ → ℝ}
    (hU : InMonotoneWaveTrapSet κ M U)
    (hlower : ∀ x, φ x ≤ U x) {x₀ : ℝ} (hφpos : 0 < φ x₀)
    (hflat : FrozenStationaryFlatAtLeft p U)
    (hstat : ∀ x, frozenWaveOperator p c U U x = 0) :
    Tendsto U atBot (𝓝 1) := by
  refine InMonotoneWaveTrapSet.tendsto_atBot_one_of_limit_root_and_lower_pin_at
    p hU hlower hφpos ?_
  intro L hlim
  exact reactionFun_root_of_stationary_equation_atBot_limit hlim hstat hflat
/-- The raw lower barrier supplies the explicit positive lower pin at
`lowerBarrierXPlus`, and monotonicity transports it to the whole left tail. -/
theorem InMonotoneWaveTrapSet.tendsto_atBot_one_of_stationary_flat_and_lowerBarrierRaw_pin
    {κ κtilde D M : ℝ} {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (hκ : 0 < κ) (hgap : 0 < κtilde - κ) (hD : 0 < D)
    (hU : InMonotoneWaveTrapSet κ M U)
    (hlower : ∀ x, lowerBarrierRaw κ κtilde D x ≤ U x)
    (hflat : FrozenStationaryFlatAtLeft p U)
    (hstat : ∀ x, frozenWaveOperator p c U U x = 0) :
    Tendsto U atBot (𝓝 1) := by
  exact InMonotoneWaveTrapSet.tendsto_atBot_one_of_stationary_flat_and_lower_pin_at
    (p := p) (c := c) (hU := hU)
    (φ := lowerBarrierRaw κ κtilde D) hlower
    (x₀ := lowerBarrierXPlus κ κtilde D)
    (lowerBarrierRaw_pos_at_xplus hκ hgap hD) hflat hstat
end Chemotaxis.Paper1
end

section
open Chemotaxis.Paper1
open Filter Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- **Strict upper bound at every `x ≠ 0`, unconditionally from the trap**
(`M = 1`).  For `x < 0` the envelope's max is the exponential branch `> 1`; for
`x > 0` the trap's own exponential branch is itself `< 1`. -/
theorem trap_lt_max_of_ne_zero {c : ℝ} {U : ℝ → ℝ}
    (hκ : 0 < kappa c) (hU : InMonotoneWaveTrapSet (kappa c) 1 U)
    {x : ℝ} (hx : x ≠ 0) :
    U x < max 1 (Real.exp (-(kappa c) * x)) := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · -- x < 0 : exp(-κx) > 1, trap gives U x ≤ 1 < exp(-κx).
    have harg : 0 < -(kappa c) * x := by
      have : 0 < (kappa c) * (-x) := mul_pos hκ (by linarith)
      nlinarith
    have hexp_gt : (1 : ℝ) < Real.exp (-(kappa c) * x) :=
      Real.one_lt_exp_iff.mpr harg
    have hUle : U x ≤ 1 := hU.le_one_of_M_le_one le_rfl x
    calc U x ≤ 1 := hUle
      _ < Real.exp (-(kappa c) * x) := hexp_gt
      _ ≤ max 1 (Real.exp (-(kappa c) * x)) := le_max_right _ _
  · -- x > 0 : max = 1, and U x ≤ exp(-κx) < 1.
    have harg : -(kappa c) * x < 0 := by
      have : 0 < (kappa c) * x := mul_pos hκ hpos
      nlinarith
    have hexp_lt : Real.exp (-(kappa c) * x) < 1 := Real.exp_lt_one_iff.mpr harg
    have hUexp : U x ≤ Real.exp (-(kappa c) * x) := hU.le_exp x
    calc U x ≤ Real.exp (-(kappa c) * x) := hUexp
      _ < 1 := hexp_lt
      _ ≤ max 1 (Real.exp (-(kappa c) * x)) := le_max_left _ _
/-- **At `x = 0` the envelope's max is `1`.**  Pure arithmetic
(`exp 0 = 1`, `max 1 1 = 1`). -/
theorem max_one_exp_at_zero (c : ℝ) :
    max 1 (Real.exp (-(kappa c) * (0 : ℝ))) = 1 := by
  simp
/-- **Full structural reduction of the strict upper bound to the single scalar
`U 0 < 1`.**  Positivity is supplied (it comes from the lower pin / the
`FrozenStationaryWaveProfile.U_pos`); strictness at every `x ≠ 0` is
holds from the trap; strictness at `x = 0` is exactly `hSMP`. -/
theorem ShenUpperBoundNegative_of_strictAtZero {c : ℝ} {U : ℝ → ℝ}
    (hκ : 0 < kappa c) (hU : InMonotoneWaveTrapSet (kappa c) 1 U)
    (hpos : ∀ x, 0 < U x) (hSMP : U 0 < 1) :
    ShenUpperBoundNegative c U := by
  intro x
  refine ⟨hpos x, ?_⟩
  rcases eq_or_ne x 0 with hx0 | hx0
  · subst hx0
    rw [max_one_exp_at_zero]
    exact hSMP
  · exact trap_lt_max_of_ne_zero hκ hU hx0
/-- Pure Route-A squeeze from a raw lower-barrier pin.

This is the form that matches the lower-pinned Lemma 4.2 / Route-A producers:
the fixed point is pinned above `lowerBarrierRaw κ κtilde D`.  Since the raw
barrier has coefficient one at the leading exponent, no stationarity input is
needed for the right-tail ratio. -/
theorem HasWaveRightTailAsymptotic_of_lowerPinnedRawMonotoneTrap
    {c κtilde D M κ₁ : ℝ} {U : ℝ → ℝ}
    (hD : 0 ≤ D)
    (hU : InLowerPinnedMonotoneTrap (kappa c) M
      (lowerBarrierRaw (kappa c) κtilde D) U)
    (_hκ₁lo : kappa c < κ₁) (hκ₁hi : κ₁ < κtilde) :
    HasWaveRightTailAsymptotic c κ₁ U := by
  unfold HasWaveRightTailAsymptotic
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hdecay :
      Tendsto (fun x : ℝ => D * Real.exp ((κ₁ - κtilde) * x))
        atTop (𝓝 0) := by
    have hpos : 0 < κtilde - κ₁ := sub_pos.mpr hκ₁hi
    have hbase0 := expDecay_tendsto_atTop (κ := κtilde - κ₁) hpos
    have hbase :
        Tendsto (fun x : ℝ => Real.exp ((κ₁ - κtilde) * x))
          atTop (𝓝 0) := by
      convert hbase0 using 1
      ext x
      simp [expDecay]
      ring_nf
    simpa [mul_zero] using hbase.const_mul D
  refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_ hdecay
  refine Eventually.of_forall fun x => ?_
  have he_pos : 0 < Real.exp (-(kappa c) * x) := Real.exp_pos _
  have hupper : U x ≤ Real.exp (-(kappa c) * x) :=
    hU.bare.le_exp x
  have hlower : lowerBarrierRaw (kappa c) κtilde D x ≤ U x :=
    hU.lower x
  set e : ℝ := Real.exp (-(kappa c) * x)
  set q : ℝ := D * Real.exp (-(κtilde - kappa c) * x)
  have heq_raw : lowerBarrierRaw (kappa c) κtilde D x = e * (1 - q) := by
    simpa [e, q] using lowerBarrierRaw_eq_exp_mul (kappa c) κtilde D x
  have hq_nonneg : 0 ≤ q :=
    mul_nonneg hD (Real.exp_pos _).le
  have hratio_upper : U x / e - 1 ≤ 0 := by
    have hdiv : U x / e ≤ 1 :=
      (div_le_one he_pos).2 (by simpa [e] using hupper)
    linarith
  have hratio_lower : -q ≤ U x / e - 1 := by
    have hle : e * (1 - q) ≤ U x := by
      simpa [heq_raw] using hlower
    have hle' : (1 - q) * e ≤ U x := by
      simpa [mul_comm] using hle
    have hdiv : 1 - q ≤ U x / e := (le_div_iff₀ he_pos).2 hle'
    linarith
  have hratio_abs : |U x / e - 1| ≤ q := by
    rw [abs_of_nonpos hratio_upper]
    linarith
  have hF_abs :
      ‖Real.exp ((κ₁ - kappa c) * x) *
          (U x / Real.exp (-(kappa c) * x) - 1)‖ ≤
        D * Real.exp ((κ₁ - κtilde) * x) := by
    rw [Real.norm_eq_abs, abs_mul]
    have hexp_nonneg : 0 ≤ Real.exp ((κ₁ - kappa c) * x) :=
      (Real.exp_pos _).le
    rw [abs_of_nonneg hexp_nonneg]
    have hmul := mul_le_mul_of_nonneg_left hratio_abs hexp_nonneg
    calc
      Real.exp ((κ₁ - kappa c) * x) *
          |U x / Real.exp (-(kappa c) * x) - 1|
          = Real.exp ((κ₁ - kappa c) * x) * |U x / e - 1| := by
            simp [e]
      _ ≤ Real.exp ((κ₁ - kappa c) * x) * q := by
        simpa using hmul
      _ = D * (Real.exp ((κ₁ - kappa c) * x) *
            Real.exp (-(κtilde - kappa c) * x)) := by
        simp [q]
        ring
      _ = D * Real.exp ((κ₁ - κtilde) * x) := by
        rw [← Real.exp_add]
        congr 1
        ring_nf
  simpa [e] using hF_abs
/-- Pure Route-A squeeze: a lower-pinned plateau with exponent `κtilde`, plus
the inherited upper trap bound at exponent `kappa c`, gives the sharp right-tail
asymptotic for every `κ₁ < κtilde`.

No stationary equation is used; the coefficient-one normalization comes from
`lowerBarrierRaw_eq_exp_mul` on the far-right raw branch. -/
theorem HasWaveRightTailAsymptotic_of_lowerPinnedWaveTrap
    {c κtilde D M κ₁ : ℝ} {U : ℝ → ℝ}
    (hD : 0 ≤ D)
    (hU : InWaveTrapSet (kappa c) M U)
    (hpin : ∀ x, lowerBarrierPlateau (kappa c) κtilde D x ≤ U x)
    (_hκ₁lo : kappa c < κ₁) (hκ₁hi : κ₁ < κtilde) :
    HasWaveRightTailAsymptotic c κ₁ U := by
  unfold HasWaveRightTailAsymptotic
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hdecay :
      Tendsto (fun x : ℝ => D * Real.exp ((κ₁ - κtilde) * x))
        atTop (𝓝 0) := by
    have hpos : 0 < κtilde - κ₁ := sub_pos.mpr hκ₁hi
    have hbase0 := expDecay_tendsto_atTop (κ := κtilde - κ₁) hpos
    have hbase :
        Tendsto (fun x : ℝ => Real.exp ((κ₁ - κtilde) * x))
          atTop (𝓝 0) := by
      convert hbase0 using 1
      ext x
      simp [expDecay]
      ring_nf
    simpa [mul_zero] using hbase.const_mul D
  refine squeeze_zero' (Eventually.of_forall fun x => norm_nonneg _) ?_ hdecay
  refine eventually_atTop.2 ⟨lowerBarrierXPlus (kappa c) κtilde D + 1, ?_⟩
  intro x hx
  have hxlt : lowerBarrierXPlus (kappa c) κtilde D < x := by linarith
  have he_pos : 0 < Real.exp (-(kappa c) * x) := Real.exp_pos _
  have hupper : U x ≤ Real.exp (-(kappa c) * x) :=
    hU.le_exp x
  have hlower : lowerBarrierRaw (kappa c) κtilde D x ≤ U x := by
    have hplateau := hpin x
    rw [lowerBarrierPlateau_eq_raw_of_xplus_lt hxlt] at hplateau
    exact hplateau
  set e : ℝ := Real.exp (-(kappa c) * x)
  set q : ℝ := D * Real.exp (-(κtilde - kappa c) * x)
  have heq_raw : lowerBarrierRaw (kappa c) κtilde D x = e * (1 - q) := by
    simpa [e, q] using lowerBarrierRaw_eq_exp_mul (kappa c) κtilde D x
  have hq_nonneg : 0 ≤ q :=
    mul_nonneg hD (Real.exp_pos _).le
  have hratio_upper : U x / e - 1 ≤ 0 := by
    have hdiv : U x / e ≤ 1 :=
      (div_le_one he_pos).2 (by simpa [e] using hupper)
    linarith
  have hratio_lower : -q ≤ U x / e - 1 := by
    have hle : e * (1 - q) ≤ U x := by
      simpa [heq_raw] using hlower
    have hle' : (1 - q) * e ≤ U x := by
      simpa [mul_comm] using hle
    have hdiv : 1 - q ≤ U x / e := (le_div_iff₀ he_pos).2 hle'
    linarith
  have hratio_abs : |U x / e - 1| ≤ q := by
    rw [abs_of_nonpos hratio_upper]
    linarith
  have hF_abs :
      ‖Real.exp ((κ₁ - kappa c) * x) *
          (U x / Real.exp (-(kappa c) * x) - 1)‖ ≤
        D * Real.exp ((κ₁ - κtilde) * x) := by
    rw [Real.norm_eq_abs, abs_mul]
    have hexp_nonneg : 0 ≤ Real.exp ((κ₁ - kappa c) * x) :=
      (Real.exp_pos _).le
    rw [abs_of_nonneg hexp_nonneg]
    have hmul := mul_le_mul_of_nonneg_left hratio_abs hexp_nonneg
    calc
      Real.exp ((κ₁ - kappa c) * x) *
          |U x / Real.exp (-(kappa c) * x) - 1|
          = Real.exp ((κ₁ - kappa c) * x) * |U x / e - 1| := by
            simp [e]
      _ ≤ Real.exp ((κ₁ - kappa c) * x) * q := by
        simpa using hmul
      _ = D * (Real.exp ((κ₁ - kappa c) * x) *
            Real.exp (-(κtilde - kappa c) * x)) := by
        simp [q]
        ring
      _ = D * Real.exp ((κ₁ - κtilde) * x) := by
        rw [← Real.exp_add]
        congr 1
        ring_nf
  simpa [e] using hF_abs
/-- The lower-pinned tail squeeze for the nonmonotone positive Schauder trap. -/
theorem lowerPinnedWaveTrap_tail_family_for_branch
    {p : CMParams} {c κtilde D M : ℝ} {U : ℝ → ℝ}
    (hD : 0 ≤ D)
    (hcover :
      min ((1 + p.α) * kappa c) (min (p.m * kappa c + 1 / 2) 1) ≤ κtilde)
    (hU : InWaveTrapSet (kappa c) M U)
    (hlower : ∀ x, lowerBarrierPlateau (kappa c) κtilde D x ≤ U x) :
    ∀ κ₁, kappa c < κ₁ →
      κ₁ < min ((1 + p.α) * kappa c)
        (min (p.m * kappa c + 1 / 2) 1) →
      HasWaveRightTailAsymptotic c κ₁ U := by
  intro κ₁ hκ₁lo hκ₁hi
  exact HasWaveRightTailAsymptotic_of_lowerPinnedWaveTrap
    (c := c) (κtilde := κtilde) (D := D) (M := M)
    (κ₁ := κ₁) (U := U) hD hU hlower hκ₁lo
    (lt_of_lt_of_le hκ₁hi hcover)
/-- Raw lower-pinned squeeze discharges the whole current branch tail interval
once the raw lower-barrier exponent covers that interval. -/
theorem lowerPinnedRawMonotoneTrap_tail_family_for_branch
    {p : CMParams} {c κtilde D M : ℝ} {U : ℝ → ℝ}
    (hD : 0 ≤ D)
    (hcover :
      min ((1 + p.α) * kappa c) (min (p.m * kappa c + 1 / 2) 1) ≤ κtilde)
    (hU : InLowerPinnedMonotoneTrap (kappa c) M
      (lowerBarrierRaw (kappa c) κtilde D) U) :
    ∀ κ₁, kappa c < κ₁ →
      κ₁ < min ((1 + p.α) * kappa c)
        (min (p.m * kappa c + 1 / 2) 1) →
      HasWaveRightTailAsymptotic c κ₁ U := by
  intro κ₁ hκ₁lo hκ₁hi
  exact HasWaveRightTailAsymptotic_of_lowerPinnedRawMonotoneTrap
    (c := c) (κtilde := κtilde) (D := D) (M := M)
    (κ₁ := κ₁) (U := U) hD hU hκ₁lo (lt_of_lt_of_le hκ₁hi hcover)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- **Loc-unif upgrade of the pointwise Helly limit (FULLY BUILT).**
Given a subsequence `gs ∘ subseq` converging pointwise to `g`, with the shared
uniform Lipschitz bound `Λ` on the iterates and on `g`, the committed
finite-grid lemma `locallyUniform_of_pointwise_of_equiLipschitz` upgrades the
convergence to local-uniform. -/
theorem locallyUniform_of_helly_pointwise
    {gs : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {subseq : ℕ → ℕ} {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hpt : ∀ x, Tendsto (fun n => gs (subseq n) x) atTop (𝓝 (g x)))
    (hgsL : ∀ k, ∀ x y, |gs k x - gs k y| ≤ Λ * |x - y|)
    (hgL : ∀ x y, |g x - g y| ≤ Λ * |x - y|) :
    LocallyUniformConverges (fun n => gs (subseq n)) g :=
  locallyUniform_of_pointwise_of_equiLipschitz hΛ hpt
    (fun n => hgsL (subseq n)) hgL
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
namespace Chemotaxis.Paper1
noncomputable section
/-- Strict comparison with the canonical `MChi` upper barrier implies the
paper-facing positive upper-bound statement.

This is pure normalization: `ShenUpperBoundPositive` stores the constant bound
as `(1 / (1 - p.χ)) ^ (1 / p.α)`, while the construction route naturally uses
`MChi p`. -/
theorem ShenUpperBoundPositive.of_pos_strict_upperBarrier_MChi
    {p : CMParams} {c : ℝ} {U : ℝ → ℝ}
    (hχ_nonneg : 0 ≤ p.χ) (hχ_lt : p.χ < 1)
    (hpos : ∀ x, 0 < U x)
    (hstrict : ∀ x, U x < upperBarrier (kappa c) (MChi p) x) :
    ShenUpperBoundPositive p c U := by
  intro x
  refine ⟨hpos x, ?_⟩
  rw [← MChi_eq_rpow_of_chi_nonneg_lt_one p hχ_nonneg hχ_lt]
  simpa [upperBarrier] using hstrict x
/-- The positive branch cap is strictly above the leading exponent `kappa c`
for every speed `c > 2`.

This is the scalar fact that lets the lower-barrier exponent be chosen exactly
at the branch cap. -/
theorem kappa_lt_positiveBranchTailCap
    (p : CMParams) {c : ℝ} (hc : 2 < c) :
    kappa c < positiveBranchTailCap p c := by
  have hκpos : 0 < kappa c := kappa_pos_of_two_lt hc
  have hκlt1 : kappa c < 1 := kappa_lt_one_of_two_lt hc
  have hαpos : 0 < p.α := lt_of_lt_of_le zero_lt_one p.hα
  have hcoeff : (1 : ℝ) < 1 + p.α := by linarith
  have hleft : kappa c < (1 + p.α) * kappa c := by
    calc
      kappa c = (1 : ℝ) * kappa c := by ring
      _ < (1 + p.α) * kappa c :=
        mul_lt_mul_of_pos_right hcoeff hκpos
  have hmk : kappa c ≤ p.m * kappa c := by
    calc
      kappa c = (1 : ℝ) * kappa c := by ring
      _ ≤ p.m * kappa c :=
        mul_le_mul_of_nonneg_right p.hm hκpos.le
  have hmid : kappa c < p.m * kappa c + 1 / 2 := by linarith
  simpa [positiveBranchTailCap] using lt_min hleft (lt_min hmid hκlt1)
end
end Chemotaxis.Paper1
end

section
open Filter Topology Set
namespace Chemotaxis.Paper1
/-- **Helly pointwise selection — PROVED.**
Discharges the carried `HellyPointwiseSelection Λ` hypothesis.  From any
uniformly `Λ`-Lipschitz, uniformly `Λ`-bounded sequence `gs`, a `StrictMono`
subsequence converges *pointwise at every real `x`* to a limit `g` inheriting the
Lipschitz bound `Λ`. -/
theorem helly_pointwise_selection (Λ : ℝ) : HellyPointwiseSelection Λ := by
  intro gs hLip hB
  -- diagonal subsequence converging at every rational
  obtain ⟨φ, hφ, f₀, hrat⟩ := helly_rational_diagonal gs hB
  -- a nonnegative Lipschitz constant is needed for the squeeze
  have hΛ0 : 0 ≤ Λ := le_trans (abs_nonneg _) (hB 0 0)
  -- STEP 1: the subsequence is `CauchySeq` at every real `x`
  have hcauchy : ∀ x : ℝ, CauchySeq (fun n => gs (φ n) x) := by
    intro x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    -- pick a rational `q` close to `x`: `|x - q| < ε / (4Λ + 4)`
    set δ : ℝ := ε / (4 * Λ + 4) with hδ
    have hden : (0 : ℝ) < 4 * Λ + 4 := by linarith
    have hδpos : 0 < δ := by positivity
    obtain ⟨q, hq⟩ := exists_rat_near x hδpos
    -- the rational sequence is itself Cauchy (it converges)
    have hqCauchy : CauchySeq (fun n => gs (φ n) (q : ℝ)) :=
      (hrat q).cauchySeq
    rw [Metric.cauchySeq_iff] at hqCauchy
    obtain ⟨N, hN⟩ := hqCauchy (ε / 3) (by linarith)
    refine ⟨N, ?_⟩
    intro m hm n hn
    -- the three-term Lipschitz squeeze
    have hxm : |gs (φ m) x - gs (φ m) (q : ℝ)| ≤ Λ * |x - q| := hLip (φ m) x q
    have hxn : |gs (φ n) x - gs (φ n) (q : ℝ)| ≤ Λ * |x - q| := hLip (φ n) x q
    have hmid : dist (gs (φ m) (q : ℝ)) (gs (φ n) (q : ℝ)) < ε / 3 := hN m hm n hn
    rw [Real.dist_eq] at hmid ⊢
    -- bound `Λ * |x - q|` by `ε / 4`
    have hLqbound : Λ * |x - q| ≤ ε / 4 := by
      have hqlt : |x - (q : ℝ)| < δ := hq
      have : Λ * |x - (q : ℝ)| ≤ Λ * δ := by
        apply mul_le_mul_of_nonneg_left (le_of_lt hqlt) hΛ0
      have hδeq : δ * (4 * Λ + 4) = ε := by
        rw [hδ]; field_simp
      have hΛδ : Λ * δ ≤ ε / 4 := by
        have hδ0 : 0 ≤ δ := hδpos.le
        nlinarith [hδeq, hδ0, hΛ0]
      linarith
    -- triangle inequality
    have htri : |gs (φ m) x - gs (φ n) x|
        ≤ |gs (φ m) x - gs (φ m) (q : ℝ)|
          + |gs (φ m) (q : ℝ) - gs (φ n) (q : ℝ)|
          + |gs (φ n) (q : ℝ) - gs (φ n) x| := by
      calc |gs (φ m) x - gs (φ n) x|
          = |(gs (φ m) x - gs (φ m) (q : ℝ))
              + (gs (φ m) (q : ℝ) - gs (φ n) (q : ℝ))
              + (gs (φ n) (q : ℝ) - gs (φ n) x)| := by ring_nf
        _ ≤ |(gs (φ m) x - gs (φ m) (q : ℝ))
              + (gs (φ m) (q : ℝ) - gs (φ n) (q : ℝ))|
              + |gs (φ n) (q : ℝ) - gs (φ n) x| := abs_add_le _ _
        _ ≤ (|gs (φ m) x - gs (φ m) (q : ℝ)|
              + |gs (φ m) (q : ℝ) - gs (φ n) (q : ℝ)|)
              + |gs (φ n) (q : ℝ) - gs (φ n) x| := by
              gcongr; exact abs_add_le _ _
    -- rewrite the last term as a flipped distance
    have hxn' : |gs (φ n) (q : ℝ) - gs (φ n) x| ≤ Λ * |x - q| := by
      rw [abs_sub_comm]; exact hxn
    have hmid' : |gs (φ m) (q : ℝ) - gs (φ n) (q : ℝ)| < ε / 3 := hmid
    -- assemble: ≤ ε/4 + ε/3 + ε/4 < ε
    calc |gs (φ m) x - gs (φ n) x|
        ≤ |gs (φ m) x - gs (φ m) (q : ℝ)|
            + |gs (φ m) (q : ℝ) - gs (φ n) (q : ℝ)|
            + |gs (φ n) (q : ℝ) - gs (φ n) x| := htri
      _ < ε / 4 + ε / 3 + ε / 4 := by
            have h1 : |gs (φ m) x - gs (φ m) (q : ℝ)| ≤ ε / 4 := le_trans hxm hLqbound
            have h3 : |gs (φ n) (q : ℝ) - gs (φ n) x| ≤ ε / 4 := le_trans hxn' hLqbound
            linarith
      _ ≤ ε := by linarith
  -- STEP 2: define the pointwise limit `g`
  choose g hg using fun x => cauchySeq_tendsto_of_complete (hcauchy x)
  refine ⟨φ, hφ, g, hg, ?_⟩
  -- STEP 3: the Lipschitz bound passes to the limit
  intro x y
  have htend : Tendsto (fun n => |gs (φ n) x - gs (φ n) y|) atTop
      (𝓝 (|g x - g y|)) := by
    have := ((hg x).sub (hg y)).abs
    simpa using this
  refine le_of_tendsto htend ?_
  filter_upwards with n
  exact hLip (φ n) x y
end Chemotaxis.Paper1
end

section
open Chemotaxis.Paper1
open Filter Topology Set
noncomputable section
namespace Chemotaxis.Paper1
variable {p : CMParams} {c lam M κ Λ : ℝ} {u : ℝ → ℝ}
/-- The algebraic bridge from a self paper implicit step to paper stationarity. -/
theorem paperWaveOperator_eq_zero_of_paperImplicitStepOp_self
    (p : CMParams) (c lam : ℝ) (U : ℝ → ℝ)
    (hlam : 0 < lam)
    (hstep : ∀ x, paperImplicitStepOp p c (1 / lam) U U x = U x) :
    ∀ x, paperWaveOperator p c U U x = 0 := by
  intro x
  have hx := hstep x
  rw [paperImplicitStepOp_apply] at hx
  have hmul : (1 / lam) * paperWaveOperator p c U U x = 0 := by
    linarith
  exact (mul_eq_zero.mp hmul).resolve_left (one_div_ne_zero (ne_of_gt hlam))
/-- At `W = U`, paper stationarity transfers to the frozen operator by the
committed paper=frozen identity. -/
theorem frozenWaveOperator_eq_zero_of_paperImplicitStepOp_self
    (p : CMParams) (c lam : ℝ) (U : ℝ → ℝ)
    (hlam : 0 < lam)
    (hU : IsCUnifBdd U) (hU_nonneg : ∀ x, 0 ≤ U x)
    (hU_diff : ∀ x, DifferentiableAt ℝ U x)
    (hV_diff : ∀ x, DifferentiableAt ℝ (deriv (frozenElliptic p U)) x)
    (hU_rpow_diff : ∀ x, DifferentiableAt ℝ (fun y => (U y) ^ p.m) x)
    (hstep : ∀ x, paperImplicitStepOp p c (1 / lam) U U x = U x) :
    ∀ x, frozenWaveOperator p c U U x = 0 := by
  intro x
  rw [← paperWaveOperator_eq_frozenWaveOperator_at_fixed_point p x hU hU_nonneg
    (hU_diff x) (hV_diff x) (hU_rpow_diff x)]
  exact paperWaveOperator_eq_zero_of_paperImplicitStepOp_self p c lam U hlam hstep x
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set
noncomputable section
namespace Chemotaxis.Paper1
namespace InUniformModulusMonotoneWaveTrap
variable {κ M L : ℝ} {u v : ℝ → ℝ}
theorem _root_.Chemotaxis.Paper1.InUniformModulusMonotoneWaveTrap.set_convex (κ M L : ℝ) :
    Convex ℝ {u : ℝ → ℝ | InUniformModulusMonotoneWaveTrap κ M L u} := by
  rw [convex_iff_add_mem]
  intro u hu v hv a b ha hb hab
  refine ⟨(InMonotoneWaveTrapSet.set_convex κ M) hu.bare hv.bare ha hb hab, ?_⟩
  intro x y
  change
    |(a * u x + b * v x) - (a * u y + b * v y)| ≤ L * |x - y|
  calc
    |(a * u x + b * v x) - (a * u y + b * v y)| =
        |a * (u x - u y) + b * (v x - v y)| := by ring_nf
    _ ≤ |a * (u x - u y)| + |b * (v x - v y)| := abs_add_le _ _
    _ = a * |u x - u y| + b * |v x - v y| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * (L * |x - y|) + b * (L * |x - y|) :=
      add_le_add
        (mul_le_mul_of_nonneg_left (hu.modulus x y) ha)
        (mul_le_mul_of_nonneg_left (hv.modulus x y) hb)
    _ = (a + b) * (L * |x - y|) := by ring
    _ = L * |x - y| := by rw [hab, one_mul]
/-- Uniform-modulus wave traps are sequentially compact for local-uniform
convergence.  This is the precise `C⁰_loc` compactness consequence of the
strengthened trap proposed in the Paper 1 construction. -/
theorem _root_.Chemotaxis.Paper1.InUniformModulusMonotoneWaveTrap.locallyUniform_sequentiallyCompact
    (hM : 0 ≤ M) (hL : 0 ≤ L) :
    LocalUniformSequentiallyCompactRange
      (InUniformModulusMonotoneWaveTrap κ M L) (fun u => u) := by
  intro seq hseq
  let Q : ℝ := max M L
  have hQ : 0 ≤ Q := by
    rcases le_total M L with hML | hLM
    · simpa [Q, max_eq_right hML] using hL
    · simpa [Q, max_eq_left hLM] using hM
  have hLipQ : ∀ n x y,
      |seq n x - seq n y| ≤ Q * |x - y| := by
    intro n x y
    exact le_trans ((hseq n).modulus x y)
      (mul_le_mul_of_nonneg_right (le_max_right M L) (abs_nonneg _))
  have hBddQ : ∀ n x, |seq n x| ≤ Q := by
    intro n x
    rw [abs_of_nonneg ((hseq n).bare.nonneg x)]
    exact le_trans ((hseq n).bare.le_M x) (le_max_left M L)
  obtain ⟨sub, hsub, g, hpt, hgQ⟩ :=
    helly_pointwise_selection Q seq hLipQ hBddQ
  have hLU : LocallyUniformConverges (fun n => seq (sub n)) g :=
    locallyUniform_of_helly_pointwise hQ hpt hLipQ hgQ
  have hanti : Antitone g :=
    hLU.antitone_of_forall_antitone (fun n => (hseq (sub n)).bare.antitone)
  have hnn : ∀ x, 0 ≤ g x :=
    fun x => hLU.nonneg_of_forall_nonneg
      (fun n => (hseq (sub n)).bare.nonneg x)
  have hleM : ∀ x, g x ≤ M :=
    fun x => hLU.le_of_forall_le (fun n => (hseq (sub n)).bare.le_M x)
  have hbar : ∀ x, g x ≤ upperBarrier κ M x :=
    fun x => hLU.le_of_forall_le
      (fun n => (hseq (sub n)).bare.le_upperBarrier x)
  have hgcont : Continuous g :=
    continuous_of_locallyUniform
      (fun n => (hseq (sub n)).bare.trap.cunif_bdd.1) hLU
  have hgbdd : IsBddFun g := by
    refine ⟨M, fun x => ?_⟩
    rw [abs_of_nonneg (hnn x)]
    exact hleM x
  have hgbare : InMonotoneWaveTrapSet κ M g :=
    ⟨⟨⟨hgcont, hgbdd⟩, fun x => ⟨hnn x, hbar x⟩⟩, hanti⟩
  have hgL : ∀ x y, |g x - g y| ≤ L * |x - y| := by
    intro x y
    have htend : Tendsto
        (fun n => |seq (sub n) x - seq (sub n) y|) atTop
        (𝓝 (|g x - g y|)) := ((hpt x).sub (hpt y)).abs
    refine le_of_tendsto htend ?_
    exact Eventually.of_forall (fun n => (hseq (sub n)).modulus x y)
  refine ⟨sub, hsub, g, ⟨hgbare, hgL⟩, ?_⟩
  simpa using hLU
end InUniformModulusMonotoneWaveTrap
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set
noncomputable section
namespace Chemotaxis.Paper1
namespace InLowerPinnedUniformModulusMonotoneTrap
variable {κ M L : ℝ} {φ : ℝ → ℝ}
theorem _root_.Chemotaxis.Paper1.InLowerPinnedUniformModulusMonotoneTrap.set_convex (κ M L : ℝ) (φ : ℝ → ℝ) :
    Convex ℝ
      {u : ℝ → ℝ | InLowerPinnedUniformModulusMonotoneTrap κ M L φ u} := by
  rw [convex_iff_add_mem]
  intro u hu v hv a b ha hb hab
  refine
    ⟨(InUniformModulusMonotoneWaveTrap.set_convex κ M L)
      hu.uniformTrap hv.uniformTrap ha hb hab, ?_⟩
  intro x
  change φ x ≤ a * u x + b * v x
  calc
    φ x = (a + b) * φ x := by rw [hab, one_mul]
    _ = a * φ x + b * φ x := by ring
    _ ≤ a * u x + b * v x :=
      add_le_add
        (mul_le_mul_of_nonneg_left
          (InLowerPinnedUniformModulusMonotoneTrap.lower hu x) ha)
        (mul_le_mul_of_nonneg_left
          (InLowerPinnedUniformModulusMonotoneTrap.lower hv x) hb)
/-- Adding a closed pointwise lower pin preserves the local-uniform sequential
compactness of the uniform-modulus trap. -/
theorem _root_.Chemotaxis.Paper1.InLowerPinnedUniformModulusMonotoneTrap.locallyUniform_sequentiallyCompact
    (hM : 0 ≤ M) (hL : 0 ≤ L) :
    LocalUniformSequentiallyCompactRange
      (InLowerPinnedUniformModulusMonotoneTrap κ M L φ) (fun u => u) := by
  intro seq hseq
  obtain ⟨sub, hsub, g, hg, hconv⟩ :=
    InUniformModulusMonotoneWaveTrap.locallyUniform_sequentiallyCompact
      (κ := κ) hM hL seq (fun n => (hseq n).uniformTrap)
  have hlower : ∀ x, φ x ≤ g x := by
    intro x
    exact le_of_tendsto_of_tendsto tendsto_const_nhds (hconv.tendsto_at x)
      (Eventually.of_forall fun n => (hseq (sub n)).lower x)
  exact ⟨sub, hsub, g, ⟨hg, hlower⟩, hconv⟩
end InLowerPinnedUniformModulusMonotoneTrap
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology
namespace Chemotaxis.Paper1
noncomputable section
/-- A differentiable trapped profile cannot touch a `min(M, exp(-κx))` upper
barrier at its nonsmooth interface. -/
theorem upperBarrier_interfaceNoContact_of_profile_differentiable
    {κ M : ℝ} {U : ℝ → ℝ}
    (hκ : 0 < κ) (hM : 0 < M)
    (htrap : InMonotoneWaveTrapSet κ M U)
    (hUdiff : Differentiable ℝ U) :
    ∀ x, Real.exp (-κ * x) = M → U x = M → False := by
  intro x hx hUx
  have hbarrier_x : upperBarrier κ M x = M :=
    upperBarrier_eq_M_of_le_exp hx.ge
  have hmax : IsLocalMax (fun y => U y - upperBarrier κ M y) x := by
    dsimp [IsLocalMax, IsMaxFilter]
    refine Filter.Eventually.of_forall fun y => ?_
    have hy : U y - upperBarrier κ M y ≤ 0 :=
      sub_nonpos.mpr (htrap.le_upperBarrier y)
    have hx0 : U x - upperBarrier κ M x = 0 := by
      rw [hUx, hbarrier_x, sub_self]
    simpa [hx0] using hy
  exact maxSub_upperBarrier_ne_interface
    hκ hM (hUdiff x) hmax hx
end
end Chemotaxis.Paper1
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction
noncomputable section
namespace Chemotaxis.Paper1
variable {c lam : ℝ}
theorem setIntegral_Ioi_add_right (x : ℝ) (f : ℝ → ℝ) :
    (∫ y in Ioi x, f y) = ∫ s in Ioi (0:ℝ), f (s + x) := by
  let T : ℝ → ℝ := fun s => s + x
  have hpre : T ⁻¹' Ioi x = Ioi (0:ℝ) := by
    ext s
    simp [T]
  have hmap : Measure.map T ((volume : Measure ℝ).restrict (Ioi (0:ℝ))) =
      (volume : Measure ℝ).restrict (Ioi x) := by
    have h := Measure.restrict_map (μ := (volume : Measure ℝ))
      (f := T) (measurable_id.add_const x) (s := Ioi x) measurableSet_Ioi
    rw [map_add_right_eq_self (volume : Measure ℝ) x] at h
    rw [hpre] at h
    exact h.symm
  rw [← hmap]
  exact (Homeomorph.addRight x).isClosedEmbedding.measurableEmbedding.integral_map f
theorem setIntegral_Iic_sub_left (x : ℝ) (f : ℝ → ℝ) :
    (∫ y in Iic x, f y) = ∫ s in Ici (0:ℝ), f (x - s) := by
  let T : ℝ → ℝ := fun s => x - s
  have hpre : T ⁻¹' Iic x = Ici (0:ℝ) := by
    ext s
    simp [T, sub_eq_add_neg]
  have hmap : Measure.map T ((volume : Measure ℝ).restrict (Ici (0:ℝ))) =
      (volume : Measure ℝ).restrict (Iic x) := by
    have hmeas : Measurable T := by fun_prop
    have h := Measure.restrict_map (μ := (volume : Measure ℝ))
      (f := T) hmeas (s := Iic x) measurableSet_Iic
    have hTmap : Measure.map T (volume : Measure ℝ) = volume := by
      dsimp [T]
      rw [show (fun s : ℝ => x - s) = (fun t => t + x) ∘ (fun s => -s) by
        funext s
        simp
        ring]
      rw [← Measure.map_map (μ := (volume : Measure ℝ))
        (g := fun t : ℝ => t + x) (f := fun s : ℝ => -s)
        (measurable_id.add_const x) measurable_neg]
      rw [Measure.map_neg_eq_self, map_add_right_eq_self]
    rw [hTmap] at h
    rw [hpre] at h
    exact h.symm
  rw [← hmap]
  have hme : MeasurableEmbedding T := by
    dsimp [T]
    convert
      ((Homeomorph.neg ℝ).trans
        (Homeomorph.addRight x)).isClosedEmbedding.measurableEmbedding using 1
    ext s
    simp
    ring
  exact hme.integral_map f
theorem tailHi_weighted_tendsto_atBot
    {r C L : ℝ} {H : ℝ → ℝ}
    (hr : 0 < r) (hHcont : Continuous H) (hB : ∀ y, |H y| ≤ C)
    (hlim : Tendsto H atBot (𝓝 L)) :
    Tendsto (fun x => r * Real.exp (r * x) * tailHi r H x) atBot (𝓝 L) := by
  have hCnonneg : 0 ≤ C := le_trans (abs_nonneg _) (hB 0)
  have hDCT :
      Tendsto (fun x : ℝ =>
          ∫ s in Ioi (0:ℝ), r * Real.exp (-r * s) * H (s + x)) atBot
        (𝓝 (∫ s in Ioi (0:ℝ), r * Real.exp (-r * s) * L)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (μ := (volume : Measure ℝ).restrict (Ioi (0:ℝ)))
      (bound := fun s : ℝ => |r| * C * Real.exp (-r * s)) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun x =>
        (((continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
          (hHcont.comp (continuous_id.add continuous_const))).aestronglyMeasurable)
    · refine Eventually.of_forall fun x => Eventually.of_forall fun s => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |r| * Real.exp (-r * s) * |H (s + x)|
          ≤ |r| * Real.exp (-r * s) * C := by
            exact mul_le_mul_of_nonneg_left (hB (s + x))
              (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
        _ = |r| * C * Real.exp (-r * s) := by ring
    · exact ((integrableOn_exp_mul_Ioi (a := -r) (by linarith) 0).const_mul (|r| * C))
    · refine Eventually.of_forall fun s => ?_
      have hshift : Tendsto (fun x : ℝ => s + x) atBot atBot := by
        simpa [add_comm] using tendsto_atBot_add_const_right atBot s tendsto_id
      exact (hlim.comp hshift).const_mul (r * Real.exp (-r * s))
  have hlim_eval :
      (∫ s in Ioi (0:ℝ), r * Real.exp (-r * s) * L) = L := by
    rw [show (fun s : ℝ => r * Real.exp (-r * s) * L) =
        fun s => (r * L) * Real.exp (-r * s) by
      funext s
      ring]
    rw [integral_const_mul, integral_exp_mul_Ioi (a := -r) (by linarith) 0]
    have hrne : r ≠ 0 := ne_of_gt hr
    field_simp [hrne]
    simp
  have heq : (fun x => r * Real.exp (r * x) * tailHi r H x) =
      fun x => ∫ s in Ioi (0:ℝ), r * Real.exp (-r * s) * H (s + x) := by
    funext x
    unfold tailHi gWeight
    rw [setIntegral_Ioi_add_right x (fun y => Real.exp (-r * y) * H y)]
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards with s
    have hexp : Real.exp (r * x) * Real.exp (-r * (s + x)) =
        Real.exp (-r * s) := by
      rw [← Real.exp_add]
      have harg : r * x + -r * (s + x) = -r * s := by ring
      rw [harg]
    calc
      r * Real.exp (r * x) * (Real.exp (-r * (s + x)) * H (s + x))
          = r * (Real.exp (r * x) * Real.exp (-r * (s + x))) * H (s + x) := by
            ring
      _ = r * Real.exp (-r * s) * H (s + x) := by
            rw [hexp]
  rw [heq]
  rw [hlim_eval] at hDCT
  exact hDCT
theorem tailLo_weighted_tendsto_atBot
    {r C L : ℝ} {H : ℝ → ℝ}
    (hr : r < 0) (hHcont : Continuous H) (hB : ∀ y, |H y| ≤ C)
    (hlim : Tendsto H atBot (𝓝 L)) :
    Tendsto (fun x => r * Real.exp (r * x) * tailLo r H x) atBot (𝓝 (-L)) := by
  have hCnonneg : 0 ≤ C := le_trans (abs_nonneg _) (hB 0)
  have hDCT :
      Tendsto (fun x : ℝ =>
          ∫ s in Ici (0:ℝ), r * Real.exp (r * s) * H (x - s)) atBot
        (𝓝 (∫ s in Ici (0:ℝ), r * Real.exp (r * s) * L)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (μ := (volume : Measure ℝ).restrict (Ici (0:ℝ)))
      (bound := fun s : ℝ => |r| * C * Real.exp (r * s)) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun x =>
        (((continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
          (hHcont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
    · refine Eventually.of_forall fun x => Eventually.of_forall fun s => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |r| * Real.exp (r * s) * |H (x - s)|
          ≤ |r| * Real.exp (r * s) * C := by
            exact mul_le_mul_of_nonneg_left (hB (x - s))
              (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
        _ = |r| * C * Real.exp (r * s) := by ring
    · exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
        ((integrableOn_exp_mul_Ioi (a := r) hr 0).const_mul (|r| * C))
    · refine Eventually.of_forall fun s => ?_
      have hshift : Tendsto (fun x : ℝ => x - s) atBot atBot := by
        simpa [sub_eq_add_neg] using tendsto_atBot_add_const_right atBot (-s) tendsto_id
      exact (hlim.comp hshift).const_mul (r * Real.exp (r * s))
  have hlim_eval :
      (∫ s in Ici (0:ℝ), r * Real.exp (r * s) * L) = -L := by
    have hIoi :
        (∫ s in Ioi (0:ℝ), r * Real.exp (r * s) * L) = -L := by
      rw [show (fun s : ℝ => r * Real.exp (r * s) * L) =
          fun s => (r * L) * Real.exp (r * s) by
        funext s
        ring]
      rw [integral_const_mul, integral_exp_mul_Ioi (a := r) hr 0]
      have hrne : r ≠ 0 := ne_of_lt hr
      field_simp [hrne]
      simp
    rw [← hIoi]
    exact setIntegral_congr_set Ioi_ae_eq_Ici.symm
  have heq : (fun x => r * Real.exp (r * x) * tailLo r H x) =
      fun x => ∫ s in Ici (0:ℝ), r * Real.exp (r * s) * H (x - s) := by
    funext x
    unfold tailLo gWeight
    rw [setIntegral_Iic_sub_left x (fun y => Real.exp (-r * y) * H y)]
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards with s
    have hexp : Real.exp (r * x) * Real.exp (-r * (x - s)) =
        Real.exp (r * s) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [show r * Real.exp (r * x) * (Real.exp (-r * (x - s)) * H (x - s))
        = r * (Real.exp (r * x) * Real.exp (-r * (x - s))) * H (x - s) by ring,
      hexp]
  rw [heq]
  simpa [hlim_eval] using hDCT
theorem greenConv_tendsto_atBot_of_source_tendsto
    (hlam : 0 < lam) {H : ℝ → ℝ} {B L : ℝ}
    (hH : Continuous H) (hB : ∀ y, |H y| ≤ B)
    (hlim : Tendsto H atBot (𝓝 L)) :
    Tendsto (greenConv c lam H) atBot (𝓝 (L * lam⁻¹)) := by
  let F : ℝ → ℝ → ℝ := fun x t => greenKernel c lam (-t) * H (x + t)
  let G : ℝ → ℝ := fun t => greenKernel c lam (-t) * L
  let bound : ℝ → ℝ := fun t => |greenKernel c lam (-t)| * B
  have hbound_int : Integrable bound := by
    have hK : Integrable (fun t => |greenKernel c lam (-t)|) :=
      ((greenKernel_integrable (c := c) hlam).abs).comp_neg
    simpa [bound] using hK.mul_const B
  have hF_meas :
      ∀ᶠ x in atBot, AEStronglyMeasurable (F x) volume := by
    refine Eventually.of_forall ?_
    intro x
    exact ((greenKernel_continuous (c := c) (lam := lam)).comp
        (continuous_neg.comp continuous_id) |>.mul
      (hH.comp (continuous_const.add continuous_id))).aestronglyMeasurable
  have h_bound :
      ∀ᶠ x in atBot, ∀ᵐ t ∂volume, ‖F x t‖ ≤ bound t := by
    refine Eventually.of_forall ?_
    intro x
    refine Eventually.of_forall ?_
    intro t
    dsimp [F, bound]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB (x + t)) (abs_nonneg _)
  have h_lim :
      ∀ᵐ t ∂volume, Tendsto (fun x => F x t) atBot (𝓝 (G t)) := by
    refine Eventually.of_forall ?_
    intro t
    have hshift : Tendsto (fun x : ℝ => x + t) atBot atBot :=
      tendsto_atBot_add_const_right atBot t tendsto_id
    exact hlim.comp hshift |>.const_mul (greenKernel c lam (-t))
  have hInt_tendsto :
      Tendsto (fun x => ∫ t, F x t) atBot (𝓝 (∫ t, G t)) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (l := atBot) (F := F) (f := G)
      bound hF_meas h_bound hbound_int h_lim
  have hGint : (∫ t, G t) = L * lam⁻¹ := by
    dsimp [G]
    rw [show (fun t : ℝ => greenKernel c lam (-t) * L)
        = fun t : ℝ => L * greenKernel c lam (-t) by
          funext t; ring]
    rw [MeasureTheory.integral_const_mul]
    rw [integral_neg_eq_self (greenKernel c lam) volume]
    rw [greenKernel_integral_eq (c := c) hlam]
  have hrewrite :
      (fun x => ∫ t, F x t) = greenConv c lam H := by
    funext x
    exact (greenConv_eq_translated_integral_of_bounded
      (c := c) (lam := lam) hlam hH hB x).symm
  simpa [hrewrite, hGint] using hInt_tendsto
theorem greenConvDeriv_tendsto_atBot_of_source_tendsto
    (hlam : 0 < lam) {H : ℝ → ℝ} {B L : ℝ}
    (hH : Continuous H) (hB : ∀ y, |H y| ≤ B)
    (hlim : Tendsto H atBot (𝓝 L)) :
    Tendsto (greenConvDeriv c lam H) atBot (𝓝 0) := by
  have hplus_bot :
      Tendsto
        (fun x =>
          greenRootPlus c lam * Real.exp (greenRootPlus c lam * x) *
            tailHi (greenRootPlus c lam) H x) atBot (𝓝 L) :=
    tailHi_weighted_tendsto_atBot
      (r := greenRootPlus c lam) (C := |B|) (L := L)
      (greenRootPlus_pos (c := c) hlam) hH
      (fun y => le_trans (hB y) (le_abs_self B)) hlim
  have hminus_bot :
      Tendsto
        (fun x =>
          greenRootMinus c lam * Real.exp (greenRootMinus c lam * x) *
            tailLo (greenRootMinus c lam) H x) atBot (𝓝 (-L)) :=
    tailLo_weighted_tendsto_atBot
      (r := greenRootMinus c lam) (C := |B|) (L := L)
      (greenRootMinus_neg (c := c) hlam) hH
      (fun y => le_trans (hB y) (le_abs_self B)) hlim
  unfold greenConvDeriv
  have hsum := hplus_bot.add hminus_bot
  have hscale := hsum.const_mul (greenDelta c lam)⁻¹
  simpa using hscale
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real MeasureTheory intervalIntegral
noncomputable section
namespace Chemotaxis.Paper1
namespace PaperLemma42ExactConditions
 theorem one_sub_exp_neg_le_self (t : ℝ) :
    1 - Real.exp (-t) ≤ t := by
  have h := Real.add_one_le_exp (-t)
  linarith
 theorem upperBarrier_sub_le_of_le
    {κ M x y : ℝ} (hκ : 0 ≤ κ) (hM : 0 < M) (hxy : x ≤ y) :
    upperBarrier κ M x - upperBarrier κ M y ≤ κ * M * (y - x) := by
  let d : ℝ := y - x
  have hd : 0 ≤ d := sub_nonneg.mpr hxy
  have ht : 0 ≤ κ * d := mul_nonneg hκ hd
  have he_nonneg : 0 ≤ Real.exp (-(κ * d)) := (Real.exp_pos _).le
  have he_le_one : Real.exp (-(κ * d)) ≤ 1 := by
    simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr ht)
  have hone_sub_nonneg : 0 ≤ 1 - Real.exp (-(κ * d)) := sub_nonneg.mpr he_le_one
  have hone_sub_le : 1 - Real.exp (-(κ * d)) ≤ κ * d :=
    one_sub_exp_neg_le_self (κ * d)
  have hEy :
      Real.exp (-κ * y) =
        Real.exp (-κ * x) * Real.exp (-(κ * d)) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [d]
    ring
  by_cases hxM : M ≤ Real.exp (-κ * x)
  · by_cases hyM : M ≤ Real.exp (-κ * y)
    · rw [upperBarrier_eq_M_of_le_exp hxM, upperBarrier_eq_M_of_le_exp hyM]
      nlinarith [mul_nonneg (mul_nonneg hκ hM.le) hd]
    · have hUy : upperBarrier κ M y = Real.exp (-κ * y) :=
        upperBarrier_eq_exp_of_exp_le (not_le.mp hyM).le
      rw [upperBarrier_eq_M_of_le_exp hxM, hUy]
      have hEy_ge : M * Real.exp (-(κ * d)) ≤ Real.exp (-κ * y) := by
        rw [hEy]
        exact mul_le_mul_of_nonneg_right hxM he_nonneg
      calc
        M - Real.exp (-κ * y)
            ≤ M - M * Real.exp (-(κ * d)) := by
              exact sub_le_sub_left hEy_ge M
        _ = M * (1 - Real.exp (-(κ * d))) := by ring
        _ ≤ M * (κ * d) :=
              mul_le_mul_of_nonneg_left hone_sub_le hM.le
        _ = κ * M * (y - x) := by
              dsimp [d]
              ring
  · have hUx : upperBarrier κ M x = Real.exp (-κ * x) :=
      upperBarrier_eq_exp_of_exp_le (not_le.mp hxM).le
    have hUy : upperBarrier κ M y = Real.exp (-κ * y) := by
      apply upperBarrier_eq_exp_of_exp_le
      have hmono : Real.exp (-κ * y) ≤ Real.exp (-κ * x) := by
        exact Real.exp_le_exp.mpr (by nlinarith)
      exact le_trans hmono (not_le.mp hxM).le
    rw [hUx, hUy]
    have hx_le_M : Real.exp (-κ * x) ≤ M := (not_le.mp hxM).le
    calc
      Real.exp (-κ * x) - Real.exp (-κ * y)
          = Real.exp (-κ * x) * (1 - Real.exp (-(κ * d))) := by
            rw [hEy]
            ring
      _ ≤ M * (1 - Real.exp (-(κ * d))) := by
            exact mul_le_mul_of_nonneg_right hx_le_M hone_sub_nonneg
      _ ≤ M * (κ * d) :=
            mul_le_mul_of_nonneg_left hone_sub_le hM.le
      _ = κ * M * (y - x) := by
            dsimp [d]
            ring
theorem upperBarrier_abs_sub_le_mul
    {κ M : ℝ} (hκ : 0 ≤ κ) (hM : 0 < M) :
    ∀ x y, |upperBarrier κ M x - upperBarrier κ M y| ≤
      κ * M * |x - y| := by
  intro x y
  by_cases hxy : x ≤ y
  · have hmono : upperBarrier κ M y ≤ upperBarrier κ M x :=
      upperBarrier_antitone hκ hxy
    rw [abs_of_nonneg (sub_nonneg.mpr hmono)]
    calc
      upperBarrier κ M x - upperBarrier κ M y
          ≤ κ * M * (y - x) :=
            upperBarrier_sub_le_of_le hκ hM hxy
      _ = κ * M * |x - y| := by
            rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
            ring
  · have hyx : y ≤ x := le_of_not_ge hxy
    have hmono : upperBarrier κ M x ≤ upperBarrier κ M y :=
      upperBarrier_antitone hκ hyx
    rw [abs_of_nonpos (sub_nonpos.mpr hmono)]
    calc
      -(upperBarrier κ M x - upperBarrier κ M y)
          = upperBarrier κ M y - upperBarrier κ M x := by ring
      _ ≤ κ * M * (x - y) :=
            upperBarrier_sub_le_of_le hκ hM hyx
      _ = κ * M * |x - y| := by
            rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
theorem upperBarrier_barLip
    {p : CMParams} {c κ κtilde M : ℝ}
    (h : PaperLemma42ExactConditions p c κ κtilde M) :
    ∀ x y, |upperBarrier κ M x - upperBarrier κ M y| ≤ M * |x - y| := by
  intro x y
  have hκM : κ * M ≤ M := by
    nlinarith [h.hκ0.le, h.hκ1.le, h.hM]
  calc
    |upperBarrier κ M x - upperBarrier κ M y|
        ≤ κ * M * |x - y| :=
          upperBarrier_abs_sub_le_mul h.hκ0.le
            (lt_of_lt_of_le zero_lt_one h.hM) x y
    _ ≤ M * |x - y| :=
          mul_le_mul_of_nonneg_right hκM (abs_nonneg _)
end PaperLemma42ExactConditions
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real MeasureTheory intervalIntegral
noncomputable section
namespace Chemotaxis.Paper1
theorem profileNontrivial_of_lowerBarrierRaw_tail_bound
    {p : CMParams} {c κ κtilde M D : ℝ} {U : ℝ → ℝ}
    (hcond : PaperLemma42ExactConditions p c κ κtilde M)
    (hD : paperDMin p.χ M κ κtilde p.m p.γ c < D)
    (hUtail : ∀ x ∈ Set.Ioi (lowerBarrierXMinus κ κtilde D),
      lowerBarrierRaw κ κtilde D x ≤ U x) :
    ProfileNontrivial U := by
  let x₀ := lowerBarrierXPlus κ κtilde D
  have hDpos : 0 < D := D_pos_of_paperDMin_lt hcond hD
  have hx₀ : x₀ ∈ Set.Ioi (lowerBarrierXMinus κ κtilde D) := by
    exact lowerBarrierXMinus_lt_xplus hcond.hκ0 (sub_pos.mpr hcond.hgap) hDpos
  have hraw_pos : 0 < lowerBarrierRaw κ κtilde D x₀ :=
    lowerBarrierRaw_pos_of_xminus_lt (sub_pos.mpr hcond.hgap) hDpos hx₀
  exact ⟨x₀, lt_of_lt_of_le hraw_pos (hUtail x₀ hx₀)⟩
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
namespace LocallyUniformConverges
theorem const (f : ℝ → ℝ) :
    LocallyUniformConverges (fun _ => f) f := by
  intro R hR ε hε
  exact Eventually.of_forall fun _ x _ => by simpa using hε
theorem tendstoLocallyUniformlyOn_univ
    {fs : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h : LocallyUniformConverges fs f) :
    TendstoLocallyUniformlyOn fs f atTop (Set.univ : Set ℝ) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x _hx
  let R : ℝ := |x| + 1
  have hR : 0 < R := by
    dsimp [R]
    nlinarith [abs_nonneg x]
  refine ⟨Metric.ball x 1, ?_, ?_⟩
  · simpa [nhdsWithin_univ] using Metric.ball_mem_nhds x zero_lt_one
  filter_upwards [h R hR ε hε] with n hn
  intro y hy
  have hy_dist : |y - x| < 1 := by
    simpa [Real.dist_eq] using hy
  have hy_abs_lt : |y| < R := by
    have htri : |y| ≤ |y - x| + |x| := by
      calc
        |y| = |(y - x) + x| := by ring_nf
        _ ≤ |y - x| + |x| := abs_add_le _ _
    calc
      |y| ≤ |y - x| + |x| := htri
      _ < 1 + |x| := by linarith
      _ = R := by ring
  have hyR : y ∈ Set.Icc (-R) R := abs_le.mp hy_abs_lt.le
  simpa [Real.dist_eq, abs_sub_comm] using hn y hyR
end LocallyUniformConverges
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
namespace LocallyBoundedOnCompacts
theorem of_global_bound {f : ℝ → ℝ} {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ x, |f x| ≤ B) :
    LocallyBoundedOnCompacts f := by
  intro R hR
  exact ⟨B, hB0, fun x _ => hB x⟩
end LocallyBoundedOnCompacts
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
noncomputable section
namespace Chemotaxis.Paper1
theorem paperStepRBoundFromLambda_nonneg
    {c lam Λ : ℝ} (hlam : 0 < lam) (hΛ : 0 ≤ Λ) :
    0 ≤ paperStepRBoundFromLambda c lam Λ := by
  unfold paperStepRBoundFromLambda
  have hD : 0 < 2 * (greenDelta c lam)⁻¹ :=
    mul_pos (by norm_num) (inv_pos.mpr (greenDelta_pos (c := c) hlam))
  exact div_nonneg hΛ hD.le
theorem paperStepC2Bound_nonneg
    {c lam M Λ : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M) (hΛ : 0 ≤ Λ) :
    0 ≤ paperStepC2Bound c lam M Λ := by
  unfold paperStepC2Bound
  have hR := paperStepRBoundFromLambda_nonneg (c := c) (lam := lam) hlam hΛ
  have hc : 0 ≤ |c| * Λ := mul_nonneg (abs_nonneg c) hΛ
  have hl : 0 ≤ |lam| * M := mul_nonneg (abs_nonneg lam) hM
  linarith
theorem paperStep_R_abs_le_from_lambda
    {p : CMParams} {c lam M κ Λ : ℝ} {u Z W : ℝ → ℝ}
    (hlam : 0 < lam)
    (ha : PaperStepAnalytic p c lam M κ Λ u Z W) :
    ∀ y, |ha.R y| ≤ paperStepRBoundFromLambda c lam Λ := by
  obtain ⟨B, hB, hΛeq⟩ := ha.R_bound
  let D : ℝ := 2 * (greenDelta c lam)⁻¹
  have hDpos : 0 < D := by
    dsimp [D]
    exact mul_pos (by norm_num) (inv_pos.mpr (greenDelta_pos (c := c) hlam))
  have hDne : D ≠ 0 := ne_of_gt hDpos
  have hBeq : B = Λ / D := by
    rw [eq_div_iff hDne]
    rw [hΛeq]
    ring
  intro y
  simpa [paperStepRBoundFromLambda, D, hBeq] using hB y
theorem paperStep_hasDerivAt_value
    {p : CMParams} {c lam M κ Λ : ℝ} {u Z W : ℝ → ℝ}
    (ha : PaperStepAnalytic p c lam M κ Λ u Z W) :
    ∀ x, HasDerivAt W (deriv W x) x := by
  intro x
  have hgc := greenConv_hasDerivAt
    (c := c) (lam := lam) ha.R_cont ha.R_hi ha.R_lo x
  rw [ha.green_repr]
  simpa [hgc.deriv] using hgc
theorem paperStep_hasDerivAt_deriv
    {p : CMParams} {c lam M κ Λ : ℝ} {u Z W : ℝ → ℝ}
    (ha : PaperStepAnalytic p c lam M κ Λ u Z W) :
    ∀ x,
      HasDerivAt (fun y => deriv W y) (iteratedDeriv 2 W x) x := by
  intro x
  have hderiv_fun :
      (fun y => deriv W y) = fun y => greenConvDeriv c lam ha.R y := by
    funext y
    have hgc := greenConv_hasDerivAt
      (c := c) (lam := lam) ha.R_cont ha.R_hi ha.R_lo y
    have hrepr := congrArg (fun f : ℝ → ℝ => deriv f y) ha.green_repr
    have hrepr' : deriv W y = deriv (fun x => greenConv c lam ha.R x) y := by
      simpa using hrepr
    rw [hrepr', hgc.deriv]
  have hgc2 := greenConvDeriv_hasDerivAt
    (c := c) (lam := lam) ha.R_cont ha.R_hi ha.R_lo x
  have hiter : iteratedDeriv 2 W x = greenConvDeriv2 c lam ha.R x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    change deriv (fun y => deriv W y) x = greenConvDeriv2 c lam ha.R x
    rw [hderiv_fun]
    exact hgc2.deriv
  rw [hderiv_fun, hiter]
  exact hgc2
theorem paperStep_second_deriv_le
    {p : CMParams} {c lam M κ Λ : ℝ} {u Z W : ℝ → ℝ}
    (hlam : 0 < lam) (_hM : 0 ≤ M) (_hΛ : 0 ≤ Λ)
    (hW : ∀ x, |W x| ≤ M)
    (ha : PaperStepAnalytic p c lam M κ Λ u Z W) :
    ∀ x, |iteratedDeriv 2 W x| ≤ paperStepC2Bound c lam M Λ := by
  intro x
  have hEq := paperStep_iteratedDeriv_two_eq (c := c) (lam := lam) hlam ha x
  have hR := paperStep_R_abs_le_from_lambda (c := c) (lam := lam) hlam ha x
  have hD := paperStep_deriv_le (c := c) (lam := lam) hlam ha x
  have hDmul : |c| * |deriv W x| ≤ |c| * Λ :=
    mul_le_mul_of_nonneg_left hD (abs_nonneg c)
  have hWmul : |lam| * |W x| ≤ |lam| * M :=
    mul_le_mul_of_nonneg_left (hW x) (abs_nonneg lam)
  rw [hEq]
  have htri₁ :
      |-ha.R x - c * deriv W x + lam * W x|
        ≤ |-ha.R x - c * deriv W x| + |lam * W x| :=
    abs_add_le _ _
  have htri₂ :
      |-ha.R x - c * deriv W x| ≤ |-ha.R x| + |-(c * deriv W x)| :=
    abs_add_le _ _
  calc
    |-ha.R x - c * deriv W x + lam * W x|
        ≤ |-ha.R x - c * deriv W x| + |lam * W x| := htri₁
    _ ≤ (|-ha.R x| + |-(c * deriv W x)|) + |lam * W x| := by
      exact add_le_add htri₂ le_rfl
    _ = |ha.R x| + |c| * |deriv W x| + |lam| * |W x| := by
      rw [abs_neg, abs_neg, abs_mul, abs_mul]
    _ ≤ paperStepC2Bound c lam M Λ := by
      unfold paperStepC2Bound
      linarith
theorem greenConvDeriv2_tendsto_atBot_of_source_tendsto
    {c lam : ℝ} (hlam : 0 < lam) {H : ℝ → ℝ} {B L : ℝ}
    (hH : Continuous H) (hB : ∀ y, |H y| ≤ B)
    (hlim : Tendsto H atBot (𝓝 L)) :
    Tendsto (greenConvDeriv2 c lam H) atBot (𝓝 0) := by
  have h0 := greenConv_tendsto_atBot_of_source_tendsto
    (c := c) (lam := lam) hlam hH hB hlim
  have h1 := greenConvDeriv_tendsto_atBot_of_source_tendsto
    (c := c) (lam := lam) hlam hH hB hlim
  have hlin :
      Tendsto
        (fun x => -H x - c * greenConvDeriv c lam H x
          + lam * greenConv c lam H x)
        atBot (𝓝 0) := by
    have hsum :=
      ((hlim.neg.sub (h1.const_mul c)).add (h0.const_mul lam))
    have htarget : -L + lam * (L * lam⁻¹) = 0 := by
      field_simp [ne_of_gt hlam]
      ring
    simpa [htarget, sub_eq_add_neg] using hsum
  have hpoint :
      greenConvDeriv2 c lam H =
        fun x => -H x - c * greenConvDeriv c lam H x
          + lam * greenConv c lam H x := by
    funext x
    have hsolve := greenConv_solves (c := c) (lam := lam) hlam (H := H) x
    linarith
  simpa [hpoint] using hlin
theorem tendsto_zero_mul_of_bounded_left_atBot
    {f g : ℝ → ℝ} {C : ℝ}
    (_hC0 : 0 ≤ C) (hf : ∀ x, |f x| ≤ C)
    (hg : Tendsto g atBot (𝓝 0)) :
    Tendsto (fun x => f x * g x) atBot (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hgabs : Tendsto (fun x => |g x|) atBot (𝓝 0) := by
    simpa using hg.abs
  refine squeeze_zero
    (f := fun x => ‖f x * g x‖)
    (g := fun x => C * |g x|)
    (fun x => norm_nonneg (f x * g x)) ?_ ?_
  · intro x
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hf x) (abs_nonneg _)
  · simpa using hgabs.const_mul C
theorem tendsto_zero_mul_of_bounded_right_atBot
    {f g : ℝ → ℝ} {C : ℝ}
    (hC0 : 0 ≤ C) (hg : ∀ x, |g x| ≤ C)
    (hf : Tendsto f atBot (𝓝 0)) :
    Tendsto (fun x => f x * g x) atBot (𝓝 0) := by
  have h := tendsto_zero_mul_of_bounded_left_atBot
    (f := g) (g := f) hC0 hg hf
  simpa [mul_comm] using h
theorem greenConv_profile_deriv_tails_atBot_of_source_tendsto
    {c lam : ℝ} (hlam : 0 < lam) {U R : ℝ → ℝ} {B L : ℝ}
    (hRcont : Continuous R) (hRbound : ∀ y, |R y| ≤ B)
    (hRlim : Tendsto R atBot (𝓝 L))
    (hgreen : U = fun x => greenConv c lam R x) :
    Tendsto (fun x => deriv U x) atBot (𝓝 0) ∧
      Tendsto (fun x => iteratedDeriv 2 U x) atBot (𝓝 0) := by
  have hHi : ∀ x, IntegrableOn (gWeight (greenRootPlus c lam) R) (Ioi x) :=
    fun x => gWeight_integrableOn_Ioi_of_bounded
      (greenRootPlus_pos (c := c) hlam) hRcont hRbound x
  have hLo : ∀ x, IntegrableOn (gWeight (greenRootMinus c lam) R) (Iic x) :=
    fun x => gWeight_integrableOn_Iic_of_bounded
      (greenRootMinus_neg (c := c) hlam) hRcont hRbound x
  have hderiv_eq :
      (fun x => deriv U x) = fun x => greenConvDeriv c lam R x := by
    funext x
    rw [hgreen]
    exact (greenConv_hasDerivAt
      (c := c) (lam := lam) hRcont hHi hLo x).deriv
  have hiter_eq :
      (fun x => iteratedDeriv 2 U x) = fun x => greenConvDeriv2 c lam R x := by
    funext x
    have hderiv_fun :
        (fun y => deriv U y) = fun y => greenConvDeriv c lam R y := hderiv_eq
    rw [show iteratedDeriv 2 U x = deriv (fun y => deriv U y) x by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ,
        iteratedDeriv_one]]
    rw [hderiv_fun]
    exact (greenConvDeriv_hasDerivAt
      (c := c) (lam := lam) hRcont hHi hLo x).deriv
  constructor
  · simpa [hderiv_eq] using
      greenConvDeriv_tendsto_atBot_of_source_tendsto
        (c := c) (lam := lam) hlam hRcont hRbound hRlim
  · simpa [hiter_eq] using
      greenConvDeriv2_tendsto_atBot_of_source_tendsto
        (c := c) (lam := lam) hlam hRcont hRbound hRlim
/-- Pointwise continuity of the whole-line Green convolution with respect to
uniformly bounded pointwise source convergence.  This is the DCT bridge used to
thread a Rothe-limit Green representation from the per-step representations. -/
theorem greenConv_tendsto_of_source_tendsto_of_uniform_bound
    {c lam : ℝ} (hlam : 0 < lam) {Rs : ℕ → ℝ → ℝ} {R : ℝ → ℝ} {B : ℝ}
    (hRs_cont : ∀ n, Continuous (Rs n))
    (hR_cont : Continuous R)
    (hRs_bound : ∀ n y, |Rs n y| ≤ B)
    (hR_bound : ∀ y, |R y| ≤ B)
    (hRs_lim : ∀ y, Tendsto (fun n : ℕ => Rs n y) atTop (𝓝 (R y))) :
    ∀ x, Tendsto (fun n : ℕ => greenConv c lam (Rs n) x) atTop
      (𝓝 (greenConv c lam R x)) := by
  intro x
  let F : ℕ → ℝ → ℝ := fun n t => greenKernel c lam (-t) * Rs n (x + t)
  let G : ℝ → ℝ := fun t => greenKernel c lam (-t) * R (x + t)
  let bound : ℝ → ℝ := fun t => |greenKernel c lam (-t)| * B
  have hB_nonneg : 0 ≤ B := le_trans (abs_nonneg (R 0)) (hR_bound 0)
  have hbound_int : Integrable bound := by
    have hK : Integrable (fun t => |greenKernel c lam (-t)|) :=
      ((greenKernel_integrable (c := c) hlam).abs).comp_neg
    simpa [bound] using hK.mul_const B
  have hF_meas :
      ∀ᶠ n : ℕ in atTop, AEStronglyMeasurable (F n) volume := by
    refine Eventually.of_forall ?_
    intro n
    exact ((greenKernel_continuous (c := c) (lam := lam)).comp
        (continuous_neg.comp continuous_id) |>.mul
      ((hRs_cont n).comp (continuous_const.add continuous_id))).aestronglyMeasurable
  have h_bound :
      ∀ᶠ n : ℕ in atTop, ∀ᵐ t ∂volume, ‖F n t‖ ≤ bound t := by
    refine Eventually.of_forall ?_
    intro n
    refine Eventually.of_forall ?_
    intro t
    dsimp [F, bound]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hRs_bound n (x + t)) (abs_nonneg _)
  have h_lim :
      ∀ᵐ t ∂volume, Tendsto (fun n : ℕ => F n t) atTop (𝓝 (G t)) := by
    refine Eventually.of_forall ?_
    intro t
    exact (hRs_lim (x + t)).const_mul (greenKernel c lam (-t))
  have hInt_tendsto :
      Tendsto (fun n : ℕ => ∫ t, F n t) atTop (𝓝 (∫ t, G t)) :=
    MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (l := atTop) (F := F) (f := G)
      bound hF_meas h_bound hbound_int h_lim
  have hseq :
      (fun n : ℕ => ∫ t, F n t)
        = fun n : ℕ => greenConv c lam (Rs n) x := by
    funext n
    exact (greenConv_eq_translated_integral_of_bounded
      (c := c) (lam := lam) hlam (hRs_cont n) (hRs_bound n) x).symm
  have htarget : (∫ t, G t) = greenConv c lam R x := by
    exact (greenConv_eq_translated_integral_of_bounded
      (c := c) (lam := lam) hlam hR_cont hR_bound x).symm
  simpa [hseq, htarget] using hInt_tendsto
theorem greenConv_tendsto_of_source_locallyUniform_of_uniform_bound
    {c lam : ℝ} (hlam : 0 < lam) {Rs : ℕ → ℝ → ℝ} {R : ℝ → ℝ} {B : ℝ}
    (hRs_cont : ∀ n, Continuous (Rs n))
    (hR_cont : Continuous R)
    (hRs_bound : ∀ n y, |Rs n y| ≤ B)
    (hR_bound : ∀ y, |R y| ≤ B)
    (hRs_lim : LocallyUniformConverges Rs R) :
    ∀ x, Tendsto (fun n : ℕ => greenConv c lam (Rs n) x) atTop
      (𝓝 (greenConv c lam R x)) :=
  greenConv_tendsto_of_source_tendsto_of_uniform_bound
    (c := c) (lam := lam) hlam hRs_cont hR_cont hRs_bound hR_bound
    (fun y => hRs_lim.tendsto_at y)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real
noncomputable section
namespace Chemotaxis.Paper1
/-- Lower-pinned trap wrapper for the pointwise lower-bound theorem. -/
theorem PaperLocalFixedStepData.deriv_abs_le_mul_self_of_lowerPinned
    {p : CMParams} {c lam M κ κtilde D Λ B : ℝ} {u Z : ℝ → ℝ}
    (hlam : 0 < lam)
    (hrpκ : κ < greenRootPlus c lam)
    (hrmκ : κ < -greenRootMinus c lam)
    (hκ : 0 < κ) (hgap : 0 < κtilde - κ)
    (hD : 0 < D) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (d : PaperLocalFixedStepData p c lam M κ Λ B u Z)
    (hW : InLowerPinnedMonotoneTrap κ M
      (lowerBarrierRaw κ κtilde D) d.fixed.W) :
    ∀ x, |deriv d.fixed.W x| ≤
      paperLowerPinnedStepLogSlopeCoeff c lam κ κtilde D M B *
        d.fixed.W x :=
  d.deriv_abs_le_mul_self_of_lowerBound
    hlam hrpκ hrmκ hκ hgap hD hM hB
      (fun x => plateau_le_of_lowerPinnedRaw hW x)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
namespace Chemotaxis.Paper1
noncomputable section
open Filter Topology MeasureTheory Real Set
theorem frozenChemFlux_deriv_tendsto_atBot_zero_of_profile_tails
    {p : CMParams} {κ M : ℝ} {U : ℝ → ℝ} {L : ℝ}
    (hM : 0 < M)
    (hU : InMonotoneWaveTrapSet κ M U)
    (hU_diff : Differentiable ℝ U)
    (hUlim : Tendsto U atBot (𝓝 L))
    (hVlim : Tendsto (frozenElliptic p U) atBot (𝓝 (L ^ p.γ)))
    (hD1 : Tendsto (fun x => deriv U x) atBot (𝓝 0)) :
    Tendsto
      (fun x => deriv
        (fun y => (U y) ^ p.m * deriv (frozenElliptic p U) y) x)
      atBot (𝓝 0) := by
  have hbare : InMonotoneWaveTrapSet κ M U := hU
  have hUcb : IsCUnifBdd U := hbare.trap.cunif_bdd
  have hUnonneg : ∀ x, 0 ≤ U x := hbare.nonneg
  have hVdiff : ∀ x, DifferentiableAt ℝ (deriv (frozenElliptic p U)) x :=
    fun x => frozenElliptic_deriv_differentiableAt p hUcb hUnonneg x
  have hVderiv_bound : ∀ x, |deriv (frozenElliptic p U) x| ≤ M ^ p.γ := by
    intro x
    calc
      |deriv (frozenElliptic p U) x| ≤ frozenElliptic p U x :=
        frozenElliptic_deriv_abs_le p hUcb hUnonneg x
      _ ≤ M ^ p.γ :=
        frozenElliptic_le_rpow_of_inWaveTrapSet p hM hbare.trap x
  have hMγ_nonneg : 0 ≤ M ^ p.γ := Real.rpow_nonneg hM.le p.γ
  have hD1V :
      Tendsto
        (fun x => deriv U x * deriv (frozenElliptic p U) x)
        atBot (𝓝 0) :=
    tendsto_zero_mul_of_bounded_right_atBot hMγ_nonneg hVderiv_bound hD1
  have hm1_nonneg : 0 ≤ p.m - 1 := by linarith [p.hm]
  have hpow_m1 :
      Tendsto (fun x => (U x) ^ (p.m - 1)) atBot
        (𝓝 (L ^ (p.m - 1))) :=
    hUlim.rpow_const (Or.inr hm1_nonneg)
  have hterm1 :
      Tendsto
        (fun x =>
          deriv U x * p.m * (U x) ^ (p.m - 1) *
            deriv (frozenElliptic p U) x)
        atBot (𝓝 0) := by
    have hbase :
        Tendsto
          (fun x =>
            (deriv U x * deriv (frozenElliptic p U) x) *
              (U x) ^ (p.m - 1))
          atBot (𝓝 0) := by
      simpa using hD1V.mul hpow_m1
    have hscaled := hbase.const_mul p.m
    convert hscaled using 1
    · ext x; ring_nf
    · ring_nf
  have hpow_m :
      Tendsto (fun x => (U x) ^ p.m) atBot (𝓝 (L ^ p.m)) :=
    hUlim.rpow_const (Or.inr (le_trans zero_le_one p.hm))
  have hpow_γ :
      Tendsto (fun x => (U x) ^ p.γ) atBot (𝓝 (L ^ p.γ)) :=
    hUlim.rpow_const (Or.inr (le_trans zero_le_one p.hγ))
  have hdiffV :
      Tendsto
        (fun x => frozenElliptic p U x - (U x) ^ p.γ)
        atBot (𝓝 0) := by
    simpa using hVlim.sub hpow_γ
  have hterm2 :
      Tendsto
        (fun x => (U x) ^ p.m *
          (frozenElliptic p U x - (U x) ^ p.γ))
        atBot (𝓝 0) := by
    simpa using hpow_m.mul hdiffV
  have hflux_eq :
      (fun x => deriv
        (fun y => (U y) ^ p.m * deriv (frozenElliptic p U) y) x)
      =
      fun x =>
        deriv U x * p.m * (U x) ^ (p.m - 1) *
            deriv (frozenElliptic p U) x +
          (U x) ^ p.m * (frozenElliptic p U x - (U x) ^ p.γ) := by
    funext x
    have hU_pow_deriv : HasDerivAt (fun y => (U y) ^ p.m)
        (deriv U x * p.m * (U x) ^ (p.m - 1)) x :=
      (hU_diff x).hasDerivAt.rpow_const (Or.inr p.hm)
    have hV'' := frozenElliptic_deriv_deriv_eq p hUcb hUnonneg x
    have hV_deriv : HasDerivAt (deriv (frozenElliptic p U))
        (frozenElliptic p U x - (U x) ^ p.γ) x := by
      exact (hVdiff x).hasDerivAt.congr_deriv hV''
    have hprod := hU_pow_deriv.mul hV_deriv
    have hfun_eq :
        (fun y => (U y) ^ p.m * deriv (frozenElliptic p U) y) =
        (fun y => (U y) ^ p.m) * deriv (frozenElliptic p U) := by
      ext y
      simp [Pi.mul_apply]
    rw [hfun_eq, hprod.deriv]
  simpa [hflux_eq] using hterm1.add hterm2
theorem frozenStationaryFlatAtLeft_of_green_source_tail
    {p : CMParams} {c lam κ M : ℝ} {φ U : ℝ → ℝ}
    (hlam : 0 < lam) (hM : 0 < M)
    (hU : InLowerPinnedMonotoneTrap κ M φ U)
    (hU_diff : Differentiable ℝ U)
    (hsource : FrozenStationaryGreenSourceTail c lam U) :
    FrozenStationaryFlatAtLeft p U := by
  rcases hsource with ⟨R, B, LR, hRcont, hRbound, hRlim, hgreen⟩
  rcases greenConv_profile_deriv_tails_atBot_of_source_tendsto
      (c := c) (lam := lam) hlam hRcont hRbound hRlim hgreen with
    ⟨hD1, hD2⟩
  have hbare : InMonotoneWaveTrapSet κ M U := hU.bare
  have hUlim_green :
      Tendsto (greenConv c lam R) atBot (𝓝 (LR * lam⁻¹)) :=
    greenConv_tendsto_atBot_of_source_tendsto
      (c := c) (lam := lam) hlam hRcont hRbound hRlim
  have hUlim : Tendsto U atBot (𝓝 (LR * lam⁻¹)) := by
    simpa [hgreen] using hUlim_green
  have hVlim :
      Tendsto (frozenElliptic p U) atBot (𝓝 ((LR * lam⁻¹) ^ p.γ)) :=
    frozenElliptic_tendsto_atBot_of_profile_tendsto p
      hbare.trap.cunif_bdd hbare.nonneg hUlim
  exact
    ⟨hD2, hD1,
      frozenChemFlux_deriv_tendsto_atBot_zero_of_profile_tails
        (p := p) (κ := κ) (M := M) (U := U)
        (L := LR * lam⁻¹)
        hM hU.bare hU_diff hUlim hVlim hD1⟩
end
end Chemotaxis.Paper1
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real
noncomputable section
namespace Chemotaxis.Paper1
theorem paper1PositivePlateauFloor_pos
    (p : CMParams) (hχ : p.χ < (1 / 2 : ℝ)) :
    0 < paper1PositivePlateauFloor p := by
  unfold paper1PositivePlateauFloor
  have hden : 0 < 1 - p.χ := by linarith
  apply lt_min one_pos
  exact div_pos (by linarith) (by positivity)
/-- Choose the lower-barrier coefficient far enough past the Lemma 4.2
threshold that its entire plateau lies below the positive constant-floor
budget. -/
theorem exists_positivePlateau_D
    (p : CMParams) {c κ κtilde : ℝ}
    (hχhalf : p.χ < (1 / 2 : ℝ))
    (hκ : 0 < κ) (hgap : 0 < κtilde - κ) :
    ∃ D : ℝ,
      1 ≤ D ∧
      paperDMin p.χ (MChi p) κ κtilde p.m p.γ c < D ∧
      ∀ x, lowerBarrierPlateau κ κtilde D x ≤
        paper1PositivePlateauFloor p := by
  let B : ℝ := max 1 (paperDMin p.χ (MChi p) κ κtilde p.m p.γ c)
  obtain ⟨D, hDB, htail⟩ :=
    exists_D_gt_with_exp_xplus_le
      (B := B) hκ hgap (paper1PositivePlateauFloor_pos p hχhalf)
  have hD1 : 1 ≤ D :=
    (le_max_left 1 _).trans hDB.le
  have hDmin :
      paperDMin p.χ (MChi p) κ κtilde p.m p.γ c < D :=
    lt_of_le_of_lt (le_max_right 1 _) hDB
  refine ⟨D, hD1, hDmin, ?_⟩
  intro x
  exact (lowerBarrierPlateau_le_exp_xplus hκ.le
    (lt_of_lt_of_le zero_lt_one hD1).le x).trans htail
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
namespace Chemotaxis.Paper1
noncomputable section
theorem kappa_lt_negativeBranchTailCap
    (p : CMParams) {c : ℝ} (hc : cStarLower p < c) :
    kappa c < negativeBranchTailCap p c := by
  have hc2 : 2 < c := two_lt_of_cStarLower_lt hc
  have hκpos : 0 < kappa c := kappa_pos_of_cStarLower_lt hc
  have hκlt1 : kappa c < 1 := kappa_lt_one_of_two_lt hc2
  have hcoeff : (1 : ℝ) < 1 + p.α := by linarith [p.hα]
  have hleft : kappa c < (1 + p.α) * kappa c := by
    calc
      kappa c = (1 : ℝ) * kappa c := by ring
      _ < (1 + p.α) * kappa c :=
        mul_lt_mul_of_pos_right hcoeff hκpos
  have hmk : kappa c ≤ p.m * kappa c := by
    calc
      kappa c = (1 : ℝ) * kappa c := by ring
      _ ≤ p.m * kappa c :=
        mul_le_mul_of_nonneg_right p.hm hκpos.le
  have hmid : kappa c < p.m * kappa c + 1 / 2 := by linarith
  simpa [negativeBranchTailCap] using lt_min hleft (lt_min hmid hκlt1)
/-- Negative Lemma 4.2 conditions at the exact headline tail endpoint. -/
theorem negativePaperLemma42ExactConditions_of_branchCap
    (p : CMParams) {c : ℝ}
    (hα : p.α ≤ p.m + p.γ - 1) (hχ : p.χ ≤ 0)
    (hc : cStarLower p < c) :
    PaperLemma42ExactConditions p c (kappa c)
      (negativeBranchTailCap p c) 1 :=
  { hκ0 := kappa_pos_of_cStarLower_lt hc
    hκ1 := kappa_lt_one_of_two_lt (two_lt_of_cStarLower_lt hc)
    hgap := kappa_lt_negativeBranchTailCap p hc
    hrange := by simp [negativeBranchTailCap]
    hM := le_rfl
    hc := (kappa_add_inv_eq_of_two_lt (two_lt_of_cStarLower_lt hc)).symm
    hχ := hχ
    hα_le := hα }
end
end Chemotaxis.Paper1
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real
noncomputable section
namespace Chemotaxis.Paper1
/-- Abstract same-right-hand-side comparison for the paper implicit step. -/
theorem paperImplicitStep_same_rhs_le_of_quasiMonotone_tailfree
    {p : CMParams} {c lam Cmono E Q : ℝ}
    {u Z A B : ℝ → ℝ}
    (hlam : 0 < lam)
    (hsmall : (1 / lam) * Cmono < 1)
    (hE : 0 ≤ E)
    (hstepA : ∀ x,
      paperImplicitStepOp p c (1 / lam) u A x = Z x)
    (hstepB : ∀ x,
      paperImplicitStepOp p c (1 / lam) u B x = Z x)
    (hf2 : ContDiff ℝ 2 (fun x => A x - B x))
    (hfbound : ∀ x, A x - B x ≤ Q)
    (hop_approx : ∀ eta, 0 < eta → ∀ x₀,
      0 < A x₀ - B x₀ →
      |deriv (fun x => A x - B x) x₀| < eta →
      deriv (deriv (fun x => A x - B x)) x₀ < eta →
      paperWaveOperator p c u A x₀ - paperWaveOperator p c u B x₀ ≤
        Cmono * (A x₀ - B x₀) + E * eta) :
    ∀ x, A x ≤ B x := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x₁, hx₁⟩ := hcon
  have hfpos : 0 < A x₁ - B x₁ := sub_pos.mpr hx₁
  have hClam : Cmono < lam := by
    have hmul := mul_lt_mul_of_pos_left hsmall hlam
    have hlamne : lam ≠ 0 := ne_of_gt hlam
    field_simp [hlamne] at hmul
    linarith
  let eta : ℝ :=
    (lam - Cmono) * (A x₁ - B x₁) / (4 * (E + 1))
  have heta : 0 < eta := by
    dsimp [eta]
    exact div_pos (mul_pos (sub_pos.mpr hClam) hfpos)
      (mul_pos (by norm_num) (by linarith))
  obtain ⟨x₀, hfvalue, hfSlope, hfSecond⟩ :=
    exists_approx_positive_max_deriv_data_of_upperBound
      (f := fun x => A x - B x) (A := Q) (eta := eta) (x₁ := x₁)
      hf2 hfbound hfpos heta
  have hfpos₀ : 0 < A x₀ - B x₀ := by
    linarith
  have hop := hop_approx eta heta x₀ hfpos₀ hfSlope hfSecond
  have hA := hstepA x₀
  have hB := hstepB x₀
  simp only [paperImplicitStepOp_apply] at hA hB
  have hlamne : lam ≠ 0 := ne_of_gt hlam
  have hoperatorEq :
      lam * (A x₀ - B x₀) =
        paperWaveOperator p c u A x₀ - paperWaveOperator p c u B x₀ := by
    have hrel :
        A x₀ - B x₀ =
          (1 / lam) *
            (paperWaveOperator p c u A x₀ -
              paperWaveOperator p c u B x₀) := by
      linarith
    calc
      lam * (A x₀ - B x₀) =
          lam * ((1 / lam) *
            (paperWaveOperator p c u A x₀ -
              paperWaveOperator p c u B x₀)) := by rw [hrel]
      _ = paperWaveOperator p c u A x₀ -
          paperWaveOperator p c u B x₀ := by field_simp [hlamne]
  have hgap_le :
      (lam - Cmono) * (A x₀ - B x₀) ≤ E * eta := by
    linarith [hop, hoperatorEq]
  have hEeta :
      E * eta < (lam - Cmono) * (A x₁ - B x₁) / 4 := by
    dsimp [eta]
    have hE1 : E < E + 1 := by linarith
    have hbase : 0 < (lam - Cmono) * (A x₁ - B x₁) :=
      mul_pos (sub_pos.mpr hClam) hfpos
    have hden : 0 < 4 * (E + 1) :=
      mul_pos (by norm_num) (by linarith)
    have hscaled :
        E * ((lam - Cmono) * (A x₁ - B x₁)) <
          (E + 1) * ((lam - Cmono) * (A x₁ - B x₁)) :=
      mul_lt_mul_of_pos_right hE1 hbase
    calc
      E * ((lam - Cmono) * (A x₁ - B x₁) / (4 * (E + 1))) =
          (E * ((lam - Cmono) * (A x₁ - B x₁))) /
            (4 * (E + 1)) := by ring
      _ < ((E + 1) * ((lam - Cmono) * (A x₁ - B x₁))) /
          (4 * (E + 1)) := (div_lt_div_iff_of_pos_right hden).2 hscaled
      _ = (lam - Cmono) * (A x₁ - B x₁) / 4 := by
        field_simp [ne_of_gt (show 0 < E + 1 by linarith)]
  have hfscaled :
      (lam - Cmono) * ((A x₁ - B x₁) / 2) <
        (lam - Cmono) * (A x₀ - B x₀) :=
    mul_lt_mul_of_pos_left hfvalue (sub_pos.mpr hClam)
  have hbase : 0 < (lam - Cmono) * (A x₁ - B x₁) :=
    mul_pos (sub_pos.mpr hClam) hfpos
  have hquarter :
      (lam - Cmono) * (A x₁ - B x₁) / 4 <
        (lam - Cmono) * ((A x₁ - B x₁) / 2) := by
    calc
      (lam - Cmono) * (A x₁ - B x₁) / 4 <
          (lam - Cmono) * (A x₁ - B x₁) / 2 := by linarith
      _ = (lam - Cmono) * ((A x₁ - B x₁) / 2) := by ring
  exact (not_lt_of_ge hgap_le)
    (lt_trans (lt_trans hEeta hquarter) hfscaled)
/-- Two lower-pinned smooth paper steps with the same old iterate coincide.
The logarithmic slope is required only for the lower profile in each one-sided
comparison; applying the theorem in both directions yields equality. -/
theorem paperImplicitStep_unique_of_pinned_smooth
    {p : CMParams} {c lam M κ Cmono K : ℝ}
    {u Z W₁ W₂ : ℝ → ℝ}
    (hlam : 0 < lam) (hM : 0 < M)
    (hu : InMonotoneWaveTrapSet κ M u)
    (hbox : PaperFrozenEllipticSourceBox p κ M)
    (hχ : p.χ ≤ 0)
    (hsmall : (1 / lam) * Cmono < 1)
    (hCmono :
      reactionLip p.α M
          + (-p.χ) * (M ^ p.γ) * rpowLip p.m M
          + ((-p.χ) * p.m * (M ^ p.γ) * K *
              (p.m - 1) * M ^ (p.m - 1)) ≤ Cmono)
    (hK : 0 ≤ K)
    (hstep₁ : ∀ x, paperImplicitStepOp p c (1 / lam) u W₁ x = Z x)
    (hstep₂ : ∀ x, paperImplicitStepOp p c (1 / lam) u W₂ x = Z x)
    (hW₁2 : ContDiff ℝ 2 W₁) (hW₂2 : ContDiff ℝ 2 W₂)
    (hW₁range : ∀ x, W₁ x ∈ Set.Icc (0 : ℝ) M)
    (hW₂range : ∀ x, W₂ x ∈ Set.Icc (0 : ℝ) M)
    (hW₁log : ∀ x, |deriv W₁ x| ≤ K * W₁ x)
    (hW₂log : ∀ x, |deriv W₂ x| ≤ K * W₂ x) :
    W₁ = W₂ := by
  have oneSide : ∀ (A C : ℝ → ℝ),
      (∀ x, paperImplicitStepOp p c (1 / lam) u A x = Z x) →
      (∀ x, paperImplicitStepOp p c (1 / lam) u C x = Z x) →
      ContDiff ℝ 2 A → ContDiff ℝ 2 C →
      (∀ x, A x ∈ Set.Icc (0 : ℝ) M) →
      (∀ x, C x ∈ Set.Icc (0 : ℝ) M) →
      (∀ x, |deriv C x| ≤ K * C x) →
      ∀ x, A x ≤ C x := by
    intro A C hstepA hstepC hA2 hC2 hArange hCrange hClog
    let Ccross : ℝ :=
      (-p.χ) * p.m * (M ^ p.γ) * K *
        (p.m - 1) * M ^ (p.m - 1)
    let Ecross : ℝ :=
      (-p.χ) * p.m * (M ^ p.γ) * M ^ (p.m - 1)
    let E : ℝ := 1 + |c| + Ecross
    have hE0 : 0 ≤ E := by
      dsimp [E, Ecross]
      have hm0 : 0 ≤ p.m := le_trans zero_le_one p.hm
      have hnegχ : 0 ≤ -p.χ := neg_nonneg.mpr hχ
      have hpγ : 0 ≤ M ^ p.γ := Real.rpow_nonneg hM.le _
      have hpm : 0 ≤ M ^ (p.m - 1) := Real.rpow_nonneg hM.le _
      have ht : 0 ≤ (-p.χ) * p.m * M ^ p.γ * M ^ (p.m - 1) := by
        exact mul_nonneg (mul_nonneg (mul_nonneg hnegχ hm0) hpγ) hpm
      linarith [abs_nonneg c]
    have hf2 : ContDiff ℝ 2 (fun x => A x - C x) := hA2.sub hC2
    have hfbound : ∀ x, A x - C x ≤ M := by
      intro x
      linarith [(hArange x).2, (hCrange x).1]
    have hop : ∀ eta, 0 < eta → ∀ x₀,
        0 < A x₀ - C x₀ →
        |deriv (fun x => A x - C x) x₀| < eta →
        deriv (deriv (fun x => A x - C x)) x₀ < eta →
        paperWaveOperator p c u A x₀ - paperWaveOperator p c u C x₀ ≤
          Cmono * (A x₀ - C x₀) + E * eta := by
      intro eta heta x₀ hcontact hfSlope hfSecond
      have hCA : C x₀ ≤ A x₀ := by linarith
      have hslope : |deriv A x₀ - deriv C x₀| ≤ eta := by
        have heq : deriv (fun x => A x - C x) x₀ =
            deriv A x₀ - deriv C x₀ :=
          deriv_sub (hA2.differentiable (by norm_num) x₀)
            (hC2.differentiable (by norm_num) x₀)
        rw [heq] at hfSlope
        exact hfSlope.le
      have hsecond :
          iteratedDeriv 2 A x₀ - iteratedDeriv 2 C x₀ ≤ eta := by
        have heq : deriv (deriv (fun x => A x - C x)) x₀ =
            iteratedDeriv 2 A x₀ - iteratedDeriv 2 C x₀ := by
          calc
            deriv (deriv (fun x => A x - C x)) x₀ =
                iteratedDeriv 2 (fun x => A x - C x) x₀ := by
              simp [iteratedDeriv_succ, iteratedDeriv_zero]
            _ = iteratedDeriv 2 A x₀ - iteratedDeriv 2 C x₀ :=
              iteratedDeriv_fun_sub hA2.contDiffAt hC2.contDiffAt
        rw [heq] at hfSecond
        exact hfSecond.le
      have hcross :
          (-p.χ) * p.m * (A x₀) ^ (p.m - 1) *
                deriv (frozenElliptic p u) x₀ * deriv A x₀
            - (-p.χ) * p.m * (C x₀) ^ (p.m - 1) *
                deriv (frozenElliptic p u) x₀ * deriv C x₀ ≤
          Ccross * (A x₀ - C x₀) + Ecross * eta := by
        simpa [Ccross, Ecross] using
          paperCrossGradient_diff_le_of_lower_log_slope
            (p := p) (a := -p.χ) (M := M) (BVd := M ^ p.γ)
            (K := K) (eta := eta) (u := u) (A := A) (B := C) (x₀ := x₀)
            rfl hχ hM (Real.rpow_nonneg hM.le _) hK
            (hCrange x₀).1 hCA (hArange x₀).2
            (hbox.deriv_abs_le u hu x₀) (hClog x₀) hslope
      have hop0 := paperWaveOperator_diff_le_of_approx_contact
        (p := p) (c := c) (a := -p.χ) (M := M) (BV := M ^ p.γ)
        (Ccross := Ccross) (Ecross := Ecross) (eta := eta)
        (u := u) (A := A) (W := C) (x₀ := x₀)
        rfl hχ hM.le (hArange x₀) (hCrange x₀) hCA
        (hbox.value_nonneg u hu x₀) (hbox.value_le u hu x₀)
        hsecond hslope hcross
      dsimp [Ccross, Ecross, E] at hop0 ⊢
      nlinarith [hop0, hCmono]
    exact paperImplicitStep_same_rhs_le_of_quasiMonotone_tailfree
      (p := p) (c := c) (lam := lam) (Cmono := Cmono)
      (E := E) (Q := M) (u := u) (Z := Z) (A := A) (B := C)
      hlam hsmall hE0 hstepA hstepC hf2 hfbound hop
  apply funext
  intro x
  exact le_antisymm
    (oneSide W₁ W₂ hstep₁ hstep₂ hW₁2 hW₂2
      hW₁range hW₂range hW₂log x)
    (oneSide W₂ W₁ hstep₂ hstep₁ hW₂2 hW₁2
      hW₂range hW₁range hW₁log x)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology Set Real
noncomputable section
namespace Chemotaxis.Paper1
/-- Cross-frozen gradient increment with no sign assumption on the
coefficient.  The cost is the absolute coefficient. -/
theorem paperCrossGradient_diff_le_of_lower_log_slope_abs
    {p : CMParams} {a M BVd K eta : ℝ}
    {u A B : ℝ → ℝ} {x₀ : ℝ}
    (hM : 0 < M) (hBVd : 0 ≤ BVd) (hK : 0 ≤ K)
    (hB0 : 0 ≤ B x₀) (hBA : B x₀ ≤ A x₀) (hAM : A x₀ ≤ M)
    (hVpabs : |deriv (frozenElliptic p u) x₀| ≤ BVd)
    (hBderiv : |deriv B x₀| ≤ K * B x₀)
    (hslope : |deriv A x₀ - deriv B x₀| ≤ eta) :
    a * p.m * (A x₀) ^ (p.m - 1) *
          deriv (frozenElliptic p u) x₀ * deriv A x₀
      - a * p.m * (B x₀) ^ (p.m - 1) *
          deriv (frozenElliptic p u) x₀ * deriv B x₀ ≤
      (|a| * p.m * BVd * K * (p.m - 1) * M ^ (p.m - 1)) *
          (A x₀ - B x₀)
        + (|a| * p.m * BVd * M ^ (p.m - 1)) * eta := by
  let r : ℝ := p.m - 1
  let ds : ℝ := deriv A x₀ - deriv B x₀
  have hm0 : 0 ≤ p.m := le_trans zero_le_one p.hm
  have hr0 : 0 ≤ r := by dsimp [r]; linarith [p.hm]
  have hA0 : 0 ≤ A x₀ := le_trans hB0 hBA
  have hgap : 0 ≤ A x₀ - B x₀ := sub_nonneg.mpr hBA
  have hAr0 : 0 ≤ (A x₀) ^ r := Real.rpow_nonneg hA0 r
  have hpowmono : (B x₀) ^ r ≤ (A x₀) ^ r :=
    Real.rpow_le_rpow hB0 hBA hr0
  have hpowdiff0 : 0 ≤ (A x₀) ^ r - (B x₀) ^ r :=
    sub_nonneg.mpr hpowmono
  have hArM : (A x₀) ^ r ≤ M ^ r :=
    Real.rpow_le_rpow hA0 hAM hr0
  have hweighted :
      B x₀ * ((A x₀) ^ r - (B x₀) ^ r) ≤
        r * M ^ r * (A x₀ - B x₀) :=
    lower_weighted_rpow_increment_le hr0 hM hB0 hBA hAM
  have hds : |ds| ≤ eta := by simpa [ds] using hslope
  have hKabs :
      |a * p.m * deriv (frozenElliptic p u) x₀| ≤
        |a| * p.m * BVd := by
    rw [abs_mul, abs_mul, abs_of_nonneg hm0]
    exact mul_le_mul_of_nonneg_left hVpabs
      (mul_nonneg (abs_nonneg a) hm0)
  have hsplit :
      (A x₀) ^ r * deriv A x₀ - (B x₀) ^ r * deriv B x₀ =
        ((A x₀) ^ r - (B x₀) ^ r) * deriv B x₀ +
          (A x₀) ^ r * ds := by
    dsimp [ds]
    ring
  have hterm1 :
      |((A x₀) ^ r - (B x₀) ^ r) * deriv B x₀| ≤
        K * r * M ^ r * (A x₀ - B x₀) := by
    rw [abs_mul, abs_of_nonneg hpowdiff0]
    calc
      ((A x₀) ^ r - (B x₀) ^ r) * |deriv B x₀| ≤
          ((A x₀) ^ r - (B x₀) ^ r) * (K * B x₀) :=
        mul_le_mul_of_nonneg_left hBderiv hpowdiff0
      _ = K * (B x₀ * ((A x₀) ^ r - (B x₀) ^ r)) := by ring
      _ ≤ K * (r * M ^ r * (A x₀ - B x₀)) :=
        mul_le_mul_of_nonneg_left hweighted hK
      _ = K * r * M ^ r * (A x₀ - B x₀) := by ring
  have hterm2 : |(A x₀) ^ r * ds| ≤ M ^ r * eta := by
    rw [abs_mul, abs_of_nonneg hAr0]
    exact mul_le_mul hArM hds (abs_nonneg ds)
      (Real.rpow_nonneg hM.le r)
  have hbracket :
      |(A x₀) ^ r * deriv A x₀ - (B x₀) ^ r * deriv B x₀| ≤
        K * r * M ^ r * (A x₀ - B x₀) + M ^ r * eta := by
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
  calc
    a * p.m * (A x₀) ^ r * deriv (frozenElliptic p u) x₀ * deriv A x₀
        - a * p.m * (B x₀) ^ r * deriv (frozenElliptic p u) x₀ * deriv B x₀ =
      (a * p.m * deriv (frozenElliptic p u) x₀) *
        ((A x₀) ^ r * deriv A x₀ - (B x₀) ^ r * deriv B x₀) := by
          ring
    _ ≤ |(a * p.m * deriv (frozenElliptic p u) x₀) *
        ((A x₀) ^ r * deriv A x₀ - (B x₀) ^ r * deriv B x₀)| :=
      le_abs_self _
    _ = |a * p.m * deriv (frozenElliptic p u) x₀| *
        |(A x₀) ^ r * deriv A x₀ - (B x₀) ^ r * deriv B x₀| :=
      abs_mul _ _
    _ ≤ (|a| * p.m * BVd) *
        (K * r * M ^ r * (A x₀ - B x₀) + M ^ r * eta) :=
      mul_le_mul hKabs hbracket (abs_nonneg _)
        (mul_nonneg (mul_nonneg (abs_nonneg a) hm0) hBVd)
    _ = (|a| * p.m * BVd * K * (p.m - 1) * M ^ (p.m - 1)) *
          (A x₀ - B x₀)
        + (|a| * p.m * BVd * M ^ (p.m - 1)) * eta := by
      dsimp [r]
      ring
/-- Error-tolerant paper-operator ledger with no sign assumption on `chi`.
Both algebraic cross-frozen terms are bounded by absolute Lipschitz costs. -/
theorem paperWaveOperator_diff_le_abs_of_approx_contact
    {p : CMParams} {c a M BV Ccross Ecross eta : ℝ}
    {u A W : ℝ → ℝ} {x₀ : ℝ}
    (ha : a = -p.χ) (hM : 0 ≤ M)
    (hAmem : A x₀ ∈ Set.Icc (0 : ℝ) M)
    (hWmem : W x₀ ∈ Set.Icc (0 : ℝ) M)
    (hWA : W x₀ ≤ A x₀)
    (hVnonneg : 0 ≤ frozenElliptic p u x₀)
    (hVbound : frozenElliptic p u x₀ ≤ BV)
    (hsecond : iteratedDeriv 2 A x₀ - iteratedDeriv 2 W x₀ ≤ eta)
    (hslope : |deriv A x₀ - deriv W x₀| ≤ eta)
    (hcross :
      a * p.m * (A x₀) ^ (p.m - 1) *
            deriv (frozenElliptic p u) x₀ * deriv A x₀
        - a * p.m * (W x₀) ^ (p.m - 1) *
            deriv (frozenElliptic p u) x₀ * deriv W x₀ ≤
      Ccross * (A x₀ - W x₀) + Ecross * eta) :
    paperWaveOperator p c u A x₀ - paperWaveOperator p c u W x₀ ≤
      (reactionLip p.α M + |a| * BV * rpowLip p.m M +
          |a| * rpowLip (p.m + p.γ) M + Ccross) *
          (A x₀ - W x₀)
        + (1 + |c| + Ecross) * eta := by
  have hgap : 0 ≤ A x₀ - W x₀ := sub_nonneg.mpr hWA
  have hV0 : 0 ≤ BV := le_trans hVnonneg hVbound
  have hVabs : |frozenElliptic p u x₀| ≤ BV := by
    rw [abs_of_nonneg hVnonneg]
    exact hVbound
  have hrxn :
      reactionFun p.α (A x₀) - reactionFun p.α (W x₀) ≤
        reactionLip p.α M * (A x₀ - W x₀) := by
    have habs := reaction_increment_abs_le p.hα hM hWmem hAmem
    have hle := le_abs_self
      (reactionFun p.α (A x₀) - reactionFun p.α (W x₀))
    rw [abs_of_nonneg hgap] at habs
    linarith
  have hpowm :
      (A x₀) ^ p.m - (W x₀) ^ p.m ≤
        rpowLip p.m M * (A x₀ - W x₀) :=
    rpow_increment_le_rpowLip p.hm hM hWmem hAmem hWA
  have hpowm0 : 0 ≤ (A x₀) ^ p.m - (W x₀) ^ p.m :=
    sub_nonneg.mpr
      (Real.rpow_le_rpow hWmem.1 hWA (le_trans zero_le_one p.hm))
  have hVterm :
      a * (A x₀) ^ p.m * frozenElliptic p u x₀ -
          a * (W x₀) ^ p.m * frozenElliptic p u x₀ ≤
        |a| * BV * rpowLip p.m M * (A x₀ - W x₀) := by
    calc
      a * (A x₀) ^ p.m * frozenElliptic p u x₀ -
          a * (W x₀) ^ p.m * frozenElliptic p u x₀ =
        a * ((A x₀) ^ p.m - (W x₀) ^ p.m) *
          frozenElliptic p u x₀ := by ring
      _ ≤ |a * ((A x₀) ^ p.m - (W x₀) ^ p.m) *
          frozenElliptic p u x₀| := le_abs_self _
      _ = |a| * ((A x₀) ^ p.m - (W x₀) ^ p.m) *
          |frozenElliptic p u x₀| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hpowm0]
      _ ≤ |a| * (rpowLip p.m M * (A x₀ - W x₀)) * BV := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hpowm (abs_nonneg a)) hVabs
          (abs_nonneg _) (mul_nonneg (abs_nonneg a)
            (mul_nonneg (rpowLip_nonneg p.hm hM) hgap))
      _ = |a| * BV * rpowLip p.m M * (A x₀ - W x₀) := by ring
  have hmg : 1 ≤ p.m + p.γ := by linarith [p.hm, p.hγ]
  have hpowmg :
      (A x₀) ^ (p.m + p.γ) - (W x₀) ^ (p.m + p.γ) ≤
        rpowLip (p.m + p.γ) M * (A x₀ - W x₀) :=
    rpow_increment_le_rpowLip hmg hM hWmem hAmem hWA
  have hpowmg0 : 0 ≤
      (A x₀) ^ (p.m + p.γ) - (W x₀) ^ (p.m + p.γ) :=
    sub_nonneg.mpr
      (Real.rpow_le_rpow hWmem.1 hWA (le_trans zero_le_one hmg))
  have hdiag :
      -a * (A x₀) ^ (p.m + p.γ) -
          (-a * (W x₀) ^ (p.m + p.γ)) ≤
        |a| * rpowLip (p.m + p.γ) M * (A x₀ - W x₀) := by
    calc
      -a * (A x₀) ^ (p.m + p.γ) -
          (-a * (W x₀) ^ (p.m + p.γ)) =
        -a * ((A x₀) ^ (p.m + p.γ) -
          (W x₀) ^ (p.m + p.γ)) := by ring
      _ ≤ |-a * ((A x₀) ^ (p.m + p.γ) -
          (W x₀) ^ (p.m + p.γ))| := le_abs_self _
      _ = |a| * ((A x₀) ^ (p.m + p.γ) -
          (W x₀) ^ (p.m + p.γ)) := by
        rw [abs_mul, abs_neg, abs_of_nonneg hpowmg0]
      _ ≤ |a| * (rpowLip (p.m + p.γ) M * (A x₀ - W x₀)) :=
        mul_le_mul_of_nonneg_left hpowmg (abs_nonneg a)
      _ = |a| * rpowLip (p.m + p.γ) M * (A x₀ - W x₀) := by ring
  have hcSlope :
      c * deriv A x₀ - c * deriv W x₀ ≤ |c| * eta := by
    calc
      c * deriv A x₀ - c * deriv W x₀ =
          c * (deriv A x₀ - deriv W x₀) := by ring
      _ ≤ |c * (deriv A x₀ - deriv W x₀)| := le_abs_self _
      _ = |c| * |deriv A x₀ - deriv W x₀| := abs_mul _ _
      _ ≤ |c| * eta :=
        mul_le_mul_of_nonneg_left hslope (abs_nonneg c)
  rw [paperWaveOperator_eq_derivative_expansion p ha hAmem.1,
    paperWaveOperator_eq_derivative_expansion p ha hWmem.1]
  nlinarith [hrxn, hVterm, hdiag, hcSlope, hsecond, hcross]
/-- With the canonical affine source radius, the positive comparison cost is
little-o of the implicit resolvent parameter. -/
theorem paperPositivePinnedStepCmono_large_source_tendsto_zero
    (p : CMParams) (c M κ κtilde D C : ℝ) :
    Tendsto
      (fun lam : ℝ =>
        (1 / lam) * paperPositivePinnedStepCmono p M
          (paperLowerPinnedStepLogSlopeCoeff c lam κ κtilde D M
            (2 * (C + lam))))
      atTop (nhds 0) := by
  let A : ℝ :=
    reactionLip p.α M
      + |p.χ| * M ^ p.γ * rpowLip p.m M
      + |p.χ| * rpowLip (p.m + p.γ) M
  let Q : ℝ :=
    |p.χ| * p.m * M ^ p.γ * (p.m - 1) * M ^ (p.m - 1)
  let R : ℝ := lowerPinnedBarrierRatio κ κtilde D M
  have hCdiv : Tendsto (fun lam : ℝ => C / lam) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hBdiv : Tendsto
      (fun lam : ℝ => (2 * (C + lam)) / lam) atTop (nhds 2) := by
    have hone : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (nhds 1) :=
      tendsto_const_nhds
    have h := (hCdiv.add hone).const_mul 2
    have h' : Tendsto (fun lam : ℝ => 2 * (C / lam + 1))
        atTop (nhds 2) := by simpa using h
    refine h'.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    field_simp [ne_of_gt hlam]
  have hmassB : Tendsto
      (fun lam : ℝ =>
        greenWeightedMass1 c lam κ * ((2 * (C + lam)) / lam))
      atTop (nhds 0) := by
    simpa using (greenWeightedMass1_tendsto_zero c κ).mul hBdiv
  have hKdiv : Tendsto
      (fun lam : ℝ =>
        (1 / lam) *
          paperLowerPinnedStepLogSlopeCoeff c lam κ κtilde D M
            (2 * (C + lam)))
      atTop (nhds 0) := by
    have h := hmassB.const_mul R
    have h' : Tendsto
        (fun lam : ℝ =>
          R * (greenWeightedMass1 c lam κ *
            ((2 * (C + lam)) / lam))) atTop (nhds 0) := by
      simpa using h
    refine h'.congr' (Filter.Eventually.of_forall ?_)
    intro lam
    dsimp [R]
    rw [paperLowerPinnedStepLogSlopeCoeff,
      paperStepWeightedDerivCoeff_eq_mass_mul]
    ring
  have hAdiv : Tendsto (fun lam : ℝ => A / lam) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have htotal := hAdiv.add (hKdiv.const_mul Q)
  have htotal' : Tendsto
      (fun lam : ℝ => A / lam + Q * ((1 / lam) *
        paperLowerPinnedStepLogSlopeCoeff c lam κ κtilde D M
          (2 * (C + lam)))) atTop (nhds 0) := by
    simpa using htotal
  refine htotal'.congr' (Filter.Eventually.of_forall ?_)
  intro lam
  dsimp [A, Q]
  unfold paperPositivePinnedStepCmono
  ring
theorem paperPositivePlateauStepCmono_large_source_tendsto_zero
    (p : CMParams) (c M κ κtilde D C : ℝ) :
    Tendsto
      (fun lam : ℝ =>
        (1 / lam) * paperPositivePlateauStepCmono p M
          (paperLowerPinnedStepLogSlopeCoeff c lam κ κtilde D M
            (2 * (C + lam))))
      atTop (nhds 0) := by
  let A : ℝ :=
    reactionLip p.α M
      + |p.χ| * M ^ p.γ * rpowLip p.m M
      + |p.χ| * rpowLip (p.m + p.γ) M
  let Q : ℝ := |p.χ| * p.m * M ^ p.γ * p.m * M ^ (p.m - 1)
  let R : ℝ := lowerPinnedBarrierRatio κ κtilde D M
  have hCdiv : Tendsto (fun lam : ℝ => C / lam) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hBdiv : Tendsto
      (fun lam : ℝ => (2 * (C + lam)) / lam) atTop (nhds 2) := by
    have h := (hCdiv.add
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (nhds 1))).const_mul 2
    have h' : Tendsto (fun lam : ℝ => 2 * (C / lam + 1))
        atTop (nhds 2) := by simpa using h
    refine h'.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    field_simp [ne_of_gt hlam]
  have hmassB : Tendsto
      (fun lam : ℝ => greenWeightedMass1 c lam κ *
        ((2 * (C + lam)) / lam)) atTop (nhds 0) := by
    simpa using (greenWeightedMass1_tendsto_zero c κ).mul hBdiv
  have hKdiv : Tendsto
      (fun lam : ℝ => (1 / lam) *
        paperLowerPinnedStepLogSlopeCoeff c lam κ κtilde D M
          (2 * (C + lam))) atTop (nhds 0) := by
    have h := hmassB.const_mul R
    refine (show Tendsto
      (fun lam : ℝ => R * (greenWeightedMass1 c lam κ *
        ((2 * (C + lam)) / lam))) atTop (nhds 0) by simpa using h).congr'
      (Filter.Eventually.of_forall ?_)
    intro lam
    dsimp [R]
    rw [paperLowerPinnedStepLogSlopeCoeff,
      paperStepWeightedDerivCoeff_eq_mass_mul]
    ring
  have hAdiv : Tendsto (fun lam : ℝ => A / lam) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have htotal := hAdiv.add (hKdiv.const_mul Q)
  refine (show Tendsto
    (fun lam : ℝ => A / lam + Q * ((1 / lam) *
      paperLowerPinnedStepLogSlopeCoeff c lam κ κtilde D M
        (2 * (C + lam)))) atTop (nhds 0) by simpa using htotal).congr'
      (Filter.Eventually.of_forall ?_)
  intro lam
  dsimp [A, Q]
  unfold paperPositivePlateauStepCmono
  ring
/-- Same-right-hand-side uniqueness for positive lower-pinned smooth Green
steps. -/
theorem paperImplicitStep_unique_positive_of_pinned_smooth
    {p : CMParams} {c lam M κ K : ℝ} {u Z W₁ W₂ : ℝ → ℝ}
    (hlam : 0 < lam) (hM : 0 < M) (hu : InWaveTrapSet κ M u)
    (hsmall : (1 / lam) * paperPositivePinnedStepCmono p M K < 1)
    (hK : 0 ≤ K)
    (hstep₁ : ∀ x, paperImplicitStepOp p c (1 / lam) u W₁ x = Z x)
    (hstep₂ : ∀ x, paperImplicitStepOp p c (1 / lam) u W₂ x = Z x)
    (hW₁2 : ContDiff ℝ 2 W₁) (hW₂2 : ContDiff ℝ 2 W₂)
    (hW₁range : ∀ x, W₁ x ∈ Set.Icc (0 : ℝ) M)
    (hW₂range : ∀ x, W₂ x ∈ Set.Icc (0 : ℝ) M)
    (hW₁log : ∀ x, |deriv W₁ x| ≤ K * W₁ x)
    (hW₂log : ∀ x, |deriv W₂ x| ≤ K * W₂ x) : W₁ = W₂ := by
  have oneSide : ∀ (A C : ℝ → ℝ),
      (∀ x, paperImplicitStepOp p c (1 / lam) u A x = Z x) →
      (∀ x, paperImplicitStepOp p c (1 / lam) u C x = Z x) →
      ContDiff ℝ 2 A → ContDiff ℝ 2 C →
      (∀ x, A x ∈ Set.Icc (0 : ℝ) M) →
      (∀ x, C x ∈ Set.Icc (0 : ℝ) M) →
      (∀ x, |deriv C x| ≤ K * C x) → ∀ x, A x ≤ C x := by
    intro A C hstepA hstepC hA2 hC2 hArange hCrange hClog
    let Ccross : ℝ := |p.χ| * p.m * M ^ p.γ * K *
      (p.m - 1) * M ^ (p.m - 1)
    let Ecross : ℝ := |p.χ| * p.m * M ^ p.γ * M ^ (p.m - 1)
    let E : ℝ := 1 + |c| + Ecross
    have hE0 : 0 ≤ E := by
      dsimp [E, Ecross]
      have hm0 : 0 ≤ p.m := le_trans zero_le_one p.hm
      have hγ : 0 ≤ M ^ p.γ := Real.rpow_nonneg hM.le _
      have hm1 : 0 ≤ M ^ (p.m - 1) := Real.rpow_nonneg hM.le _
      positivity
    have hf2 : ContDiff ℝ 2 (fun x => A x - C x) := hA2.sub hC2
    have hfbound : ∀ x, A x - C x ≤ M := by
      intro x
      linarith [(hArange x).2, (hCrange x).1]
    have hop : ∀ eta, 0 < eta → ∀ x₀,
        0 < A x₀ - C x₀ →
        |deriv (fun x => A x - C x) x₀| < eta →
        deriv (deriv (fun x => A x - C x)) x₀ < eta →
        paperWaveOperator p c u A x₀ - paperWaveOperator p c u C x₀ ≤
          paperPositivePinnedStepCmono p M K * (A x₀ - C x₀) + E * eta := by
      intro eta heta x₀ hcontact hfSlope hfSecond
      have hCA : C x₀ ≤ A x₀ := by linarith
      have hslope : |deriv A x₀ - deriv C x₀| ≤ eta := by
        have heq : deriv (fun x => A x - C x) x₀ =
            deriv A x₀ - deriv C x₀ :=
          deriv_sub (hA2.differentiable (by norm_num) x₀)
            (hC2.differentiable (by norm_num) x₀)
        rw [heq] at hfSlope
        exact hfSlope.le
      have hsecond : iteratedDeriv 2 A x₀ - iteratedDeriv 2 C x₀ ≤ eta := by
        have heq : deriv (deriv (fun x => A x - C x)) x₀ =
            iteratedDeriv 2 A x₀ - iteratedDeriv 2 C x₀ := by
          calc
            deriv (deriv (fun x => A x - C x)) x₀ =
                iteratedDeriv 2 (fun x => A x - C x) x₀ := by
              simp [iteratedDeriv_succ, iteratedDeriv_zero]
            _ = iteratedDeriv 2 A x₀ - iteratedDeriv 2 C x₀ :=
              iteratedDeriv_fun_sub hA2.contDiffAt hC2.contDiffAt
        rw [heq] at hfSecond
        exact hfSecond.le
      have hVd : |deriv (frozenElliptic p u) x₀| ≤ M ^ p.γ :=
        (frozenElliptic_deriv_abs_le p hu.cunif_bdd hu.nonneg x₀).trans
          (frozenElliptic_le_rpow_of_inWaveTrapSet p hM hu x₀)
      have hcross :
          (-p.χ) * p.m * (A x₀) ^ (p.m - 1) *
                deriv (frozenElliptic p u) x₀ * deriv A x₀
            - (-p.χ) * p.m * (C x₀) ^ (p.m - 1) *
                deriv (frozenElliptic p u) x₀ * deriv C x₀ ≤
          Ccross * (A x₀ - C x₀) + Ecross * eta := by
        simpa [Ccross, Ecross, abs_neg] using
          paperCrossGradient_diff_le_of_lower_log_slope_abs
            (p := p) (a := -p.χ) (M := M) (BVd := M ^ p.γ)
            (K := K) (eta := eta) (u := u) (A := A) (B := C) (x₀ := x₀)
            hM (Real.rpow_nonneg hM.le _) hK (hCrange x₀).1 hCA
            (hArange x₀).2 hVd (hClog x₀) hslope
      have hop0 := paperWaveOperator_diff_le_abs_of_approx_contact
        (p := p) (c := c) (a := -p.χ) (M := M) (BV := M ^ p.γ)
        (Ccross := Ccross) (Ecross := Ecross) (eta := eta)
        (u := u) (A := A) (W := C) (x₀ := x₀)
        rfl hM.le (hArange x₀) (hCrange x₀) hCA
        (frozenElliptic_nonneg_of_inWaveTrapSet p hu x₀)
        (frozenElliptic_le_rpow_of_inWaveTrapSet p hM hu x₀)
        hsecond hslope hcross
      dsimp [Ccross, Ecross, E, paperPositivePinnedStepCmono] at hop0 ⊢
      simpa [abs_neg] using hop0
    exact paperImplicitStep_same_rhs_le_of_quasiMonotone_tailfree
      (p := p) (c := c) (lam := lam)
      (Cmono := paperPositivePinnedStepCmono p M K)
      (E := E) (Q := M) (u := u) (Z := Z) (A := A) (B := C)
      hlam hsmall hE0 hstepA hstepC hf2 hfbound hop
  funext x
  exact le_antisymm
    (oneSide W₁ W₂ hstep₁ hstep₂ hW₁2 hW₂2 hW₁range hW₂range hW₂log x)
    (oneSide W₂ W₁ hstep₂ hstep₁ hW₂2 hW₁2 hW₂range hW₁range hW₁log x)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Route-independent positive Lemma 4.2 conditions at the headline tail cap.
This is the parameter constructor used by the genuine nonmonotone self-step;
it deliberately does not pass through the inconsistent Route-A package. -/
theorem positiveSelfStepExactConditions_of_branchCap
    (p : CMParams) {c : ℝ}
    (hα : p.α = p.m + p.γ - 1)
    (hχ0 : 0 ≤ p.χ)
    (hχsmall : p.χ < min (1 / 2 : ℝ) (chiStar p))
    (hc : 2 < c) :
    PositivePaperLemma42ExactConditions p c (kappa c)
      (positiveBranchTailCap p c) (MChi p) := by
  have hχhalf : p.χ < (1 / 2 : ℝ) :=
    lt_of_lt_of_le hχsmall (min_le_left _ _)
  have hχ1 : p.χ < 1 := lt_trans hχhalf (by norm_num)
  exact
    { hκ0 := kappa_pos_of_two_lt hc
      hκ1 := kappa_lt_one_of_two_lt hc
      hgap := kappa_lt_positiveBranchTailCap p hc
      hrange := by simp [positiveBranchTailCap]
      hM := one_le_MChi_of_chi_nonneg_lt_one p hχ0 hχ1
      hc := (kappa_add_inv_eq_of_two_lt hc).symm
      hχ_nonneg := hχ0
      hχ_small := hχsmall
      hα_eq := hα }
/-- One sufficiently large whole-line resolvent parameter closes all scalar
budgets of the positive self step. -/
theorem paper1PositiveLocalStepScalarData_exists
    (p : CMParams) {c : ℝ} (D : ℝ)
    (hM : 0 < MChi p) :
    Nonempty (Paper1PositiveLocalStepScalarData p c D) := by
  let M : ℝ := MChi p
  let A : ℝ := |(-p.χ * p.m)| * M ^ (p.m - 1) * M ^ p.γ
  let C : ℝ :=
    1 + |p.χ| * M ^ (p.m - 1) * M ^ p.γ
      + M ^ p.α + |p.χ| * M ^ (p.m + p.γ - 1)
  have hmassT : Tendsto
      (fun lam : ℝ => A * greenWeightedMass1 c lam (kappa c))
      atTop (nhds 0) := by
    simpa [A] using
      (greenWeightedMass1_tendsto_zero c (kappa c)).const_mul A
  have hmass : ∀ᶠ lam in atTop,
      A * greenWeightedMass1 c lam (kappa c) < 1 / 2 :=
    hmassT.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hrp : ∀ᶠ lam in atTop, kappa c < greenRootPlus c lam :=
    (greenRootPlus_tendsto_atTop c).eventually_gt_atTop (kappa c)
  have hrm : ∀ᶠ lam in atTop, kappa c < -greenRootMinus c lam :=
    (neg_greenRootMinus_tendsto_atTop c).eventually_gt_atTop (kappa c)
  have hlamLarge : ∀ᶠ lam : ℝ in atTop, 0 < lam := eventually_gt_atTop 0
  have hpinned : ∀ᶠ lam : ℝ in atTop,
      (1 / lam) * paperPositivePinnedStepCmono p M
        (paperLowerPinnedStepLogSlopeCoeff c lam (kappa c)
          (positiveBranchTailCap p c) D M (2 * (C + lam))) < 1 :=
    (paperPositivePinnedStepCmono_large_source_tendsto_zero
      p c M (kappa c) (positiveBranchTailCap p c) D C).eventually
        (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  have hplateau : ∀ᶠ lam : ℝ in atTop,
      (1 / lam) * paperPositivePlateauStepCmono p M
        (paperLowerPinnedStepLogSlopeCoeff c lam (kappa c)
          (positiveBranchTailCap p c) D M (2 * (C + lam))) < 1 :=
    (paperPositivePlateauStepCmono_large_source_tendsto_zero
      p c M (kappa c) (positiveBranchTailCap p c) D C).eventually
        (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨lam, hmassLam, hrpLam, hrmLam, hlam, hpinnedLam, hplateauLam⟩ :=
    (hmass.and
      (hrp.and (hrm.and (hlamLarge.and (hpinned.and hplateau))))).exists
  let B : ℝ := 2 * (C + lam)
  have hC0 : 0 ≤ C := by
    dsimp [C, M]
    positivity
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hsource :
      A * greenWeightedMass1 c lam (kappa c) * B + C + lam ≤ B := by
    have hmul :
        A * greenWeightedMass1 c lam (kappa c) * B ≤ (1 / 2 : ℝ) * B :=
      mul_le_mul_of_nonneg_right hmassLam.le hB
    dsimp [B]
    nlinarith
  let Λ : ℝ := 2 * (greenDelta c lam)⁻¹ * (B * M)
  have hΛ0 : 0 ≤ Λ := by
    dsimp [Λ]
    exact mul_nonneg
      (mul_nonneg zero_le_two
        (inv_nonneg.mpr (greenDelta_pos (c := c) hlam).le))
      (mul_nonneg hB hM.le)
  refine ⟨{
    lam := lam
    B := B
    Λ := Λ
    hlam := hlam
    hrpκ := hrpLam
    hrmκ := hrmLam
    hB := hB
    hΛ := rfl
    hΛ0 := hΛ0
    pinnedStep_small := by simpa [M, B] using hpinnedLam
    plateauStep_small := by simpa [M, B] using hplateauLam
    sourceScalar := ?_ }⟩
  change A * greenWeightedMass1 c lam (kappa c) * B + C + lam ≤ B
  exact hsource
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Set Topology
noncomputable section
namespace Chemotaxis.Paper1
theorem one_le_paperNegativePinnedOrbitModulus
    {p : CMParams} {c D : ℝ}
    (s : Paper1NegativeLocalStepScalarData p c D) :
    1 ≤ paperNegativePinnedOrbitModulus s :=
  le_max_left 1 s.Λ
theorem lambda_le_paperNegativePinnedOrbitModulus
    {p : CMParams} {c D : ℝ}
    (s : Paper1NegativeLocalStepScalarData p c D) :
    s.Λ ≤ paperNegativePinnedOrbitModulus s :=
  le_max_right 1 s.Λ
/-- Forget only the uniform modulus, retaining the lower-pinned bare trap. -/
theorem InLowerPinnedUniformModulusMonotoneTrap.toLowerPinned
    {κ M L : ℝ} {φ u : ℝ → ℝ}
    (hu : InLowerPinnedUniformModulusMonotoneTrap κ M L φ u) :
    InLowerPinnedMonotoneTrap κ M φ u :=
  ⟨hu.uniformTrap.bare, hu.lower⟩
/-- The compact lower-pinned uniform-modulus trap is inhabited.  We use the
upper barrier as its member; the raw floor lies below the plateau, and the
plateau already lies below the upper barrier. -/
theorem paperNegativePinnedUniformModulusTrap_nonempty
    {p : CMParams} {c D : ℝ}
    (hcond : PaperLemma42ExactConditions
      p c (kappa c) (negativeBranchTailCap p c) 1)
    (hD : paperDMin p.χ 1 (kappa c) (negativeBranchTailCap p c)
      p.m p.γ c < D)
    (hD1 : 1 ≤ D)
    (s : Paper1NegativeLocalStepScalarData p c D) :
    ∃ u, InLowerPinnedUniformModulusMonotoneTrap (kappa c) 1
      (paperNegativePinnedOrbitModulus s)
      (lowerBarrierRaw (kappa c) (negativeBranchTailCap p c) D) u := by
  have hgap : 0 < negativeBranchTailCap p c - kappa c :=
    sub_pos.mpr hcond.hgap
  have hDpos : 0 < D := D_pos_of_paperDMin_lt hcond hD
  have hExp : Real.exp
      (-kappa c * lowerBarrierXPlus (kappa c)
        (negativeBranchTailCap p c) D) ≤ 1 :=
    lowerBarrierExpXPlus_le_one_of_one_le_D
      hcond.hκ0 hgap hD1 hcond.hM
  have hplat : InMonotoneWaveTrapSet (kappa c) 1
      (lowerBarrierPlateau (kappa c) (negativeBranchTailCap p c) D) :=
    lowerBarrierPlateau_mem_InMonotoneWaveTrapSet_of_exp_xplus_le
      hcond.hκ0 hgap hDpos hExp
  refine ⟨upperBarrier (kappa c) 1, ?_⟩
  refine
    { uniformTrap :=
        { bare := upperBarrier_mem_InMonotoneWaveTrapSet
            hcond.hκ0.le zero_le_one
          modulus := ?_ }
      lower := ?_ }
  · intro x y
    exact (hcond.upperBarrier_barLip x y).trans
      (mul_le_mul_of_nonneg_right
        (one_le_paperNegativePinnedOrbitModulus s) (abs_nonneg _))
  · intro x
    exact (lowerBarrierRaw_le_plateau hcond.hκ0 hgap hDpos x).trans
      (hplat.le_upperBarrier x)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Set Topology Real
noncomputable section
namespace Chemotaxis.Paper1
namespace InLowerPinnedC1UniformModulusMonotoneTrap
variable {κ M L : ℝ} {φ u : ℝ → ℝ}
theorem _root_.Chemotaxis.Paper1.InLowerPinnedC1UniformModulusMonotoneTrap.lower
    (h : InLowerPinnedC1UniformModulusMonotoneTrap κ M L φ u) :
    ∀ x, φ x ≤ u x :=
  h.pinned.lower
theorem toLowerPinned
    (h : InLowerPinnedC1UniformModulusMonotoneTrap κ M L φ u) :
    InLowerPinnedMonotoneTrap κ M φ u :=
  ⟨h.bare, h.lower⟩
/-- The regular trap remains convex.  The extra `C¹` field is stable under
the same convex combinations as the order and modulus fields. -/
theorem _root_.Chemotaxis.Paper1.InLowerPinnedC1UniformModulusMonotoneTrap.set_convex (κ M L : ℝ) (φ : ℝ → ℝ) :
    Convex ℝ
      {u : ℝ → ℝ |
        InLowerPinnedC1UniformModulusMonotoneTrap κ M L φ u} := by
  rw [convex_iff_add_mem]
  intro u hu v hv a b ha hb hab
  refine
    { pinned :=
        InLowerPinnedUniformModulusMonotoneTrap.set_convex κ M L φ
          hu.pinned hv.pinned ha hb hab
      contDiff_one := ?_ }
  exact (hu.contDiff_one.const_smul a).add (hv.contDiff_one.const_smul b)
/-- The regular lower-pinned trap has the bounded-convex data consumed by the
compact-open Schauder construction. -/
theorem _root_.Chemotaxis.Paper1.InLowerPinnedC1UniformModulusMonotoneTrap.boundedConvexProfileTrapData
    (hne : ∃ u,
      InLowerPinnedC1UniformModulusMonotoneTrap κ M L φ u) :
    BoundedConvexProfileTrapData
      (InLowerPinnedC1UniformModulusMonotoneTrap κ M L φ) M := by
  refine
    { nonempty := hne
      convex := _root_.Chemotaxis.Paper1.InLowerPinnedC1UniformModulusMonotoneTrap.set_convex κ M L φ
      continuous := ?_
      abs_le := ?_ }
  · intro u hu
    exact hu.contDiff_one.continuous
  · intro u hu x
    rw [abs_of_nonneg (hu.bare.nonneg x)]
    exact hu.bare.le_M x
end InLowerPinnedC1UniformModulusMonotoneTrap
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Set Topology Real
noncomputable section
namespace Chemotaxis.Paper1
@[simp] theorem paperNegativePinnedSelfStepMap_eq
    {p : CMParams} {c D : ℝ}
    (s : Paper1NegativeLocalStepScalarData p c D)
    {u : ℝ → ℝ}
    (hu : InLowerPinnedC1UniformModulusMonotoneTrap (kappa c) 1
      (paperNegativePinnedOrbitModulus s)
      (lowerBarrierRaw (kappa c) (negativeBranchTailCap p c) D) u) :
    paperNegativePinnedSelfStepMap s u =
      (paperNegativePinnedSelfStepData s hu).fixed.W := by
  simp [paperNegativePinnedSelfStepMap, hu]
/-- The selected self step stays in the regular lower-pinned trap. -/
theorem paperNegativePinnedSelfStepMap_mapsTo
    {p : CMParams} {c D : ℝ}
    (hcond : PaperLemma42ExactConditions
      p c (kappa c) (negativeBranchTailCap p c) 1)
    (hD : paperDMin p.χ 1 (kappa c) (negativeBranchTailCap p c)
      p.m p.γ c < D)
    (hD1 : 1 ≤ D)
    (s : Paper1NegativeLocalStepScalarData p c D)
    {u : ℝ → ℝ}
    (hu : InLowerPinnedC1UniformModulusMonotoneTrap (kappa c) 1
      (paperNegativePinnedOrbitModulus s)
      (lowerBarrierRaw (kappa c) (negativeBranchTailCap p c) D) u) :
    InLowerPinnedC1UniformModulusMonotoneTrap (kappa c) 1
      (paperNegativePinnedOrbitModulus s)
      (lowerBarrierRaw (kappa c) (negativeBranchTailCap p c) D)
      (paperNegativePinnedSelfStepMap s u) := by
  let d := paperNegativePinnedSelfStepData s hu
  have hDpos : 0 < D := D_pos_of_paperDMin_lt hcond hD
  have hlower : ∀ x,
      lowerBarrierRaw (kappa c) (negativeBranchTailCap p c) D x ≤
        d.fixed.W x :=
    d.lowerRaw_of_old_lowerRaw hcond hD hD1 hu.toLowerPinned hu.lower
      s.hlam s.lowerRaw_small
  have hpinned : InLowerPinnedMonotoneTrap (kappa c) 1
      (lowerBarrierRaw (kappa c) (negativeBranchTailCap p c) D)
      d.fixed.W := by
    have hrouteCmono :
        paperCmono p (-p.χ) 1 (1 ^ p.γ) (2 * 1 ^ p.γ) ≤ s.Cmono := by
      rw [s.Cmono_eq]
      simp only [Real.one_rpow, mul_one]
      exact le_rfl
    have hOldPos : ∀ x, 0 < u x := by
      intro x
      exact lt_of_lt_of_le
        (lowerBarrierPlateau_pos s.hκ (sub_pos.mpr hcond.hgap) hDpos x)
        (plateau_le_of_lowerPinnedRaw hu.toLowerPinned x)
    have hanti : Antitone d.fixed.W :=
      d.antitone_of_old_pos_contDiff_one
        s.hlam hu.bare (paperFrozenEllipticSourceBox_of_conditions hcond)
        s.barrier.hχ s.Cmono_small hrouteCmono hu.contDiff_one hOldPos
        hu.bare.antitone
    have hbare : InMonotoneWaveTrapSet (kappa c) 1 d.fixed.W := by
      refine ⟨⟨⟨(d.contDiff_two s.hlam).continuous, ⟨1, ?_⟩⟩, ?_⟩, hanti⟩
      · intro x
        rw [abs_of_nonneg (d.range x).1]
        exact (d.range x).2.trans (upperBarrier_le_M (kappa c) 1 x)
      · intro x
        exact d.range x
    exact ⟨hbare, hlower⟩
  rw [paperNegativePinnedSelfStepMap_eq s hu]
  refine
    { pinned :=
        { uniformTrap :=
            { bare := hpinned.bare
              modulus := ?_ }
          lower := hpinned.lower }
      contDiff_one := (d.contDiff_two s.hlam).of_le (by norm_num) }
  intro x y
  have hraw := abs_sub_le_of_deriv_abs_le_core
    ((d.contDiff_two s.hlam).differentiable (by norm_num))
    (d.deriv_le s.hlam) x y
  exact hraw.trans (mul_le_mul_of_nonneg_right
    (lambda_le_paperNegativePinnedOrbitModulus s) (abs_nonneg _))
/-- A locally-uniform limit of genuine Green steps with the common first- and
second-derivative bounds is `C¹`.  Only a derivative subsequence is extracted;
the profile limit remains the originally supplied locally-uniform limit. -/
theorem contDiff_one_of_locallyUniform_paperStepAnalytic
    (p : CMParams) (c lam M κ Λ : ℝ)
    (hM : 0 < M) (hΛ : 0 ≤ Λ) (hlam : 0 < lam)
    {us Zs Ws : ℕ → ℝ → ℝ}
    (A : ∀ n, PaperStepAnalytic p c lam M κ Λ (us n) (Zs n) (Ws n))
    (hWs0 : ∀ n x, 0 ≤ Ws n x)
    (hWsM : ∀ n x, Ws n x ≤ M)
    {W : ℝ → ℝ}
    (hW : LocallyUniformConverges Ws W) :
    ContDiff ℝ 1 W ∧
      (∀ x, |deriv W x| ≤ Λ) ∧
      ∃ sub : ℕ → ℕ, StrictMono sub ∧
        LocallyUniformConverges
          (fun n x => deriv (Ws (sub n)) x) (fun x => deriv W x) := by
  let C2 : ℝ := paperStepC2Bound c lam M Λ
  let Q : ℝ := max Λ C2
  have hC2 : 0 ≤ C2 := paperStepC2Bound_nonneg hlam hM.le hΛ
  have hQ : 0 ≤ Q := by
    rcases le_total Λ C2 with h | h
    · simpa [Q, max_eq_right h] using hC2
    · simpa [Q, max_eq_left h] using hΛ
  have hderivLip : ∀ n x y,
      |deriv (Ws n) x - deriv (Ws n) y| ≤ Q * |x - y| := by
    intro n x y
    have hdiff : Differentiable ℝ (fun t => deriv (Ws n) t) :=
      fun t => (paperStep_hasDerivAt_deriv (A n) t).differentiableAt
    have hbound : ∀ t, |deriv (fun z => deriv (Ws n) z) t| ≤ C2 := by
      intro t
      rw [(paperStep_hasDerivAt_deriv (A n) t).deriv]
      exact paperStep_second_deriv_le hlam hM.le hΛ
        (fun z => by
          rw [abs_of_nonneg (hWs0 n z)]
          exact hWsM n z)
        (A n) t
    exact le_trans (abs_sub_le_of_deriv_abs_le_core hdiff hbound x y)
      (mul_le_mul_of_nonneg_right (le_max_right Λ C2) (abs_nonneg _))
  have hderivBdd : ∀ n x, |deriv (Ws n) x| ≤ Q := by
    intro n x
    exact le_trans (paperStep_deriv_le hlam (A n) x) (le_max_left Λ C2)
  obtain ⟨sub, hsub, Dfun, hDpt, hDLip⟩ :=
    helly_pointwise_selection Q (fun n x => deriv (Ws n) x)
      hderivLip hderivBdd
  have hDLU : LocallyUniformConverges
      (fun n x => deriv (Ws (sub n)) x) Dfun :=
    locallyUniform_of_helly_pointwise hQ hDpt hderivLip hDLip
  have hWsub : LocallyUniformConverges (fun n => Ws (sub n)) W :=
    hW.comp_strictMono hsub
  have hWhas : ∀ x, HasDerivAt W (Dfun x) x := by
    intro x
    exact hasDerivAt_of_tendstoLocallyUniformlyOn
      (𝕜 := ℝ) (l := atTop) (s := (Set.univ : Set ℝ))
      (f := fun n => Ws (sub n)) (g := W)
      (f' := fun n x => deriv (Ws (sub n)) x) (g' := Dfun)
      isOpen_univ hDLU.tendstoLocallyUniformlyOn_univ
      (Eventually.of_forall fun n y _hy =>
        paperStep_hasDerivAt_value (A (sub n)) y)
      (fun y _hy => hWsub.tendsto_at y) (Set.mem_univ x)
  have hD_eq : Dfun = fun x => deriv W x := by
    funext x
    exact (hWhas x).deriv.symm
  have hWd : LocallyUniformConverges
      (fun n x => deriv (Ws (sub n)) x) (fun x => deriv W x) := by
    simpa [hD_eq] using hDLU
  have hderivW : ∀ x, |deriv W x| ≤ Λ := by
    intro x
    rw [← congrFun hD_eq x]
    refine le_of_tendsto (hDpt x).abs ?_
    exact Eventually.of_forall fun n => paperStep_deriv_le hlam (A (sub n)) x
  have hDcont : Continuous Dfun :=
    continuous_of_locallyUniform
      (fun n => continuous_iff_continuousAt.mpr fun x =>
        (paperStep_hasDerivAt_deriv (A (sub n)) x).continuousAt)
      hDLU
  have hWdiff : Differentiable ℝ W :=
    fun x => (hWhas x).differentiableAt
  have hWderivCont : Continuous (fun x => deriv W x) := by
    rw [← hD_eq]
    exact hDcont
  exact ⟨contDiff_one_iff_deriv.mpr ⟨hWdiff, hWderivCont⟩,
    hderivW, sub, hsub, hWd⟩
/-- The regular trap is inhabited by the first smooth Green successor of the
kinked upper barrier. -/
theorem paperNegativePinnedC1UniformTrap_nonempty
    {p : CMParams} {c D : ℝ}
    (hcond : PaperLemma42ExactConditions
      p c (kappa c) (negativeBranchTailCap p c) 1)
    (hD : paperDMin p.χ 1 (kappa c) (negativeBranchTailCap p c)
      p.m p.γ c < D)
    (hD1 : 1 ≤ D)
    (s : Paper1NegativeLocalStepScalarData p c D) :
    ∃ u, InLowerPinnedC1UniformModulusMonotoneTrap (kappa c) 1
      (paperNegativePinnedOrbitModulus s)
      (lowerBarrierRaw (kappa c) (negativeBranchTailCap p c) D) u := by
  obtain ⟨u, hu⟩ :=
    paperNegativePinnedUniformModulusTrap_nonempty hcond hD hD1 s
  let st := paperNegativePinnedStepState hcond hD hD1 s u hu.toLowerPinned 0
  refine ⟨st.data.fixed.W, ?_⟩
  refine
    { pinned :=
        { uniformTrap :=
            { bare := st.pinned.bare
              modulus := ?_ }
          lower := st.pinned.lower }
      contDiff_one := (st.data.contDiff_two s.hlam).of_le (by norm_num) }
  intro x y
  have hraw := abs_sub_le_of_deriv_abs_le_core
    ((st.data.contDiff_two s.hlam).differentiable (by norm_num))
    (st.data.deriv_le s.hlam) x y
  exact hraw.trans (mul_le_mul_of_nonneg_right
    (lambda_le_paperNegativePinnedOrbitModulus s) (abs_nonneg _))
/-- The selected self-step map has compact range in the regular trap.  The
base profiles are compact by the uniform modulus; the common Green `C²` bound
restores the `C¹` field in every locally-uniform cluster. -/
theorem paperNegativePinnedSelfStepMap_compactRange
    {p : CMParams} {c D : ℝ}
    (hcond : PaperLemma42ExactConditions
      p c (kappa c) (negativeBranchTailCap p c) 1)
    (hD : paperDMin p.χ 1 (kappa c) (negativeBranchTailCap p c)
      p.m p.γ c < D)
    (hD1 : 1 ≤ D)
    (s : Paper1NegativeLocalStepScalarData p c D) :
    LocalUniformSequentiallyCompactRange
      (InLowerPinnedC1UniformModulusMonotoneTrap (kappa c) 1
        (paperNegativePinnedOrbitModulus s)
        (lowerBarrierRaw (kappa c) (negativeBranchTailCap p c) D))
      (paperNegativePinnedSelfStepMap s) := by
  intro seq hseq
  let Ws : ℕ → ℝ → ℝ := fun n => paperNegativePinnedSelfStepMap s (seq n)
  have hmaps : ∀ n,
      InLowerPinnedC1UniformModulusMonotoneTrap (kappa c) 1
        (paperNegativePinnedOrbitModulus s)
        (lowerBarrierRaw (kappa c) (negativeBranchTailCap p c) D) (Ws n) :=
    fun n => paperNegativePinnedSelfStepMap_mapsTo
      hcond hD hD1 s (hseq n)
  obtain ⟨sub, hsub, W, hWpinned, hconv⟩ :=
    InLowerPinnedUniformModulusMonotoneTrap.locallyUniform_sequentiallyCompact
      (κ := kappa c) zero_le_one
      (paperNegativePinnedOrbitModulus_nonneg s) Ws
      (fun n => (hmaps n).pinned)
  let us : ℕ → ℝ → ℝ := fun n => seq (sub n)
  let As : ∀ n, PaperStepAnalytic p c s.lam 1 (kappa c) s.Λ
      (us n) (us n) (Ws (sub n)) := fun n => by
    rw [show Ws (sub n) =
        (paperNegativePinnedSelfStepData s (hseq (sub n))).fixed.W by
      exact paperNegativePinnedSelfStepMap_eq s (hseq (sub n))]
    exact paperStepAnalytic_of_core s.hlam
      (paperNegativePinnedSelfStepData s (hseq (sub n))).fixed.analyticCore
  have hconv' : LocallyUniformConverges (fun n => Ws (sub n)) W := hconv
  have hW1 : ContDiff ℝ 1 W :=
    (contDiff_one_of_locallyUniform_paperStepAnalytic
      p c s.lam 1 (kappa c) s.Λ one_pos s.hΛ0 s.hlam As
      (fun n x => (hmaps (sub n)).bare.nonneg x)
      (fun n x => (hmaps (sub n)).bare.le_M x) hconv').1
  exact ⟨sub, hsub, W, ⟨hWpinned, hW1⟩, by simpa [Ws] using hconv⟩
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Set Topology Real
noncomputable section
namespace Chemotaxis.Paper1
/-- Closed graph for a locally-uniformly convergent family of genuine
whole-line Green steps.  A common lower-pinned logarithmic-slope estimate is
retained in the limit; it is the input needed for same-right-hand-side
uniqueness. -/
theorem paperOneStep_closedGraph_of_stepAnalytic
    (p : CMParams) (c lam M κ Λ K : ℝ)
    (hM : 0 < M) (hΛ : 0 ≤ Λ) (hlam : 0 < lam)
    {us Zs Ws : ℕ → ℝ → ℝ} {u Z W : ℝ → ℝ}
    (husTrap : ∀ n, InMonotoneWaveTrapSet κ M (us n))
    (huTrap : InMonotoneWaveTrapSet κ M u)
    (hWTrap : InMonotoneWaveTrapSet κ M W)
    (A : ∀ n, PaperStepAnalytic p c lam M κ Λ (us n) (Zs n) (Ws n))
    (hWs0 : ∀ n x, 0 ≤ Ws n x)
    (hWsM : ∀ n x, Ws n x ≤ M)
    (hWslog : ∀ n x, |deriv (Ws n) x| ≤ K * Ws n x)
    (hus : LocallyUniformConverges us u)
    (hZs : LocallyUniformConverges Zs Z)
    (hWs : LocallyUniformConverges Ws W) :
    (∀ x, paperImplicitStepOp p c (1 / lam) u W x = Z x) ∧
      ContDiff ℝ 2 W ∧
      (∀ x, |deriv W x| ≤ K * W x) := by
  obtain ⟨hW1, hWderiv, sub, hsub, hWd⟩ :=
    contDiff_one_of_locallyUniform_paperStepAnalytic
      p c lam M κ Λ hM hΛ hlam A hWs0 hWsM hWs
  have hWsub : LocallyUniformConverges (fun n => Ws (sub n)) W :=
    hWs.comp_strictMono hsub
  have hWlog : ∀ x, |deriv W x| ≤ K * W x := by
    intro x
    have hleft : Tendsto (fun n => |deriv (Ws (sub n)) x|)
        atTop (𝓝 |deriv W x|) := (hWd.tendsto_at x).abs
    have hright : Tendsto (fun n => K * Ws (sub n) x)
        atTop (𝓝 (K * W x)) := (hWsub.tendsto_at x).const_mul K
    exact le_of_tendsto_of_tendsto hleft hright
      (Eventually.of_forall fun n => hWslog (sub n) x)
  have hbddDerivW : LocallyBoundedOnCompacts (fun x => deriv W x) :=
    LocallyBoundedOnCompacts.of_global_bound hΛ hWderiv
  have hus' : LocallyUniformConverges (fun n => us (sub n)) u :=
    hus.comp_strictMono hsub
  have hZs' : LocallyUniformConverges (fun n => Zs (sub n)) Z :=
    hZs.comp_strictMono hsub
  have hWs' : LocallyUniformConverges (fun n => Ws (sub n)) W := hWsub
  have hsource : LocallyUniformConverges
      (fun n => paperStepSource p c lam (us (sub n))
        (Zs (sub n)) (Ws (sub n)))
      (paperStepSource p c lam u Z W) :=
    paperStepSource_locallyUniform_nonDiagonal p hM
      (fun n => husTrap (sub n)) huTrap
      (fun n x => hWs0 (sub n) x)
      (fun n x => hWsM (sub n) x)
      hWTrap.nonneg hWTrap.le_M hus' hZs' hWs' hWd hbddDerivW
  have hRlu : LocallyUniformConverges
      (fun n => (A (sub n)).R) (paperStepSource p c lam u Z W) := by
    have heq : (fun n => (A (sub n)).R) =
        fun n => paperStepSource p c lam (us (sub n))
          (Zs (sub n)) (Ws (sub n)) := by
      funext n
      exact (A (sub n)).source_eq
    simpa [heq] using hsource
  let B : ℝ := paperStepRBoundFromLambda c lam Λ
  have hRbound : ∀ x, |paperStepSource p c lam u Z W x| ≤ B := by
    intro x
    refine le_of_tendsto (hRlu.tendsto_at x).abs ?_
    exact Eventually.of_forall fun n =>
      paperStep_R_abs_le_from_lambda hlam (A (sub n)) x
  have hRcont : Continuous (paperStepSource p c lam u Z W) :=
    continuous_of_locallyUniform (fun n => (A (sub n)).R_cont) hRlu
  have hWgreen : W = fun x =>
      greenConv c lam (paperStepSource p c lam u Z W) x := by
    funext x
    have hseqGreen : Tendsto
        (fun n => greenConv c lam (A (sub n)).R x) atTop (𝓝 (W x)) := by
      have heq : (fun n => Ws (sub n) x) =
          fun n => greenConv c lam (A (sub n)).R x := by
        funext n
        exact congrFun (A (sub n)).green_repr x
      simpa [heq] using hWsub.tendsto_at x
    have hlimitGreen :=
      greenConv_tendsto_of_source_locallyUniform_of_uniform_bound
        (c := c) (lam := lam) hlam (fun n => (A (sub n)).R_cont)
        hRcont
        (fun n x => paperStep_R_abs_le_from_lambda hlam (A (sub n)) x)
        hRbound hRlu x
    exact tendsto_nhds_unique hseqGreen hlimitGreen
  have hRhi : ∀ x, MeasureTheory.IntegrableOn
      (gWeight (greenRootPlus c lam) (paperStepSource p c lam u Z W))
        (Set.Ioi x) :=
    fun x => gWeight_integrableOn_Ioi_of_bounded
      (greenRootPlus_pos (c := c) hlam) hRcont hRbound x
  have hRlo : ∀ x, MeasureTheory.IntegrableOn
      (gWeight (greenRootMinus c lam) (paperStepSource p c lam u Z W))
        (Set.Iic x) :=
    fun x => gWeight_integrableOn_Iic_of_bounded
      (greenRootMinus_neg (c := c) hlam) hRcont hRbound x
  have hW2 : ContDiff ℝ 2 W := by
    rw [hWgreen]
    exact greenConv_contDiff_two hRcont hRhi hRlo
  exact
    ⟨paperImplicitStepOp_of_greenConv_source hlam rfl hWgreen
      hRcont hRhi hRlo,
      hW2, hWlog⟩
/-- The selected negative self-step map has a sequentially closed graph.
Green compactness gives a limiting step, and lower-pinned same-RHS uniqueness
identifies that limit with the selected solution at the limiting parameter. -/
theorem paperNegativePinnedSelfStepMap_closedGraph
    {p : CMParams} {c D : ℝ}
    (hcond : PaperLemma42ExactConditions
      p c (kappa c) (negativeBranchTailCap p c) 1)
    (hD : paperDMin p.χ 1 (kappa c) (negativeBranchTailCap p c)
      p.m p.γ c < D)
    (hD1 : 1 ≤ D)
    (s : Paper1NegativeLocalStepScalarData p c D) :
    LocalUniformSequentialClosedGraphOn
      (InLowerPinnedC1UniformModulusMonotoneTrap (kappa c) 1
        (paperNegativePinnedOrbitModulus s)
        (lowerBarrierRaw (kappa c) (negativeBranchTailCap p c) D))
      (paperNegativePinnedSelfStepMap s) := by
  intro seq u V hseq hu hV hinput houtput
  let Ws : ℕ → ℝ → ℝ := fun n => paperNegativePinnedSelfStepMap s (seq n)
  let As : ∀ n, PaperStepAnalytic p c s.lam 1 (kappa c) s.Λ
      (seq n) (seq n) (Ws n) := fun n => by
    rw [show Ws n =
        (paperNegativePinnedSelfStepData s (hseq n)).fixed.W by
      exact paperNegativePinnedSelfStepMap_eq s (hseq n)]
    exact paperStepAnalytic_of_core s.hlam
      (paperNegativePinnedSelfStepData s (hseq n)).fixed.analyticCore
  let K : ℝ := paperLowerPinnedStepLogSlopeCoeff c s.lam (kappa c)
    (negativeBranchTailCap p c) D 1 s.B
  have hDpos : 0 < D := D_pos_of_paperDMin_lt hcond hD
  have hK : 0 ≤ K :=
    paperLowerPinnedStepLogSlopeCoeff_nonneg
      s.hlam s.hrpκ s.hrmκ s.hκ (sub_pos.mpr hcond.hgap)
      hDpos zero_le_one s.hB
  have hmaps : ∀ n,
      InLowerPinnedC1UniformModulusMonotoneTrap (kappa c) 1
        (paperNegativePinnedOrbitModulus s)
        (lowerBarrierRaw (kappa c) (negativeBranchTailCap p c) D) (Ws n) :=
    fun n => paperNegativePinnedSelfStepMap_mapsTo
      hcond hD hD1 s (hseq n)
  have hWslog : ∀ n x, |deriv (Ws n) x| ≤ K * Ws n x := by
    intro n x
    have heq : Ws n =
        (paperNegativePinnedSelfStepData s (hseq n)).fixed.W :=
      paperNegativePinnedSelfStepMap_eq s (hseq n)
    rw [heq]
    exact (paperNegativePinnedSelfStepData s (hseq n)).deriv_abs_le_mul_self_of_lowerPinned
      s.hlam s.hrpκ s.hrmκ s.hκ (sub_pos.mpr hcond.hgap)
      hDpos zero_le_one s.hB (by
        simpa only [heq] using (hmaps n).toLowerPinned) x
  have hclosed := paperOneStep_closedGraph_of_stepAnalytic
    p c s.lam 1 (kappa c) s.Λ K one_pos s.hΛ0 s.hlam
    (fun n => (hseq n).bare) hu.bare hV.bare As
    (fun n x => (hmaps n).bare.nonneg x)
    (fun n x => (hmaps n).bare.le_M x) hWslog
    hinput hinput (by simpa [Ws] using houtput)
  let d := paperNegativePinnedSelfStepData s hu
  have hdlog : ∀ x, |deriv d.fixed.W x| ≤ K * d.fixed.W x :=
    d.deriv_abs_le_mul_self_of_lowerPinned
      s.hlam s.hrpκ s.hrmκ s.hκ (sub_pos.mpr hcond.hgap)
      hDpos zero_le_one s.hB
      (by
        rw [← paperNegativePinnedSelfStepMap_eq s hu]
        exact (paperNegativePinnedSelfStepMap_mapsTo
          hcond hD hD1 s hu).toLowerPinned)
  have hVrange : ∀ x, V x ∈ Set.Icc (0 : ℝ) 1 :=
    fun x => ⟨hV.bare.nonneg x, hV.bare.le_M x⟩
  have hdrange : ∀ x, d.fixed.W x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    exact ⟨(d.range x).1,
      (d.range x).2.trans (upperBarrier_le_M (kappa c) 1 x)⟩
  have huniq : V = d.fixed.W :=
    paperImplicitStep_unique_of_pinned_smooth
      s.hlam one_pos hu.bare
      (paperFrozenEllipticSourceBox_of_conditions hcond)
      s.barrier.hχ s.pinnedStep_small (by
        unfold paperPinnedStepCmono K
        exact le_rfl) hK
      hclosed.1 (d.step_op s.hlam) hclosed.2.1
      (d.contDiff_two s.hlam) hVrange hdrange hclosed.2.2 hdlog
  calc
    V = d.fixed.W := huniq
    _ = paperNegativePinnedSelfStepMap s u :=
      (paperNegativePinnedSelfStepMap_eq s hu).symm
/-- Compact range plus the preceding Green closed graph gives genuine
compact-open continuity of the selected self-step map. -/
theorem paperNegativePinnedSelfStepMap_continuousOn
    {p : CMParams} {c D : ℝ}
    (hcond : PaperLemma42ExactConditions
      p c (kappa c) (negativeBranchTailCap p c) 1)
    (hD : paperDMin p.χ 1 (kappa c) (negativeBranchTailCap p c)
      p.m p.γ c < D)
    (hD1 : 1 ≤ D)
    (s : Paper1NegativeLocalStepScalarData p c D) :
    LocalUniformContinuousOn
      (InLowerPinnedC1UniformModulusMonotoneTrap (kappa c) 1
        (paperNegativePinnedOrbitModulus s)
        (lowerBarrierRaw (kappa c) (negativeBranchTailCap p c) D))
      (paperNegativePinnedSelfStepMap s) :=
  (paperNegativePinnedSelfStepMap_compactRange hcond hD hD1 s).continuousOn_of_closedGraph
    (paperNegativePinnedSelfStepMap_closedGraph hcond hD hD1 s)
/-- Schauder--Tychonoff on the regular compact-convex trap produces a fixed
point of the genuine self-step map.  The constant-orbit specialization of the
whole-line Green theorem then supplies stationarity and the source tail used
by the left-endpoint argument. -/
theorem paperNegativePinned_fixed_stationary_of_selfStep
    {p : CMParams} {c D : ℝ}
    (hcond : PaperLemma42ExactConditions
      p c (kappa c) (negativeBranchTailCap p c) 1)
    (hD : paperDMin p.χ 1 (kappa c) (negativeBranchTailCap p c)
      p.m p.γ c < D)
    (hD1 : 1 ≤ D)
    (s : Paper1NegativeLocalStepScalarData p c D) :
    ∃ U,
      InLowerPinnedC1UniformModulusMonotoneTrap (kappa c) 1
        (paperNegativePinnedOrbitModulus s)
        (lowerBarrierRaw (kappa c) (negativeBranchTailCap p c) D) U ∧
      paperNegativePinnedSelfStepMap s U = U ∧
      (∀ x, frozenWaveOperator p c U U x = 0) ∧
      Differentiable ℝ U ∧ Differentiable ℝ (deriv U) ∧
      PaperGreenSourceTailData c s.lam U := by
  let trap := InLowerPinnedC1UniformModulusMonotoneTrap (kappa c) 1
    (paperNegativePinnedOrbitModulus s)
    (lowerBarrierRaw (kappa c) (negativeBranchTailCap p c) D)
  have hne : ∃ u, trap u :=
    paperNegativePinnedC1UniformTrap_nonempty hcond hD hD1 s
  have hmap : ∀ u, trap u → trap (paperNegativePinnedSelfStepMap s u) :=
    fun _ hu => paperNegativePinnedSelfStepMap_mapsTo hcond hD hD1 s hu
  obtain ⟨U, hU, hfix⟩ :=
    (InLowerPinnedC1UniformModulusMonotoneTrap.boundedConvexProfileTrapData
      hne).exists_fixed hmap
      (paperNegativePinnedSelfStepMap_continuousOn hcond hD hD1 s)
      (paperNegativePinnedSelfStepMap_compactRange hcond hD hD1 s)
  let d := paperNegativePinnedSelfStepData s hU
  have hdU : d.fixed.W = U := by
    calc
      d.fixed.W = paperNegativePinnedSelfStepMap s U :=
        (paperNegativePinnedSelfStepMap_eq s hU).symm
      _ = U := hfix
  have hA : PaperStepAnalytic p c s.lam 1 (kappa c) s.Λ U U U := by
    simpa only [hdU] using
      (paperStepAnalytic_of_core s.hlam d.fixed.analyticCore)
  have hconst : LocallyUniformConverges (fun _ : ℕ => U) U :=
    LocallyUniformConverges.const U
  have hgreen := paperGreenSingleOrbitClosedGraph_of_stepAnalytic
    p c s.lam 1 (kappa c) s.Λ one_pos s.hΛ0 s.hlam
    U hU.bare (fun _ : ℕ => U) (fun _ => hA)
    (fun _ x => hU.bare.nonneg x) (fun _ x => hU.bare.le_M x)
    U hU.bare id tendsto_id (by simpa using hconst) (by simpa using hconst) rfl
  have hstep : ∀ x, paperImplicitStepOp p c (1 / s.lam) U U x = U x :=
    hgreen.1
  have hUdiff : Differentiable ℝ U := hgreen.2.1
  have hUderivDiff : Differentiable ℝ (deriv U) := hgreen.2.2.1
  have hstat : ∀ x, frozenWaveOperator p c U U x = 0 :=
    frozenWaveOperator_eq_zero_of_paperImplicitStepOp_self
      p c s.lam U s.hlam hU.bare.trap.cunif_bdd hU.bare.nonneg
      hUdiff
      (fun x => frozenElliptic_deriv_differentiableAt p
        hU.bare.trap.cunif_bdd hU.bare.nonneg x)
      (fun x => (hUdiff x).rpow_const (Or.inr p.hm)) hstep
  exact ⟨U, hU, hfix, hstat, hUdiff, hUderivDiff, hgreen.2.2.2⟩
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Set Topology Real
noncomputable section
namespace Chemotaxis.Paper1
namespace InLowerPinnedC1UniformModulusWaveTrap
variable {κ M L : ℝ} {φ u : ℝ → ℝ}
theorem set_convex (κ M L : ℝ) (φ : ℝ → ℝ) :
    Convex ℝ {u : ℝ → ℝ |
      InLowerPinnedC1UniformModulusWaveTrap κ M L φ u} := by
  rw [convex_iff_add_mem]
  intro u hu v hv a b ha hb hab
  refine
    { bare := (InWaveTrapSet.set_convex κ M) hu.bare hv.bare ha hb hab
      modulus := ?_
      lower := ?_
      contDiff_one :=
        (hu.contDiff_one.const_smul a).add (hv.contDiff_one.const_smul b) }
  · intro x y
    change |(a * u x + b * v x) - (a * u y + b * v y)| ≤ L * |x - y|
    calc
      |(a * u x + b * v x) - (a * u y + b * v y)| =
          |a * (u x - u y) + b * (v x - v y)| := by ring_nf
      _ ≤ |a * (u x - u y)| + |b * (v x - v y)| := abs_add_le _ _
      _ = a * |u x - u y| + b * |v x - v y| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * (L * |x - y|) + b * (L * |x - y|) :=
        add_le_add (mul_le_mul_of_nonneg_left (hu.modulus x y) ha)
          (mul_le_mul_of_nonneg_left (hv.modulus x y) hb)
      _ = L * |x - y| := by rw [← add_mul, hab, one_mul]
  · intro x
    calc
      φ x = (a + b) * φ x := by rw [hab, one_mul]
      _ = a * φ x + b * φ x := by ring
      _ ≤ a * u x + b * v x :=
        add_le_add
          (mul_le_mul_of_nonneg_left
            (InLowerPinnedC1UniformModulusWaveTrap.lower hu x) ha)
          (mul_le_mul_of_nonneg_left
            (InLowerPinnedC1UniformModulusWaveTrap.lower hv x) hb)
theorem boundedConvexProfileTrapData
    (hne : ∃ u, InLowerPinnedC1UniformModulusWaveTrap κ M L φ u) :
    BoundedConvexProfileTrapData
      (InLowerPinnedC1UniformModulusWaveTrap κ M L φ) M := by
  refine
    { nonempty := hne
      convex := set_convex κ M L φ
      continuous := fun _ hu => hu.contDiff_one.continuous
      abs_le := ?_ }
  intro u hu x
  rw [abs_of_nonneg (hu.bare.nonneg x)]
  exact hu.bare.le_M x
/-- Uniform modulus, pointwise trap bounds, and the closed lower pin are
compact in the compact-open topology. -/
theorem locallyUniform_sequentiallyCompact
    (hM : 0 ≤ M) (hL : 0 ≤ L)
    {seq : ℕ → ℝ → ℝ}
    (hseq : ∀ n, InLowerPinnedC1UniformModulusWaveTrap κ M L φ (seq n)) :
    ∃ sub : ℕ → ℕ, StrictMono sub ∧ ∃ g,
      InWaveTrapSet κ M g ∧
      (∀ x y, |g x - g y| ≤ L * |x - y|) ∧
      (∀ x, φ x ≤ g x) ∧
      LocallyUniformConverges (fun n => seq (sub n)) g := by
  have _ := hL
  let Q : ℝ := max M L
  have hQ : 0 ≤ Q := le_trans hM (le_max_left M L)
  have hLipQ : ∀ n x y, |seq n x - seq n y| ≤ Q * |x - y| := by
    intro n x y
    exact (hseq n).modulus x y |>.trans
      (mul_le_mul_of_nonneg_right (le_max_right M L) (abs_nonneg _))
  have hBddQ : ∀ n x, |seq n x| ≤ Q := by
    intro n x
    rw [abs_of_nonneg ((hseq n).bare.nonneg x)]
    exact (hseq n).bare.le_M x |>.trans (le_max_left M L)
  obtain ⟨sub, hsub, g, hpt, hgQ⟩ :=
    helly_pointwise_selection Q seq hLipQ hBddQ
  have hLU : LocallyUniformConverges (fun n => seq (sub n)) g :=
    locallyUniform_of_helly_pointwise hQ hpt hLipQ hgQ
  have hnn : ∀ x, 0 ≤ g x := fun x =>
    hLU.nonneg_of_forall_nonneg (fun n => (hseq (sub n)).bare.nonneg x)
  have hbar : ∀ x, g x ≤ upperBarrier κ M x := fun x =>
    hLU.le_of_forall_le (fun n => (hseq (sub n)).bare.le_upperBarrier x)
  have hgcont : Continuous g := continuous_of_locallyUniform
    (fun n => (hseq (sub n)).bare.cunif_bdd.1) hLU
  have hgbdd : IsBddFun g := by
    refine ⟨M, fun x => ?_⟩
    rw [abs_of_nonneg (hnn x)]
    exact (hbar x).trans (upperBarrier_le_M κ M x)
  have hmod : ∀ x y, |g x - g y| ≤ L * |x - y| := by
    intro x y
    exact le_of_tendsto ((hpt x).sub (hpt y) |>.abs)
      (Eventually.of_forall fun n => (hseq (sub n)).modulus x y)
  have hlower : ∀ x, φ x ≤ g x := by
    intro x
    exact le_of_tendsto_of_tendsto tendsto_const_nhds (hLU.tendsto_at x)
      (Eventually.of_forall fun n => (hseq (sub n)).lower x)
  exact ⟨sub, hsub, g, ⟨⟨hgcont, hgbdd⟩, fun x => ⟨hnn x, hbar x⟩⟩,
    hmod, hlower, hLU⟩
end InLowerPinnedC1UniformModulusWaveTrap
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Set Topology Real
noncomputable section
namespace Chemotaxis.Paper1
theorem paperPositiveSelfStepModulus_ge_lambda
    {p : CMParams} {c D : ℝ} (s : Paper1PositiveLocalStepScalarData p c D) :
    s.Λ ≤ paperPositiveSelfStepModulus s := le_max_right 1 s.Λ
@[simp] theorem paperPositiveSelfStepMap_eq
    {p : CMParams} {c D : ℝ}
    (hcond : PositivePaperLemma42ExactConditions p c (kappa c)
      (positiveBranchTailCap p c) (MChi p))
    (s : Paper1PositiveLocalStepScalarData p c D) {u : ℝ → ℝ}
    (hu : InLowerPinnedC1UniformModulusWaveTrap (kappa c) (MChi p)
      (paperPositiveSelfStepModulus s)
      (lowerBarrierPlateau (kappa c) (positiveBranchTailCap p c) D) u) :
    paperPositiveSelfStepMap hcond s u =
      (paperPositiveSelfStepData hcond s hu).fixed.W := by
  simp [paperPositiveSelfStepMap, hu]
/-- The chosen positive plateau belongs to the nonmonotone pointwise trap. -/
theorem positivePlateau_mem_InWaveTrapSet
    {p : CMParams} {c D : ℝ}
    (hcond : PositivePaperLemma42ExactConditions p c (kappa c)
      (positiveBranchTailCap p c) (MChi p))
    (hD1 : 1 ≤ D)
    (hplateau : ∀ x, lowerBarrierPlateau (kappa c)
      (positiveBranchTailCap p c) D x ≤ paper1PositivePlateauFloor p) :
    InWaveTrapSet (kappa c) (MChi p)
      (lowerBarrierPlateau (kappa c) (positiveBranchTailCap p c) D) := by
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  have hgap : 0 < positiveBranchTailCap p c - kappa c :=
    sub_pos.mpr hcond.hgap
  refine ⟨lowerBarrierPlateau_cunif_bdd hcond.hκ0 hgap hDpos, ?_⟩
  intro x
  refine ⟨(lowerBarrierPlateau_pos hcond.hκ0 hgap hDpos x).le, ?_⟩
  unfold upperBarrier
  apply le_min
  · exact (hplateau x).trans ((min_le_left _ _).trans hcond.hM)
  · exact lowerBarrierPlateau_le_exp hcond.hκ0.le hDpos.le x
/-- A selected positive Green step is above the plateau.  Its Green derivative
bound is first compared with the upper barrier and then with the plateau, so
the proof does not assume the conclusion. -/
theorem PaperLocalFixedStepData.ge_positivePlateau
    {p : CMParams} {c D : ℝ}
    (hcond : PositivePaperLemma42ExactConditions p c (kappa c)
      (positiveBranchTailCap p c) (MChi p))
    (hD : paperDMin p.χ (MChi p) (kappa c)
      (positiveBranchTailCap p c) p.m p.γ c < D)
    (hD1 : 1 ≤ D)
    (hplateau : ∀ x, lowerBarrierPlateau (kappa c)
      (positiveBranchTailCap p c) D x ≤ paper1PositivePlateauFloor p)
    (s : Paper1PositiveLocalStepScalarData p c D)
    {u Z : ℝ → ℝ}
    (hu : InWaveTrapSet (kappa c) (MChi p) u)
    (hprev : ∀ x, lowerBarrierPlateau (kappa c)
      (positiveBranchTailCap p c) D x ≤ Z x)
    (d : PaperLocalFixedStepData p c s.lam (MChi p) (kappa c)
      s.Λ s.B u Z) :
    ∀ x, lowerBarrierPlateau (kappa c)
      (positiveBranchTailCap p c) D x ≤ d.fixed.W x := by
  let K : ℝ := paperLowerPinnedStepLogSlopeCoeff c s.lam (kappa c)
    (positiveBranchTailCap p c) D (MChi p) s.B
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  have hMpos : 0 < MChi p := lt_of_lt_of_le zero_lt_one hcond.hM
  have hK : 0 ≤ K := paperLowerPinnedStepLogSlopeCoeff_nonneg
    s.hlam s.hrpκ s.hrmκ hcond.hκ0 (sub_pos.mpr hcond.hgap)
    hDpos hMpos.le s.hB
  have hWupper : ∀ x, |deriv d.fixed.W x| ≤
      K * lowerBarrierPlateau (kappa c) (positiveBranchTailCap p c) D x := by
    intro x
    have hd := d.deriv_abs_le_weighted_barrier s.hlam s.hrpκ s.hrmκ
      hcond.hκ0.le hMpos.le s.hB x
    have hratio := upperBarrier_le_lowerPinnedBarrierRatio_mul_plateau
      hcond.hκ0 (sub_pos.mpr hcond.hgap) hDpos hMpos.le x
    have hcoeff0 := d.weightedDerivCoeff_nonneg
      s.hlam s.hrpκ s.hrmκ s.hB
    calc
      |deriv d.fixed.W x| ≤
          d.weightedDerivCoeff c s.lam (kappa c) *
            upperBarrier (kappa c) (MChi p) x := hd
      _ ≤ d.weightedDerivCoeff c s.lam (kappa c) *
          (lowerPinnedBarrierRatio (kappa c) (positiveBranchTailCap p c) D
            (MChi p) * lowerBarrierPlateau (kappa c)
              (positiveBranchTailCap p c) D x) :=
        mul_le_mul_of_nonneg_left hratio hcoeff0
      _ = K * lowerBarrierPlateau (kappa c)
          (positiveBranchTailCap p c) D x := by
        unfold K paperLowerPinnedStepLogSlopeCoeff
          PaperLocalFixedStepData.weightedDerivCoeff
        ring
  exact paperImplicitStep_ge_lowerBarrierPlateau_positive_tailfree
    p hcond hD hD1
    (lt_of_lt_of_le hcond.hχ_small (min_le_left _ _)) hplateau
    s.hlam hu hprev (d.step_op s.hlam) (d.contDiff_two s.hlam)
    (fun x => ⟨(d.range x).1,
      (d.range x).2.trans (upperBarrier_le_M _ _ _)⟩)
    hK hWupper (by simpa [K] using s.plateauStep_small)
/-- The selected self step maps the compact-convex positive trap into itself. -/
theorem paperPositiveSelfStepMap_mapsTo
    {p : CMParams} {c D : ℝ}
    (hcond : PositivePaperLemma42ExactConditions p c (kappa c)
      (positiveBranchTailCap p c) (MChi p))
    (hD : paperDMin p.χ (MChi p) (kappa c)
      (positiveBranchTailCap p c) p.m p.γ c < D)
    (hD1 : 1 ≤ D)
    (hplateau : ∀ x, lowerBarrierPlateau (kappa c)
      (positiveBranchTailCap p c) D x ≤ paper1PositivePlateauFloor p)
    (s : Paper1PositiveLocalStepScalarData p c D) {u : ℝ → ℝ}
    (hu : InLowerPinnedC1UniformModulusWaveTrap (kappa c) (MChi p)
      (paperPositiveSelfStepModulus s)
      (lowerBarrierPlateau (kappa c) (positiveBranchTailCap p c) D) u) :
    InLowerPinnedC1UniformModulusWaveTrap (kappa c) (MChi p)
      (paperPositiveSelfStepModulus s)
      (lowerBarrierPlateau (kappa c) (positiveBranchTailCap p c) D)
      (paperPositiveSelfStepMap hcond s u) := by
  let d := paperPositiveSelfStepData hcond s hu
  have hlower := d.ge_positivePlateau hcond hD hD1 hplateau s hu.bare hu.lower
  rw [paperPositiveSelfStepMap_eq hcond s hu]
  refine
    { bare := ?_
      modulus := ?_
      lower := hlower
      contDiff_one := (d.contDiff_two s.hlam).of_le (by norm_num) }
  · refine ⟨⟨(d.contDiff_two s.hlam).continuous, ⟨MChi p, ?_⟩⟩, d.range⟩
    intro x
    rw [abs_of_nonneg (d.range x).1]
    exact (d.range x).2.trans (upperBarrier_le_M _ _ _)
  · intro x y
    have hraw := abs_sub_le_of_deriv_abs_le_core
      ((d.contDiff_two s.hlam).differentiable (by norm_num))
      (d.deriv_le s.hlam) x y
    exact hraw.trans (mul_le_mul_of_nonneg_right
      (paperPositiveSelfStepModulus_ge_lambda s) (abs_nonneg _))
/-- The positive regular trap is inhabited by the first genuine Green step
from the canonical upper barrier. -/
theorem paperPositiveC1UniformTrap_nonempty
    {p : CMParams} {c D : ℝ}
    (hcond : PositivePaperLemma42ExactConditions p c (kappa c)
      (positiveBranchTailCap p c) (MChi p))
    (hD : paperDMin p.χ (MChi p) (kappa c)
      (positiveBranchTailCap p c) p.m p.γ c < D)
    (hD1 : 1 ≤ D)
    (hplateau : ∀ x, lowerBarrierPlateau (kappa c)
      (positiveBranchTailCap p c) D x ≤ paper1PositivePlateauFloor p)
    (s : Paper1PositiveLocalStepScalarData p c D) :
    ∃ u, InLowerPinnedC1UniformModulusWaveTrap (kappa c) (MChi p)
      (paperPositiveSelfStepModulus s)
      (lowerBarrierPlateau (kappa c) (positiveBranchTailCap p c) D) u := by
  let Ubar := upperBarrier (kappa c) (MChi p)
  have hUbar : InWaveTrapSet (kappa c) (MChi p) Ubar :=
    upperBarrier_mem_InWaveTrapSet (le_trans zero_le_one hcond.hM)
  have hsuper : ∀ x, paperWaveOperator p c Ubar Ubar x ≤ 0 :=
    paperWaveOperator_super_barrier_pos p hcond.hχ_nonneg
      (lt_of_lt_of_le hcond.hχ_small (min_le_right _ _)) hcond.hα_eq
      hcond.hκ0 hcond.hκ1 hcond.hM
      (le_of_eq (MChi_eq_rpow_of_chi_nonneg_lt_one p hcond.hχ_nonneg
        (lt_of_lt_of_le hcond.hχ_small
          (le_trans (min_le_left _ _) (by norm_num)))).symm)
      hcond.hc hUbar
  let base : PaperIterateBase p c (kappa c) (MChi p) Ubar Ubar :=
    upperBarrier_paperIterateBase hcond.hκ0.le
      (le_trans zero_le_one hcond.hM) hsuper
  let oldData := base.toFixedSourceOldData hcond.hκ0.le
    (le_trans zero_le_one hcond.hM)
  let d := paperPositiveSelectedStepData hcond s hUbar oldData
  have hplatTrap := positivePlateau_mem_InWaveTrapSet hcond hD1 hplateau
  have hlower := d.ge_positivePlateau hcond hD hD1 hplateau s hUbar
    hplatTrap.le_upperBarrier
  refine ⟨d.fixed.W, ?_⟩
  refine
    { bare := ?_
      modulus := ?_
      lower := hlower
      contDiff_one := (d.contDiff_two s.hlam).of_le (by norm_num) }
  · refine ⟨⟨(d.contDiff_two s.hlam).continuous, ⟨MChi p, ?_⟩⟩, d.range⟩
    intro x
    rw [abs_of_nonneg (d.range x).1]
    exact (d.range x).2.trans (upperBarrier_le_M _ _ _)
  · intro x y
    exact (abs_sub_le_of_deriv_abs_le_core
      ((d.contDiff_two s.hlam).differentiable (by norm_num))
      (d.deriv_le s.hlam) x y).trans
        (mul_le_mul_of_nonneg_right
          (paperPositiveSelfStepModulus_ge_lambda s) (abs_nonneg _))
/-- The selected positive self-step map has compact range in the compact-open
topology; the common Green second-derivative estimate restores the `C¹` field
of every cluster. -/
theorem paperPositiveSelfStepMap_compactRange
    {p : CMParams} {c D : ℝ}
    (hcond : PositivePaperLemma42ExactConditions p c (kappa c)
      (positiveBranchTailCap p c) (MChi p))
    (hD : paperDMin p.χ (MChi p) (kappa c)
      (positiveBranchTailCap p c) p.m p.γ c < D)
    (hD1 : 1 ≤ D)
    (hplateau : ∀ x, lowerBarrierPlateau (kappa c)
      (positiveBranchTailCap p c) D x ≤ paper1PositivePlateauFloor p)
    (s : Paper1PositiveLocalStepScalarData p c D) :
    LocalUniformSequentiallyCompactRange
      (InLowerPinnedC1UniformModulusWaveTrap (kappa c) (MChi p)
        (paperPositiveSelfStepModulus s)
        (lowerBarrierPlateau (kappa c) (positiveBranchTailCap p c) D))
      (paperPositiveSelfStepMap hcond s) := by
  intro seq hseq
  let Ws : ℕ → ℝ → ℝ := fun n => paperPositiveSelfStepMap hcond s (seq n)
  have hmaps : ∀ n,
      InLowerPinnedC1UniformModulusWaveTrap (kappa c) (MChi p)
        (paperPositiveSelfStepModulus s)
        (lowerBarrierPlateau (kappa c) (positiveBranchTailCap p c) D) (Ws n) :=
    fun n => paperPositiveSelfStepMap_mapsTo hcond hD hD1 hplateau s (hseq n)
  obtain ⟨sub, hsub, W, hWbare, hWmod, hWlower, hconv⟩ :=
    InLowerPinnedC1UniformModulusWaveTrap.locallyUniform_sequentiallyCompact
      (le_trans zero_le_one hcond.hM) (paperPositiveSelfStepModulus_nonneg s)
      hmaps
  let us : ℕ → ℝ → ℝ := fun n => seq (sub n)
  let As : ∀ n, PaperStepAnalytic p c s.lam (MChi p) (kappa c) s.Λ
      (us n) (us n) (Ws (sub n)) := fun n => by
    rw [show Ws (sub n) =
        (paperPositiveSelfStepData hcond s (hseq (sub n))).fixed.W by
      exact paperPositiveSelfStepMap_eq hcond s (hseq (sub n))]
    exact paperStepAnalytic_of_core s.hlam
      (paperPositiveSelfStepData hcond s (hseq (sub n))).fixed.analyticCore
  have hW1 : ContDiff ℝ 1 W :=
    (contDiff_one_of_locallyUniform_paperStepAnalytic
      p c s.lam (MChi p) (kappa c) s.Λ
      (lt_of_lt_of_le zero_lt_one hcond.hM) s.hΛ0 s.hlam As
      (fun n x => (hmaps (sub n)).bare.nonneg x)
      (fun n x => (hmaps (sub n)).bare.le_M x) hconv).1
  exact ⟨sub, hsub, W, ⟨hWbare, hWmod, hWlower, hW1⟩,
    by simpa [Ws] using hconv⟩
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology
noncomputable section
namespace Chemotaxis.Paper1
theorem paper1NegativeRotheD_one_le (p : CMParams) (c : ℝ) :
    1 ≤ paper1NegativeRotheD p c :=
  le_max_left _ _
theorem paper1NegativeRotheD_gt (p : CMParams) (c : ℝ) :
    paperDMin p.χ 1 (kappa c) (negativeBranchTailCap p c)
        p.m p.γ c < paper1NegativeRotheD p c := by
  unfold paper1NegativeRotheD
  exact lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
/-- Unconditional negative headline construction.  A direct Schauder fixed
point of the genuine cross-frozen self implicit step replaces the obsolete
family-level Rothe no-drop residual; all source-box, Green compactness,
closed-graph, and compact-convex hypotheses are internal theorems. -/
theorem paper1_negativeConstruction_selfStep :
    ∀ p : CMParams, p.α ≤ p.m + p.γ - 1 → p.χ ≤ 0 →
      ∀ c : ℝ, cStarLower p < c →
        ∃ U : ℝ → ℝ,
          FrozenStationaryWaveProfile p c U ∧
          (∀ x, deriv U x ≤ 0) ∧
          (∀ x, deriv (frozenElliptic p U) x ≤ 0) ∧
          ShenUpperBoundNegative c U ∧
          ∀ κ₁, kappa c < κ₁ →
            κ₁ < negativeBranchTailCap p c →
              HasWaveRightTailAsymptotic c κ₁ U := by
  intro p hα hχ c hc
  let hcond := negativePaperLemma42ExactConditions_of_branchCap p hα hχ hc
  let D := paper1NegativeRotheD p c
  let s := paper1NegativeLocalStepScalars p hα hχ hc
  obtain ⟨U, hU, _hfix, hstat, hUdiff, hUderivDiff, hsourceTail⟩ :=
    paperNegativePinned_fixed_stationary_of_selfStep
      hcond (paper1NegativeRotheD_gt p c)
      (paper1NegativeRotheD_one_le p c) s
  have hUpin : InLowerPinnedMonotoneTrap (kappa c) 1
      (lowerBarrierRaw (kappa c) (negativeBranchTailCap p c) D) U :=
    hU.toLowerPinned
  have hgap : 0 < negativeBranchTailCap p c - kappa c :=
    sub_pos.mpr hcond.hgap
  have hDpos : 0 < D := D_pos_of_paperDMin_lt hcond
    (paper1NegativeRotheD_gt p c)
  have hnontriv : ProfileNontrivial U :=
    profileNontrivial_of_lowerBarrierRaw_tail_bound hcond
      (paper1NegativeRotheD_gt p c) (fun x _hx => hUpin.lower x)
  have hpos : ∀ x, 0 < U x :=
    stationaryProfile_strictlyPositive_of_trap_regularity
      one_pos hUpin.bare hstat hUdiff hUderivDiff hnontriv
  have hsource : FrozenStationaryGreenSourceTail c s.lam U := by
    simpa [PaperGreenSourceTailData, FrozenStationaryGreenSourceTail] using
      hsourceTail
  have hflat : FrozenStationaryFlatAtLeft p U :=
    frozenStationaryFlatAtLeft_of_green_source_tail
      s.hlam one_pos hUpin hUdiff hsource
  have hleft : Tendsto U atBot (nhds 1) :=
    InMonotoneWaveTrapSet.tendsto_atBot_one_of_stationary_flat_and_lowerBarrierRaw_pin
      hcond.hκ0 hgap hDpos hUpin.bare hUpin.lower hflat hstat
  have hright : Tendsto U atTop (nhds 0) :=
    hUpin.bare.tendsto_atTop_zero hcond.hκ0
  have hcpos : 0 < c := by
    rw [hcond.hc]
    have hinv : 0 < (kappa c)⁻¹ := inv_pos.mpr hcond.hκ0
    nlinarith [hcond.hκ0, hinv]
  let hprofile : FrozenStationaryWaveProfile p c U :=
    FrozenStationaryWaveProfile.mk_auto_limits hcpos hpos
      hUpin.bare.trap.cunif_bdd hstat hleft hright
  have hstrict0 : U 0 < 1 := by
    refine lt_of_le_of_ne (hUpin.bare.le_M 0) ?_
    intro hU0
    exact upperBarrier_interfaceNoContact_of_profile_differentiable
      hcond.hκ0 one_pos hUpin.bare hUdiff 0 (by simp) hU0
  have hupper : ShenUpperBoundNegative c U :=
    ShenUpperBoundNegative_of_strictAtZero hcond.hκ0 hUpin.bare
      hprofile.U_pos hstrict0
  have htail : ∀ κ₁, kappa c < κ₁ →
      κ₁ < negativeBranchTailCap p c →
        HasWaveRightTailAsymptotic c κ₁ U :=
    lowerPinnedRawMonotoneTrap_tail_family_for_branch
      (le_trans zero_le_one (paper1NegativeRotheD_one_le p c))
      (by simp [negativeBranchTailCap]) hUpin
  exact ⟨U, hprofile, hUpin.bare.deriv_nonpos,
    frozenElliptic_deriv_nonpos_of_monotone_trap
      p (kappa c) 1 U hUpin.bare,
    hupper, htail⟩
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Set Topology Real
noncomputable section
namespace Chemotaxis.Paper1
theorem paperOneStep_closedGraph_of_stepAnalytic_inWaveTrap
    (p : CMParams) (c lam M κ Λ K : ℝ)
    (hM : 0 < M) (hΛ : 0 ≤ Λ) (hlam : 0 < lam)
    {us Zs Ws : ℕ → ℝ → ℝ} {u Z W : ℝ → ℝ}
    (husTrap : ∀ n, InWaveTrapSet κ M (us n))
    (huTrap : InWaveTrapSet κ M u) (hWTrap : InWaveTrapSet κ M W)
    (A : ∀ n, PaperStepAnalytic p c lam M κ Λ (us n) (Zs n) (Ws n))
    (hWs0 : ∀ n x, 0 ≤ Ws n x) (hWsM : ∀ n x, Ws n x ≤ M)
    (hWslog : ∀ n x, |deriv (Ws n) x| ≤ K * Ws n x)
    (hus : LocallyUniformConverges us u)
    (hZs : LocallyUniformConverges Zs Z)
    (hWs : LocallyUniformConverges Ws W) :
    (∀ x, paperImplicitStepOp p c (1 / lam) u W x = Z x) ∧
      ContDiff ℝ 2 W ∧ (∀ x, |deriv W x| ≤ K * W x) := by
  obtain ⟨_hW1, hWderiv, sub, hsub, hWd⟩ :=
    contDiff_one_of_locallyUniform_paperStepAnalytic
      p c lam M κ Λ hM hΛ hlam A hWs0 hWsM hWs
  have hWsub : LocallyUniformConverges (fun n => Ws (sub n)) W :=
    hWs.comp_strictMono hsub
  have hWlog : ∀ x, |deriv W x| ≤ K * W x := by
    intro x
    exact le_of_tendsto_of_tendsto (hWd.tendsto_at x).abs
      ((hWsub.tendsto_at x).const_mul K)
      (Eventually.of_forall fun n => hWslog (sub n) x)
  have hbddDerivW : LocallyBoundedOnCompacts (fun x => deriv W x) :=
    LocallyBoundedOnCompacts.of_global_bound hΛ hWderiv
  have hus' := hus.comp_strictMono hsub
  have hZs' := hZs.comp_strictMono hsub
  have hsource : LocallyUniformConverges
      (fun n => paperStepSource p c lam (us (sub n)) (Zs (sub n)) (Ws (sub n)))
      (paperStepSource p c lam u Z W) :=
    paperStepSource_locallyUniform_nonDiagonal_inWaveTrap p hM
      (fun n => husTrap (sub n)) huTrap
      (fun n x => hWs0 (sub n) x) (fun n x => hWsM (sub n) x)
      hWTrap.nonneg hWTrap.le_M hus' hZs' hWsub hWd hbddDerivW
  have hRlu : LocallyUniformConverges
      (fun n => (A (sub n)).R) (paperStepSource p c lam u Z W) := by
    have heq : (fun n => (A (sub n)).R) =
        fun n => paperStepSource p c lam (us (sub n))
          (Zs (sub n)) (Ws (sub n)) := by
      funext n
      exact (A (sub n)).source_eq
    simpa [heq] using hsource
  let B : ℝ := paperStepRBoundFromLambda c lam Λ
  have hRbound : ∀ x, |paperStepSource p c lam u Z W x| ≤ B := by
    intro x
    exact le_of_tendsto (hRlu.tendsto_at x).abs
      (Eventually.of_forall fun n =>
        paperStep_R_abs_le_from_lambda hlam (A (sub n)) x)
  have hRcont : Continuous (paperStepSource p c lam u Z W) :=
    continuous_of_locallyUniform (fun n => (A (sub n)).R_cont) hRlu
  have hWgreen : W = fun x =>
      greenConv c lam (paperStepSource p c lam u Z W) x := by
    funext x
    have hseqGreen : Tendsto
        (fun n => greenConv c lam (A (sub n)).R x) atTop (𝓝 (W x)) := by
      have heq : (fun n => Ws (sub n) x) =
          fun n => greenConv c lam (A (sub n)).R x := by
        funext n
        exact congrFun (A (sub n)).green_repr x
      simpa [heq] using hWsub.tendsto_at x
    have hlimitGreen :=
      greenConv_tendsto_of_source_locallyUniform_of_uniform_bound
        (c := c) (lam := lam) hlam (fun n => (A (sub n)).R_cont) hRcont
        (fun n x => paperStep_R_abs_le_from_lambda hlam (A (sub n)) x)
        hRbound hRlu x
    exact tendsto_nhds_unique hseqGreen hlimitGreen
  have hRhi : ∀ x, MeasureTheory.IntegrableOn
      (gWeight (greenRootPlus c lam) (paperStepSource p c lam u Z W))
        (Set.Ioi x) := fun x => gWeight_integrableOn_Ioi_of_bounded
      (greenRootPlus_pos (c := c) hlam) hRcont hRbound x
  have hRlo : ∀ x, MeasureTheory.IntegrableOn
      (gWeight (greenRootMinus c lam) (paperStepSource p c lam u Z W))
        (Set.Iic x) := fun x => gWeight_integrableOn_Iic_of_bounded
      (greenRootMinus_neg (c := c) hlam) hRcont hRbound x
  have hW2 : ContDiff ℝ 2 W := by
    rw [hWgreen]
    exact greenConv_contDiff_two hRcont hRhi hRlo
  exact ⟨paperImplicitStepOp_of_greenConv_source hlam rfl hWgreen
    hRcont hRhi hRlo, hW2, hWlog⟩
theorem paperPositiveSelfStepMap_closedGraph
    {p : CMParams} {c D : ℝ}
    (hcond : PositivePaperLemma42ExactConditions p c (kappa c)
      (positiveBranchTailCap p c) (MChi p))
    (hD : paperDMin p.χ (MChi p) (kappa c)
      (positiveBranchTailCap p c) p.m p.γ c < D)
    (hD1 : 1 ≤ D)
    (hplateau : ∀ x, lowerBarrierPlateau (kappa c)
      (positiveBranchTailCap p c) D x ≤ paper1PositivePlateauFloor p)
    (s : Paper1PositiveLocalStepScalarData p c D) :
    LocalUniformSequentialClosedGraphOn
      (InLowerPinnedC1UniformModulusWaveTrap (kappa c) (MChi p)
        (paperPositiveSelfStepModulus s)
        (lowerBarrierPlateau (kappa c) (positiveBranchTailCap p c) D))
      (paperPositiveSelfStepMap hcond s) := by
  intro seq u V hseq hu hV hinput houtput
  let Ws : ℕ → ℝ → ℝ := fun n => paperPositiveSelfStepMap hcond s (seq n)
  let As : ∀ n, PaperStepAnalytic p c s.lam (MChi p) (kappa c) s.Λ
      (seq n) (seq n) (Ws n) := fun n => by
    rw [show Ws n = (paperPositiveSelfStepData hcond s (hseq n)).fixed.W by
      exact paperPositiveSelfStepMap_eq hcond s (hseq n)]
    exact paperStepAnalytic_of_core s.hlam
      (paperPositiveSelfStepData hcond s (hseq n)).fixed.analyticCore
  let K : ℝ := paperLowerPinnedStepLogSlopeCoeff c s.lam (kappa c)
    (positiveBranchTailCap p c) D (MChi p) s.B
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  have hMpos : 0 < MChi p := lt_of_lt_of_le zero_lt_one hcond.hM
  have hK : 0 ≤ K := paperLowerPinnedStepLogSlopeCoeff_nonneg
    s.hlam s.hrpκ s.hrmκ hcond.hκ0 (sub_pos.mpr hcond.hgap)
    hDpos hMpos.le s.hB
  have hmaps : ∀ n,
      InLowerPinnedC1UniformModulusWaveTrap (kappa c) (MChi p)
        (paperPositiveSelfStepModulus s)
        (lowerBarrierPlateau (kappa c) (positiveBranchTailCap p c) D) (Ws n) :=
    fun n => paperPositiveSelfStepMap_mapsTo hcond hD hD1 hplateau s (hseq n)
  have hWslog : ∀ n x, |deriv (Ws n) x| ≤ K * Ws n x := by
    intro n x
    have heq : Ws n = (paperPositiveSelfStepData hcond s (hseq n)).fixed.W :=
      paperPositiveSelfStepMap_eq hcond s (hseq n)
    rw [heq]
    exact (paperPositiveSelfStepData hcond s (hseq n)).deriv_abs_le_mul_self_of_lowerBound
      s.hlam s.hrpκ s.hrmκ hcond.hκ0 (sub_pos.mpr hcond.hgap)
      hDpos hMpos.le s.hB (by simpa only [heq] using (hmaps n).lower) x
  have hclosed := paperOneStep_closedGraph_of_stepAnalytic_inWaveTrap
    p c s.lam (MChi p) (kappa c) s.Λ K hMpos s.hΛ0 s.hlam
    (fun n => (hseq n).bare) hu.bare hV.bare As
    (fun n x => (hmaps n).bare.nonneg x)
    (fun n x => (hmaps n).bare.le_M x) hWslog
    hinput hinput (by simpa [Ws] using houtput)
  let d := paperPositiveSelfStepData hcond s hu
  have hdmap := paperPositiveSelfStepMap_mapsTo hcond hD hD1 hplateau s hu
  have hdlog : ∀ x, |deriv d.fixed.W x| ≤ K * d.fixed.W x :=
    d.deriv_abs_le_mul_self_of_lowerBound s.hlam s.hrpκ s.hrmκ
      hcond.hκ0 (sub_pos.mpr hcond.hgap) hDpos hMpos.le s.hB
      (by rw [← paperPositiveSelfStepMap_eq hcond s hu]; exact hdmap.lower)
  have hVrange : ∀ x, V x ∈ Set.Icc (0 : ℝ) (MChi p) :=
    fun x => ⟨hV.bare.nonneg x, hV.bare.le_M x⟩
  have hdrange : ∀ x, d.fixed.W x ∈ Set.Icc (0 : ℝ) (MChi p) :=
    fun x => ⟨(d.range x).1, (d.range x).2.trans (upperBarrier_le_M _ _ _)⟩
  have huniq : V = d.fixed.W :=
    paperImplicitStep_unique_positive_of_pinned_smooth
      s.hlam hMpos hu.bare (by simpa [K] using s.pinnedStep_small) hK
      hclosed.1 (d.step_op s.hlam) hclosed.2.1 (d.contDiff_two s.hlam)
      hVrange hdrange hclosed.2.2 hdlog
  calc
    V = d.fixed.W := huniq
    _ = paperPositiveSelfStepMap hcond s u :=
      (paperPositiveSelfStepMap_eq hcond s hu).symm
theorem paperPositiveSelfStepMap_continuousOn
    {p : CMParams} {c D : ℝ}
    (hcond : PositivePaperLemma42ExactConditions p c (kappa c)
      (positiveBranchTailCap p c) (MChi p))
    (hD : paperDMin p.χ (MChi p) (kappa c)
      (positiveBranchTailCap p c) p.m p.γ c < D)
    (hD1 : 1 ≤ D)
    (hplateau : ∀ x, lowerBarrierPlateau (kappa c)
      (positiveBranchTailCap p c) D x ≤ paper1PositivePlateauFloor p)
    (s : Paper1PositiveLocalStepScalarData p c D) :
    LocalUniformContinuousOn
      (InLowerPinnedC1UniformModulusWaveTrap (kappa c) (MChi p)
        (paperPositiveSelfStepModulus s)
        (lowerBarrierPlateau (kappa c) (positiveBranchTailCap p c) D))
      (paperPositiveSelfStepMap hcond s) :=
  (paperPositiveSelfStepMap_compactRange hcond hD hD1 hplateau s).continuousOn_of_closedGraph
    (paperPositiveSelfStepMap_closedGraph hcond hD hD1 hplateau s)
/-- Schauder--Tychonoff produces a fixed point of the genuine positive
self-step.  At the diagonal the exact paper step is the stationary frozen
wave equation. -/
theorem paperPositive_fixed_stationary_of_selfStep
    {p : CMParams} {c D : ℝ}
    (hcond : PositivePaperLemma42ExactConditions p c (kappa c)
      (positiveBranchTailCap p c) (MChi p))
    (hD : paperDMin p.χ (MChi p) (kappa c)
      (positiveBranchTailCap p c) p.m p.γ c < D)
    (hD1 : 1 ≤ D)
    (hplateau : ∀ x, lowerBarrierPlateau (kappa c)
      (positiveBranchTailCap p c) D x ≤ paper1PositivePlateauFloor p)
    (s : Paper1PositiveLocalStepScalarData p c D) :
    ∃ U,
      InLowerPinnedC1UniformModulusWaveTrap (kappa c) (MChi p)
        (paperPositiveSelfStepModulus s)
        (lowerBarrierPlateau (kappa c) (positiveBranchTailCap p c) D) U ∧
      paperPositiveSelfStepMap hcond s U = U ∧
      ∃ _A : PaperStepAnalytic p c s.lam (MChi p) (kappa c) s.Λ U U U,
        (∀ x, frozenWaveOperator p c U U x = 0) ∧ ContDiff ℝ 2 U := by
  let trap := InLowerPinnedC1UniformModulusWaveTrap (kappa c) (MChi p)
    (paperPositiveSelfStepModulus s)
    (lowerBarrierPlateau (kappa c) (positiveBranchTailCap p c) D)
  have hne : ∃ u, trap u :=
    paperPositiveC1UniformTrap_nonempty hcond hD hD1 hplateau s
  have hmap : ∀ u, trap u → trap (paperPositiveSelfStepMap hcond s u) :=
    fun _ hu => paperPositiveSelfStepMap_mapsTo hcond hD hD1 hplateau s hu
  obtain ⟨U, hU, hfix⟩ :=
    (InLowerPinnedC1UniformModulusWaveTrap.boundedConvexProfileTrapData hne).exists_fixed
      hmap (paperPositiveSelfStepMap_continuousOn hcond hD hD1 hplateau s)
      (paperPositiveSelfStepMap_compactRange hcond hD hD1 hplateau s)
  let d := paperPositiveSelfStepData hcond s hU
  have hdU : d.fixed.W = U := by
    calc
      d.fixed.W = paperPositiveSelfStepMap hcond s U :=
        (paperPositiveSelfStepMap_eq hcond s hU).symm
      _ = U := hfix
  have hA : PaperStepAnalytic p c s.lam (MChi p) (kappa c) s.Λ U U U := by
    simpa only [hdU] using paperStepAnalytic_of_core s.hlam d.fixed.analyticCore
  have hU2 : ContDiff ℝ 2 U := by simpa only [hdU] using d.contDiff_two s.hlam
  have hstep : ∀ x, paperImplicitStepOp p c (1 / s.lam) U U x = U x := by
    simpa only [hdU] using d.step_op s.hlam
  have hstat : ∀ x, frozenWaveOperator p c U U x = 0 :=
    frozenWaveOperator_eq_zero_of_paperImplicitStepOp_self
      p c s.lam U s.hlam hU.bare.cunif_bdd hU.bare.nonneg
      (hU2.differentiable (by norm_num))
      (fun x => frozenElliptic_deriv_differentiableAt p
        hU.bare.cunif_bdd hU.bare.nonneg x)
      (fun x => (hU2.differentiable (by norm_num) x).rpow_const
        (Or.inr p.hm)) hstep
  exact ⟨U, hU, hfix, hA, hstat, hU2⟩
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Set Topology Real
noncomputable section
namespace Chemotaxis.Paper1
/-- The positive Schauder fixed point approaches the positive equilibrium at
the left endpoint.  The proof is a translation-cluster contradiction; no
spatial monotonicity is used. -/
theorem positiveStationary_tendsto_atBot_one
    (p : CMParams) {c lam κ M κtilde D Λ : ℝ} {U : ℝ → ℝ}
    (hα : p.α = p.m + p.γ - 1)
    (hχ0 : 0 ≤ p.χ) (hχhalf : p.χ < 1 / 2)
    (hM : 0 < M) (hκ : 0 < κ) (hgap : 0 < κtilde - κ) (hD : 0 < D)
    (hU : InLowerPinnedC1UniformModulusWaveTrap κ M
      (max 1 Λ) (lowerBarrierPlateau κ κtilde D) U)
    (A : PaperStepAnalytic p c lam M κ Λ U U U)
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ)
    (hstat : ∀ x, frozenWaveOperator p c U U x = 0) :
    Tendsto U atBot (nhds 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  simp only [Real.dist_eq, not_lt] at hnot
  rw [frequently_atBot'] at hnot
  have hbad : ∀ n : ℕ, ∃ x, x < -(n : ℝ) ∧ ε ≤ |U x - 1| := by
    intro n
    exact hnot (-(n : ℝ))
  choose a ha hfar using hbad
  obtain ⟨sub, hsub, W, hconv, hWbdd, hW0, hWM, hWlower, hW2, hstatW⟩ :=
    positiveStationary_leftTranslationCluster p hM hκ hgap hD hU A
      hlam hΛ hstat ha
  let d := lowerBarrierRaw κ κtilde D (lowerBarrierXPlus κ κtilde D)
  have hd : 0 < d := lowerBarrierRaw_pos_at_xplus hκ hgap hD
  have hWone : W = fun _ => (1 : ℝ) :=
    positiveStationary_eq_one_of_uniformlyPositive p hα hχ0 hχhalf
      hM hd hWbdd hW0 hWM hWlower hW2 hstatW
  have hbadSub : ∀ n, ε ≤ |U (a (sub n)) - 1| := fun n => hfar (sub n)
  have hlimit0 : Tendsto (fun n => U (a (sub n))) atTop (nhds (W 0)) := by
    have := hconv.tendsto_at 0
    simpa using this
  have haway : ε ≤ |W 0 - 1| :=
    ge_of_tendsto (hlimit0.sub_const 1).abs (Eventually.of_forall hbadSub)
  rw [hWone] at haway
  norm_num at haway
  linarith
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter MeasureTheory Real Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- A pointwise positive bounded profile has a strictly positive whole-line
elliptic Green convolution. -/
theorem frozenElliptic_pos_of_pos
    (p : CMParams) {U : ℝ → ℝ}
    (hU : IsCUnifBdd U) (hU0 : ∀ x, 0 ≤ U x)
    (hUpos : ∀ x, 0 < U x) (x : ℝ) :
    0 < frozenElliptic p U x := by
  rw [frozenElliptic_eq_translated_integral p hU hU0 x]
  let F : ℝ → ℝ := fun t =>
    Real.exp (-1 * |t|) * (U (x + t)) ^ p.γ
  have hFint : Integrable F := by
    simpa [F] using
      frozenElliptic_translated_integrand_integrable p hU hU0 x
  have hFcont : Continuous F := by
    have hpow : Continuous (fun t : ℝ => (U (x + t)) ^ p.γ) :=
      (rpow_cunif_bdd_of_nonneg p hU hU0).1.comp
        (continuous_const.add continuous_id)
    exact (by fun_prop : Continuous (fun t : ℝ => Real.exp (-1 * |t|))).mul hpow
  have hF0 : 0 ≤ F := by
    intro t
    exact mul_nonneg (Real.exp_nonneg _)
      (Real.rpow_nonneg (hU0 (x + t)) _)
  have hFat0 : 0 < F 0 := by
    dsimp [F]
    simp only [abs_zero, mul_zero, Real.exp_zero, one_mul]
    simpa using Real.rpow_pos_of_pos (hUpos x) p.γ
  have hint : 0 < ∫ t : ℝ, F t :=
    integral_pos_of_integrable_nonneg_nonzero hFcont hFint hF0
      (x := 0) (ne_of_gt hFat0)
  positivity
/-- With positive attraction the paper-expanded constant upper branch is a
strict supersolution.  Strictness is the favorable diagonal term containing
the strictly positive elliptic convolution. -/
theorem paperWaveOperator_MChi_strict_neg_of_chi_pos
    (p : CMParams) {c κ : ℝ} {U : ℝ → ℝ}
    (hχ : 0 < p.χ) (hχ1 : p.χ < 1)
    (hα : p.α = p.m + p.γ - 1)
    (hU : InWaveTrapSet κ (MChi p) U)
    (hUpos : ∀ x, 0 < U x) (x : ℝ) :
    paperWaveOperator p c U (fun _ => MChi p) x < 0 := by
  rw [paperWaveOperator_const_eq p hU.cunif_bdd hU.nonneg x]
  have hM : 0 < MChi p := MChi_pos_of_chi_lt_one p hχ1
  have hV : 0 < frozenElliptic p U x :=
    frozenElliptic_pos_of_pos p hU.cunif_bdd hU.nonneg hUpos x
  have hMα : (MChi p) ^ p.α = 1 / (1 - p.χ) :=
    MChi_rpow_alpha_eq_one_div_one_sub_chi p hχ.le hχ1
  have hden : 1 - p.χ ≠ 0 := ne_of_gt (by linarith)
  have hm : 0 < (MChi p) ^ (p.m - 1) :=
    Real.rpow_pos_of_pos hM _
  rw [← hα]
  calc
    MChi p *
          (1 - p.χ * (MChi p) ^ (p.m - 1) * frozenElliptic p U x -
            ((MChi p) ^ p.α - p.χ * (MChi p) ^ p.α)) =
        -(MChi p * p.χ * (MChi p) ^ (p.m - 1) *
          frozenElliptic p U x) := by
      rw [hMα]
      field_simp [hden]
      ring
    _ < 0 := neg_neg_of_pos (by positivity)
/-- Scalar strong maximum principle at `chi = 0`, requiring only the
nonmonotone wave-trap bounds. -/
theorem stationaryProfile_strictlyBelow_one_of_chi_zero_waveTrap
    {p : CMParams} {c κ : ℝ} {U : ℝ → ℝ}
    (hchi : p.χ = 0)
    (hU : InWaveTrapSet κ 1 U)
    (hstat : ∀ x, frozenWaveOperator p c U U x = 0)
    (hU_diff : Differentiable ℝ U)
    (hUd_diff : Differentiable ℝ (deriv U))
    (hlim : Tendsto U atTop (nhds 0)) :
    ∀ x, U x < 1 := by
  let Q : ℝ → ℝ := fun x => 1 - U x
  have hQ_nonneg : ∀ x, 0 ≤ Q x := by
    intro x
    exact sub_nonneg.mpr (hU.le_M x)
  have hQ_diff : Differentiable ℝ Q := by
    intro x
    exact (differentiableAt_const (c := (1 : ℝ))).sub (hU_diff x)
  have hQ_deriv : deriv Q = fun x => -deriv U x := by
    funext x
    simp [Q]
  have hQd_diff : Differentiable ℝ (deriv Q) := by
    rw [hQ_deriv]
    exact hUd_diff.neg
  let A : ℝ := |c|
  let B : ℝ := rpowLip p.α 1
  have hA : 0 ≤ A := abs_nonneg c
  have hB : 0 ≤ B := rpowLip_nonneg p.hα zero_le_one
  have hsecond : ∀ x,
      |deriv (deriv Q) x| ≤ A * |deriv Q x| + B * |Q x| := by
    intro x
    have hstatx := hstat x
    unfold frozenWaveOperator at hstatx
    rw [hchi] at hstatx
    simp only [zero_mul, sub_zero] at hstatx
    have hiter : iteratedDeriv 2 U x = deriv (deriv U) x := by
      simp [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [hiter] at hstatx
    have hUdd : deriv (deriv U) x =
        -c * deriv U x - U x * (1 - (U x) ^ p.α) := by
      linarith
    have hQdd : deriv (deriv Q) x = -deriv (deriv U) x := by
      rw [hQ_deriv]
      exact ((hUd_diff x).hasDerivAt.neg).deriv
    have hQformula :
        deriv (deriv Q) x =
          -c * deriv Q x + U x * (1 - (U x) ^ p.α) := by
      rw [hQdd, hUdd, congrFun hQ_deriv x]
      ring
    have hUx : U x ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨hU.nonneg x, hU.le_M x⟩
    have hOne : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
    have hLip := rpow_m_lipschitz_on_Icc
      (m := p.α) (M := (1 : ℝ)) p.hα zero_le_one
    have hdistE := hLip hUx hOne
    rw [edist_dist, edist_dist] at hdistE
    have hdist :
        dist ((U x) ^ p.α) ((1 : ℝ) ^ p.α) ≤
          (Real.toNNReal (rpowLip p.α 1) : ℝ) * dist (U x) 1 := by
      have hraw := hdistE
      rw [← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at hraw
      exact hraw
    rw [Real.coe_toNNReal _ hB] at hdist
    have hpow : |1 - (U x) ^ p.α| ≤ B * |Q x| := by
      simpa [B, Q, Real.dist_eq, abs_sub_comm] using hdist
    have hUabs : |U x| ≤ 1 := by
      rw [abs_of_nonneg (hU.nonneg x)]
      exact hU.le_M x
    have hreact : |U x * (1 - (U x) ^ p.α)| ≤ B * |Q x| := by
      rw [abs_mul]
      calc
        |U x| * |1 - (U x) ^ p.α| ≤ 1 * (B * |Q x|) :=
          mul_le_mul hUabs hpow (abs_nonneg _) (by positivity)
        _ = B * |Q x| := one_mul _
    rw [hQformula]
    calc
      |-c * deriv Q x + U x * (1 - (U x) ^ p.α)| ≤
          |-c * deriv Q x| + |U x * (1 - (U x) ^ p.α)| :=
        abs_add_le _ _
      _ ≤ |c| * |deriv Q x| + B * |Q x| := by
        rw [abs_mul, abs_neg]
        exact add_le_add le_rfl hreact
      _ = A * |deriv Q x| + B * |Q x| := rfl
  have hlin : StationaryLinearGronwallProfileData Q :=
    stationaryLinearGronwallProfileData_of_second_deriv_abs_le
      hQd_diff hA hB hsecond
  have hQ_nontriv : ProfileNontrivial Q := by
    by_contra hnot
    simp only [ProfileNontrivial, not_exists, not_lt] at hnot
    have hQzero : ∀ x, Q x = 0 := by
      intro x
      exact le_antisymm (hnot x) (hQ_nonneg x)
    have hUone : U = fun _ : ℝ => (1 : ℝ) := by
      funext x
      have hx := hQzero x
      dsimp [Q] at hx
      linarith
    have hlim_one : Tendsto U atTop (nhds (1 : ℝ)) := by
      rw [hUone]
      exact tendsto_const_nhds
    have hbad : (1 : ℝ) = 0 := tendsto_nhds_unique hlim_one hlim
    norm_num at hbad
  have hQpos : ∀ x, 0 < Q x :=
    stationaryProfile_strictlyPositive_of_linearGronwall
      hQ_nonneg hQ_diff hQd_diff hlin hQ_nontriv
  intro x
  have hx := hQpos x
  dsimp [Q] at hx
  linarith
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Real Set Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Pointwise comparison of the paper-expanded operator at a smooth contact.
Every lower-order coefficient agrees at contact, leaving only the second
derivative inequality. -/
theorem paperWaveOperator_le_of_contact
    (p : CMParams) {c x : ℝ} {u W B : ℝ → ℝ}
    (hvalue : W x = B x)
    (hderiv : deriv W x = deriv B x)
    (hsecond : iteratedDeriv 2 W x ≤ iteratedDeriv 2 B x) :
    paperWaveOperator p c u W x ≤ paperWaveOperator p c u B x := by
  unfold paperWaveOperator
  dsimp only
  rw [hvalue, hderiv]
  linarith
/-- A differentiable profile below the nonsmooth upper barrier cannot touch
its corner.  Spatial monotonicity is not used. -/
theorem upperBarrier_interfaceNoContact_of_waveTrap
    {κ M : ℝ} {U : ℝ → ℝ}
    (hκ : 0 < κ) (hM : 0 < M)
    (hU : InWaveTrapSet κ M U)
    (hUdiff : Differentiable ℝ U) :
    ∀ x, Real.exp (-κ * x) = M → U x = M → False := by
  intro x hx hUx
  have hbarrier : upperBarrier κ M x = M :=
    upperBarrier_eq_M_of_le_exp hx.ge
  have hlocal : IsLocalMax (fun y => U y - upperBarrier κ M y) x := by
    dsimp [IsLocalMax, IsMaxFilter]
    refine Eventually.of_forall fun y => ?_
    have hy : U y - upperBarrier κ M y ≤ 0 :=
      sub_nonpos.mpr (hU.le_upperBarrier y)
    have hx0 : U x - upperBarrier κ M x = 0 := by
      rw [hUx, hbarrier, sub_self]
    simpa [hx0] using hy
  exact maxSub_upperBarrier_ne_interface hκ hM (hUdiff x) hlocal hx
/-- At a contact in the smooth exponential branch, stationarity and the
strict whole-line paper super-barrier are incompatible. -/
theorem positiveStationary_no_exp_upperBarrier_contact
    (p : CMParams) {c κ M : ℝ} {U : ℝ → ℝ}
    (hχ0 : 0 ≤ p.χ) (hχ : p.χ < chiStar p)
    (hα : p.α = p.m + p.γ - 1)
    (hκ : 0 < κ) (hκ1 : κ < 1) (hc : c = κ + κ⁻¹)
    (hU : InWaveTrapSet κ M U)
    (hU2 : ContDiff ℝ 2 U)
    (hpaper : ∀ x, paperWaveOperator p c U U x = 0) :
    ∀ x, Real.exp (-κ * x) < M →
      U x = Real.exp (-κ * x) → False := by
  intro x hx hUx
  have hEq : upperBarrier κ M =ᶠ[nhds x] expDecay κ :=
    upperBarrier_eventuallyEq_exp_of_lt hx
  have hUxE : U x = expDecay κ x := by
    simpa [expDecay] using hUx
  have hlocal : IsLocalMax (fun y => U y - expDecay κ y) x := by
    dsimp [IsLocalMax, IsMaxFilter]
    have hx0 : U x - expDecay κ x = 0 := by rw [hUxE, sub_self]
    filter_upwards [hEq] with y hy
    have hyle : U y - upperBarrier κ M y ≤ 0 :=
      sub_nonpos.mpr (hU.le_upperBarrier y)
    have hyle' : U y - expDecay κ y ≤ 0 := by simpa [hy] using hyle
    simpa [hx0] using hyle'
  have hfirst0 : deriv (fun y => U y - expDecay κ y) x = 0 :=
    hlocal.deriv_eq_zero
  have hfirstEq : deriv (fun y => U y - expDecay κ y) x =
      deriv U x - deriv (expDecay κ) x :=
    deriv_sub (hU2.differentiable (by norm_num) x)
      ((expDecay_hasDerivAt κ x).differentiableAt)
  have hfirst : deriv U x = deriv (expDecay κ) x := by
    rw [hfirstEq] at hfirst0
    linarith
  have hE2 : ContDiffAt ℝ 2 (expDecay κ) x := by
    have hsimpa := (by fun_prop : ContDiffAt ℝ 2 (fun y : ℝ => Real.exp (-κ * y)) x)
    simp only [neg_mul] at hsimpa ⊢; exact hsimpa
  have hsecond : iteratedDeriv 2 U x ≤
      iteratedDeriv 2 (expDecay κ) x :=
    iteratedDeriv2_le_of_isLocalMax_sub hU2.contDiffAt hE2 hlocal
  have hBvalue : expDecay κ x = upperBarrier κ M x := by
    rw [upperBarrier_eq_exp_of_exp_le hx.le]
    simp [expDecay]
  have hBderiv : deriv (expDecay κ) x =
      deriv (upperBarrier κ M) x := by
    rw [upperBarrier_deriv_eq_exp_of_lt hx, expDecay_deriv]
  have hBsecond : iteratedDeriv 2 (expDecay κ) x =
      iteratedDeriv 2 (upperBarrier κ M) x := by
    rw [upperBarrier_iteratedDeriv_two_eq_exp_of_lt hx,
      expDecay_iteratedDeriv_two]
  have hcompare : paperWaveOperator p c U U x ≤
      paperWaveOperator p c U (upperBarrier κ M) x :=
    paperWaveOperator_le_of_contact p
      (hUxE.trans hBvalue) (hfirst.trans hBderiv)
      (hsecond.trans_eq hBsecond)
  have hstrict : paperWaveOperator p c U (upperBarrier κ M) x < 0 :=
    paperWaveOperator_upperBarrier_exp_region_strict_pos
      p hχ0 hχ hα hκ hκ1 hc hU hx
  rw [hpaper x] at hcompare
  linarith
/-- A positive-attraction stationary profile cannot touch the smooth constant
branch of the canonical upper barrier. -/
theorem positiveStationary_no_const_upperBarrier_contact_of_chi_pos
    (p : CMParams) {c κ : ℝ} {U : ℝ → ℝ}
    (hχ : 0 < p.χ) (hχ1 : p.χ < 1)
    (hα : p.α = p.m + p.γ - 1)
    (hU : InWaveTrapSet κ (MChi p) U)
    (hUpos : ∀ x, 0 < U x)
    (hU2 : ContDiff ℝ 2 U)
    (hpaper : ∀ x, paperWaveOperator p c U U x = 0) :
    ∀ x, U x = MChi p → False := by
  intro x hUx
  have hlocal : IsLocalMax U x := by
    dsimp [IsLocalMax, IsMaxFilter]
    exact Eventually.of_forall fun y => by
      simpa [hUx] using hU.le_M y
  have hfirst : deriv U x = 0 := hlocal.deriv_eq_zero
  have hsecond : iteratedDeriv 2 U x ≤ 0 :=
    iteratedDeriv2_nonpos_of_isLocalMax hlocal
      (hU2.continuous.continuousAt)
  have hconst2 : iteratedDeriv 2 (fun _ : ℝ => MChi p) x = 0 := by
    simp [iteratedDeriv_succ, iteratedDeriv_zero]
  have hcompare : paperWaveOperator p c U U x ≤
      paperWaveOperator p c U (fun _ => MChi p) x := by
    apply paperWaveOperator_le_of_contact p
    · simpa using hUx
    · simpa using hfirst
    · rw [hconst2]
      exact hsecond
  have hstrict := paperWaveOperator_MChi_strict_neg_of_chi_pos
    p (c := c) hχ hχ1 hα hU hUpos x
  rw [hpaper x] at hcompare
  linarith
/-- The nonmonotone positive Schauder profile lies strictly below the
canonical nonsmooth upper barrier at every finite point. -/
theorem positiveStationary_strict_upperBarrier
    (p : CMParams) {c : ℝ} {U : ℝ → ℝ}
    (hα : p.α = p.m + p.γ - 1)
    (hχ0 : 0 ≤ p.χ)
    (hχsmall : p.χ < min (1 / 2 : ℝ) (chiStar p))
    (hc : 2 < c)
    (hU : InWaveTrapSet (kappa c) (MChi p) U)
    (hUpos : ∀ x, 0 < U x)
    (hU2 : ContDiff ℝ 2 U)
    (hstat : ∀ x, frozenWaveOperator p c U U x = 0)
    (hright : Tendsto U atTop (nhds 0)) :
    ∀ x, U x < upperBarrier (kappa c) (MChi p) x := by
  have hχ1 : p.χ < 1 := by
    have hhalf : p.χ < (1 / 2 : ℝ) :=
      lt_of_lt_of_le hχsmall (min_le_left _ _)
    linarith
  have hM : 0 < MChi p := MChi_pos_of_chi_lt_one p hχ1
  have hκ : 0 < kappa c := kappa_pos_of_two_lt hc
  have hκ1 : kappa c < 1 := kappa_lt_one_of_two_lt hc
  have hspeed : c = kappa c + (kappa c)⁻¹ :=
    (kappa_add_inv_eq_of_two_lt hc).symm
  have hχstar : p.χ < chiStar p :=
    lt_of_lt_of_le hχsmall (min_le_right _ _)
  have hpaper : ∀ x, paperWaveOperator p c U U x = 0 := by
    intro x
    rw [paperWaveOperator_eq_frozenWaveOperator_at_fixed_point p x
      hU.cunif_bdd hU.nonneg
      (hU2.differentiable (by norm_num) x)
      (frozenElliptic_deriv_differentiableAt p hU.cunif_bdd hU.nonneg x)
      ((hU2.differentiable (by norm_num) x).rpow_const (Or.inr p.hm))]
    exact hstat x
  intro x
  have hle : U x ≤ upperBarrier (kappa c) (MChi p) x :=
    hU.le_upperBarrier x
  by_cases hlt : U x < upperBarrier (kappa c) (MChi p) x
  · exact hlt
  have hcontact : U x = upperBarrier (kappa c) (MChi p) x :=
    le_antisymm hle (le_of_not_gt hlt)
  rcases lt_trichotomy (Real.exp (-(kappa c) * x)) (MChi p) with
      hexp | hinterface | hconst
  · have hbar : upperBarrier (kappa c) (MChi p) x =
        Real.exp (-(kappa c) * x) :=
      upperBarrier_eq_exp_of_exp_le hexp.le
    have hUx : U x = Real.exp (-(kappa c) * x) := hcontact.trans hbar
    exact False.elim (positiveStationary_no_exp_upperBarrier_contact
      p hχ0 hχstar hα hκ hκ1 hspeed hU hU2 hpaper x hexp hUx)
  · have hbar : upperBarrier (kappa c) (MChi p) x = MChi p :=
      upperBarrier_eq_M_of_le_exp hinterface.ge
    have hUx : U x = MChi p := hcontact.trans hbar
    exact False.elim (upperBarrier_interfaceNoContact_of_waveTrap
      hκ hM hU (hU2.differentiable (by norm_num)) x hinterface hUx)
  · have hbar : upperBarrier (kappa c) (MChi p) x = MChi p :=
      upperBarrier_eq_M_of_le_exp hconst.le
    have hUx : U x = MChi p := hcontact.trans hbar
    by_cases hχzero : p.χ = 0
    · have hMone : MChi p = 1 :=
        MChi_eq_one_of_chi_nonpos p (by linarith)
      have hUone : InWaveTrapSet (kappa c) 1 U := by
        simpa [hMone] using hU
      have hstrictOne := stationaryProfile_strictlyBelow_one_of_chi_zero_waveTrap
        hχzero hUone hstat (hU2.differentiable (by norm_num))
        (by
          have hU2' : ContDiff ℝ ((1 : ℕ∞) + 1) U := by (have hsimpa := hU2;
                                                         simp only [WithTop.coe_one] at hsimpa ⊢;
                                                         exact hsimpa)
          exact (contDiff_succ_iff_deriv.mp hU2').2.2.differentiable
            (by norm_num))
        hright x
      rw [hMone] at hUx
      exact False.elim ((ne_of_lt hstrictOne) hUx)
    · have hχpos : 0 < p.χ := lt_of_le_of_ne hχ0 (Ne.symm hχzero)
      exact False.elim
        (positiveStationary_no_const_upperBarrier_contact_of_chi_pos
          p hχpos hχ1 hα hU hUpos hU2 hpaper x hUx)
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.Paper1
open Filter Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- Barbalat on the right half-line: a differentiable profile with a finite
limit and globally Lipschitz first derivative has derivative tending to zero.
The Lipschitz estimate is supplied here by a uniform second-derivative bound. -/
theorem deriv_tendsto_atTop_zero_of_tail_of_second_bound
    {U : ℝ → ℝ} {L C : ℝ}
    (hlim : Tendsto U atTop (nhds L))
    (hU_diff : Differentiable ℝ U)
    (hU'_diff : Differentiable ℝ (deriv U))
    (hC_nonneg : 0 ≤ C)
    (hU''_bound : ∀ x, |deriv (deriv U) x| ≤ C) :
    Tendsto (deriv U) atTop (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := ε / (2 * (C + 1)) with hδ_def
  have hC1_pos : 0 < C + 1 := by linarith
  have hden_pos : 0 < 2 * (C + 1) := by positivity
  have hδ_pos : 0 < δ := by
    rw [hδ_def]
    exact div_pos hε hden_pos
  have hCδ_le : C * δ ≤ ε / 2 := by
    rw [hδ_def]
    have hden_ne : 2 * (C + 1) ≠ 0 := ne_of_gt hden_pos
    field_simp [hden_ne]
    nlinarith [hC_nonneg, hε.le]
  set drop : ℝ := (ε / 2) * δ with hdrop_def
  have hdrop_pos : 0 < drop := by
    rw [hdrop_def]
    positivity
  set η : ℝ := drop / 4 with hη_def
  have hη_pos : 0 < η := by
    rw [hη_def]
    positivity
  have htail_event : ∀ᶠ x in atTop, dist (U x) L < η :=
    Metric.tendsto_nhds.mp hlim η hη_pos
  rcases Filter.eventually_atTop.mp htail_event with ⟨A, hA⟩
  rw [Filter.eventually_atTop]
  refine ⟨A, ?_⟩
  intro x hx
  rw [Real.dist_eq, sub_zero]
  by_contra hnot
  have hxabs : ε ≤ |deriv U x| := le_of_not_gt hnot
  let b : ℝ := x + δ
  have hxb : x < b := by simp [b, hδ_pos]
  have hbA : A ≤ b := le_trans hx hxb.le
  have hxclose : |U x - L| < η := by
    simpa [Real.dist_eq] using hA x hx
  have hbclose : |U b - L| < η := by
    simpa [Real.dist_eq] using hA b hbA
  have hub : |U b - U x| < drop := by
    have htri : |U b - U x| ≤ |U b - L| + |U x - L| := by
      calc
        |U b - U x| = |(U b - L) - (U x - L)| := by ring_nf
        _ ≤ |U b - L| + |U x - L| := abs_sub _ _
    have hsum : |U b - L| + |U x - L| < 2 * η := by linarith
    have heta_drop : 2 * η < drop := by rw [hη_def]; linarith
    exact lt_of_le_of_lt htri (lt_trans hsum heta_drop)
  obtain ⟨y, hy, hyderiv⟩ :=
    exists_deriv_eq_slope U hxb hU_diff.continuous.continuousOn
      hU_diff.differentiableOn
  have hderiv_lip : |deriv U y - deriv U x| ≤ C * |y - x| := by
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
      (s := Set.univ) (f := deriv U) (C := C)
      (fun z _hz => hU'_diff z)
      (fun z _hz => by
        simpa [Real.norm_eq_abs] using hU''_bound z)
      convex_univ (by simp : y ∈ (Set.univ : Set ℝ))
      (by simp : x ∈ (Set.univ : Set ℝ))
    have hmv' : |deriv U x - deriv U y| ≤ C * |x - y| := by
      simpa [Real.norm_eq_abs] using hmv
    calc
      |deriv U y - deriv U x| = |deriv U x - deriv U y| :=
        abs_sub_comm _ _
      _ ≤ C * |x - y| := hmv'
      _ = C * |y - x| := by rw [abs_sub_comm x y]
  have hyx_lt : |y - x| < δ := by
    have hyx : x < y := hy.1
    have hyb : y < b := hy.2
    rw [abs_of_pos (sub_pos.mpr hyx)]
    dsimp [b] at hyb
    linarith
  have hderiv_close : |deriv U y - deriv U x| ≤ ε / 2 :=
    le_trans hderiv_lip
      (le_trans (mul_le_mul_of_nonneg_left hyx_lt.le hC_nonneg) hCδ_le)
  have hyabs : ε / 2 ≤ |deriv U y| := by
    have htri : |deriv U x| ≤
        |deriv U x - deriv U y| + |deriv U y| := by
      calc
        |deriv U x| =
            |(deriv U x - deriv U y) + deriv U y| := by ring_nf
        _ ≤ |deriv U x - deriv U y| + |deriv U y| := abs_add_le _ _
    have habsdiff : |deriv U x| - |deriv U y| ≤
        |deriv U x - deriv U y| := sub_le_iff_le_add.mpr htri
    have hsymm : |deriv U x - deriv U y| =
        |deriv U y - deriv U x| := by rw [abs_sub_comm]
    rw [hsymm] at habsdiff
    linarith
  have hslope_abs : |deriv U y| = |U b - U x| / δ := by
    have hbx : |b - x| = δ := by
      rw [abs_of_pos (sub_pos.mpr hxb)]
      dsimp [b]
      ring
    rw [hyderiv, abs_div, hbx]
  rw [hslope_abs] at hyabs
  have hlb : drop ≤ |U b - U x| := by
    rw [hdrop_def]
    exact (le_div_iff₀ hδ_pos).mp hyabs
  exact (not_lt_of_ge hlb) hub
/-- Left-half-line counterpart of
`deriv_tendsto_atTop_zero_of_tail_of_second_bound`. -/
theorem deriv_tendsto_atBot_zero_of_tail_of_second_bound
    {U : ℝ → ℝ} {L C : ℝ}
    (hlim : Tendsto U atBot (nhds L))
    (hU_diff : Differentiable ℝ U)
    (hU'_diff : Differentiable ℝ (deriv U))
    (hC_nonneg : 0 ≤ C)
    (hU''_bound : ∀ x, |deriv (deriv U) x| ≤ C) :
    Tendsto (deriv U) atBot (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := ε / (2 * (C + 1)) with hδ_def
  have hC1_pos : 0 < C + 1 := by linarith
  have hden_pos : 0 < 2 * (C + 1) := by positivity
  have hδ_pos : 0 < δ := by
    rw [hδ_def]
    exact div_pos hε hden_pos
  have hCδ_le : C * δ ≤ ε / 2 := by
    rw [hδ_def]
    have hden_ne : 2 * (C + 1) ≠ 0 := ne_of_gt hden_pos
    field_simp [hden_ne]
    nlinarith [hC_nonneg, hε.le]
  set drop : ℝ := (ε / 2) * δ with hdrop_def
  have hdrop_pos : 0 < drop := by
    rw [hdrop_def]
    positivity
  set η : ℝ := drop / 4 with hη_def
  have hη_pos : 0 < η := by
    rw [hη_def]
    positivity
  have htail_event : ∀ᶠ x in atBot, dist (U x) L < η :=
    Metric.tendsto_nhds.mp hlim η hη_pos
  rcases Filter.eventually_atBot.mp htail_event with ⟨A, hA⟩
  rw [Filter.eventually_atBot]
  refine ⟨A - δ, ?_⟩
  intro x hx
  rw [Real.dist_eq, sub_zero]
  by_contra hnot
  have hxabs : ε ≤ |deriv U x| := le_of_not_gt hnot
  let b : ℝ := x + δ
  have hxb : x < b := by simp [b, hδ_pos]
  have hxA : x ≤ A := by linarith
  have hbA : b ≤ A := by dsimp [b]; linarith
  have hxclose : |U x - L| < η := by
    simpa [Real.dist_eq] using hA x hxA
  have hbclose : |U b - L| < η := by
    simpa [Real.dist_eq] using hA b hbA
  have hub : |U b - U x| < drop := by
    have htri : |U b - U x| ≤ |U b - L| + |U x - L| := by
      calc
        |U b - U x| = |(U b - L) - (U x - L)| := by ring_nf
        _ ≤ |U b - L| + |U x - L| := abs_sub _ _
    have hsum : |U b - L| + |U x - L| < 2 * η := by linarith
    have heta_drop : 2 * η < drop := by rw [hη_def]; linarith
    exact lt_of_le_of_lt htri (lt_trans hsum heta_drop)
  obtain ⟨y, hy, hyderiv⟩ :=
    exists_deriv_eq_slope U hxb hU_diff.continuous.continuousOn
      hU_diff.differentiableOn
  have hderiv_lip : |deriv U y - deriv U x| ≤ C * |y - x| := by
    have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
      (s := Set.univ) (f := deriv U) (C := C)
      (fun z _hz => hU'_diff z)
      (fun z _hz => by
        simpa [Real.norm_eq_abs] using hU''_bound z)
      convex_univ (by simp : y ∈ (Set.univ : Set ℝ))
      (by simp : x ∈ (Set.univ : Set ℝ))
    have hmv' : |deriv U x - deriv U y| ≤ C * |x - y| := by
      simpa [Real.norm_eq_abs] using hmv
    calc
      |deriv U y - deriv U x| = |deriv U x - deriv U y| :=
        abs_sub_comm _ _
      _ ≤ C * |x - y| := hmv'
      _ = C * |y - x| := by rw [abs_sub_comm x y]
  have hyx_lt : |y - x| < δ := by
    have hyx : x < y := hy.1
    have hyb : y < b := hy.2
    rw [abs_of_pos (sub_pos.mpr hyx)]
    dsimp [b] at hyb
    linarith
  have hderiv_close : |deriv U y - deriv U x| ≤ ε / 2 :=
    le_trans hderiv_lip
      (le_trans (mul_le_mul_of_nonneg_left hyx_lt.le hC_nonneg) hCδ_le)
  have hyabs : ε / 2 ≤ |deriv U y| := by
    have htri : |deriv U x| ≤
        |deriv U x - deriv U y| + |deriv U y| := by
      calc
        |deriv U x| =
            |(deriv U x - deriv U y) + deriv U y| := by ring_nf
        _ ≤ |deriv U x - deriv U y| + |deriv U y| := abs_add_le _ _
    have habsdiff : |deriv U x| - |deriv U y| ≤
        |deriv U x - deriv U y| := sub_le_iff_le_add.mpr htri
    have hsymm : |deriv U x - deriv U y| =
        |deriv U y - deriv U x| := by rw [abs_sub_comm]
    rw [hsymm] at habsdiff
    linarith
  have hslope_abs : |deriv U y| = |U b - U x| / δ := by
    have hbx : |b - x| = δ := by
      rw [abs_of_pos (sub_pos.mpr hxb)]
      dsimp [b]
      ring
    rw [hyderiv, abs_div, hbx]
  rw [hslope_abs] at hyabs
  have hlb : drop ≤ |U b - U x| := by
    rw [hdrop_def]
    exact (le_div_iff₀ hδ_pos).mp hyabs
  exact (not_lt_of_ge hlb) hub
/-- A bounded Green step whose profile has finite limits is flat at both
ends.  Boundedness of the Green source gives a global second-derivative bound,
so the two preceding Barbalat lemmas apply without any monotonicity premise. -/
theorem PaperStepAnalytic.deriv_tends_zero_of_profile_limits
    {p : CMParams} {c lam M κ Λ : ℝ} {u Z W : ℝ → ℝ}
    (ha : PaperStepAnalytic p c lam M κ Λ u Z W)
    (hlam : 0 < lam) (hM : 0 ≤ M)
    (hWbound : ∀ x, |W x| ≤ M)
    (hW2 : ContDiff ℝ 2 W)
    {La Lb : ℝ}
    (hbot : Tendsto W atBot (nhds La))
    (htop : Tendsto W atTop (nhds Lb)) :
    Tendsto (deriv W) atTop (nhds 0) ∧
      Tendsto (deriv W) atBot (nhds 0) := by
  obtain ⟨B, hRbound, _hΛeq⟩ := ha.R_bound
  have hB : 0 ≤ B := le_trans (abs_nonneg (ha.R 0)) (hRbound 0)
  have hΛ : 0 ≤ Λ :=
    le_trans (abs_nonneg (deriv W 0))
      (paperStep_deriv_le (c := c) (lam := lam) hlam ha 0)
  let C : ℝ := |c| * Λ + lam * M + B
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hW_diff : Differentiable ℝ W := hW2.differentiable (by norm_num)
  have hW'_diff : Differentiable ℝ (deriv W) := by
    simpa [iteratedDeriv_one] using
      hW2.differentiable_iteratedDeriv 1 (by norm_num)
  have hW'' : ∀ x, |deriv (deriv W) x| ≤ C := by
    intro x
    have heq : deriv (deriv W) x =
        -c * deriv W x + lam * W x - ha.R x := by
      have hres := greenConv_variation_negative
        (c := c) (lam := lam) hlam ha.R_cont ha.R_hi ha.R_lo x
      have hiter : iteratedDeriv 2 (greenConv c lam ha.R) x =
          deriv (deriv (greenConv c lam ha.R)) x := by
        rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ,
          iteratedDeriv_one]
      rw [hiter] at hres
      have hval : W x = greenConv c lam ha.R x :=
        congrFun ha.green_repr x
      have hderiv : deriv W x = deriv (greenConv c lam ha.R) x :=
        congrArg (fun f : ℝ → ℝ => deriv f x) ha.green_repr
      have hderiv2 : deriv (deriv W) x =
          deriv (deriv (greenConv c lam ha.R)) x :=
        congrArg (fun f : ℝ → ℝ => deriv (deriv f) x) ha.green_repr
      rw [hderiv2, hderiv, hval]
      linarith
    rw [heq]
    have htri :
        |-c * deriv W x + lam * W x - ha.R x| ≤
          |-c * deriv W x| + |lam * W x| + |ha.R x| := by
      calc
        |-c * deriv W x + lam * W x - ha.R x|
            ≤ |-c * deriv W x + lam * W x| + |-ha.R x| :=
              abs_add_le _ _
        _ ≤ (|-c * deriv W x| + |lam * W x|) + |-ha.R x| :=
              add_le_add (abs_add_le _ _) le_rfl
        _ = |-c * deriv W x| + |lam * W x| + |ha.R x| := by
              rw [abs_neg]
    refine htri.trans ?_
    have hderiv := paperStep_deriv_le (c := c) (lam := lam) hlam ha x
    have hcabs : 0 ≤ |c| := abs_nonneg c
    have hlam0 : 0 ≤ lam := hlam.le
    calc
      |-c * deriv W x| + |lam * W x| + |ha.R x| =
          |c| * |deriv W x| + lam * |W x| + |ha.R x| := by
            rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hlam0]
      _ ≤ |c| * Λ + lam * M + B :=
          add_le_add
            (add_le_add
              (mul_le_mul_of_nonneg_left hderiv hcabs)
              (mul_le_mul_of_nonneg_left (hWbound x) hlam0))
            (hRbound x)
      _ = C := rfl
  exact
    ⟨deriv_tendsto_atTop_zero_of_tail_of_second_bound
        htop hW_diff hW'_diff hC hW'',
      deriv_tendsto_atBot_zero_of_tail_of_second_bound
        hbot hW_diff hW'_diff hC hW''⟩
/-- The regularity package used in Section 5 is automatic for a stationary
profile produced by a bounded whole-line Green self-step. -/
theorem FrozenStationaryWaveProfile.travelingWaveRegularity_of_green_step
    {p : CMParams} {c lam κ Λ : ℝ} {U : ℝ → ℝ}
    (hprofile : FrozenStationaryWaveProfile p c U)
    (ha : PaperStepAnalytic p c lam (MChi p) κ Λ U U U)
    (hlam : 0 < lam)
    (htrap : InWaveTrapSet κ (MChi p) U)
    (hU2 : ContDiff ℝ 2 U)
    (hV2 : ContDiff ℝ 2 (frozenElliptic p U)) :
    TravelingWaveRegularity p c U (frozenElliptic p U) := by
  have hMpos : 0 < MChi p :=
    lt_of_lt_of_le (hprofile.U_pos 0) (htrap.le_M 0)
  have hUabs : ∀ x, |U x| ≤ MChi p := by
    intro x
    rw [abs_of_nonneg (htrap.nonneg x)]
    exact htrap.le_M x
  have htails : Tendsto (deriv U) atTop (nhds 0) ∧
      Tendsto (deriv U) atBot (nhds 0) :=
    ha.deriv_tends_zero_of_profile_limits hlam hMpos.le hUabs hU2
      hprofile.lim_neg_inf.1 hprofile.lim_pos_inf.1
  have hUdiff : Differentiable ℝ U := hU2.differentiable (by norm_num)
  have hUderivDiff : Differentiable ℝ (deriv U) := by
    simpa [iteratedDeriv_one] using
      hU2.differentiable_iteratedDeriv 1 (by norm_num)
  have hVdiff : Differentiable ℝ (frozenElliptic p U) :=
    hV2.differentiable (by norm_num)
  have hVderivDiff : Differentiable ℝ (deriv (frozenElliptic p U)) := by
    simpa [iteratedDeriv_one] using
      hV2.differentiable_iteratedDeriv 1 (by norm_num)
  refine
    { U_diff := hUdiff
      U_cont := hUdiff.continuous
      V_diff := hVdiff
      V_deriv_diff := hVderivDiff
      deriv_U_cont := hUderivDiff.continuous
      deriv_U_diff := hUderivDiff
      deriv_U_tendszero := htails
      V_nn := ?_
      V_bound := ?_ }
  · exact fun x => frozenElliptic_nonneg_of_inWaveTrapSet p htrap x
  · intro x
    have hVnn : 0 ≤ frozenElliptic p U x :=
      frozenElliptic_nonneg_of_inWaveTrapSet p htrap x
    have hVle : frozenElliptic p U x ≤ (MChi p) ^ p.γ :=
      frozenElliptic_le_rpow_of_inWaveTrapSet p hMpos htrap x
    constructor
    · simpa [abs_of_nonneg hVnn] using hVle
    · exact (frozenElliptic_deriv_abs_le p
        htrap.cunif_bdd htrap.nonneg x).trans hVle
/-- Genuine positive headline construction from the compact-convex
nonmonotone lower-pinned trap and the diagonal whole-line Green self-step.
All scalar choices, Schauder compactness, closed graph, endpoint selection,
strict upper comparison, and tail squeeze are internal theorems. -/
theorem paper1_positiveConstruction_selfStep :
    ∀ p : CMParams, p.α = p.m + p.γ - 1 →
      0 ≤ p.χ → p.χ < min (1 / 2 : ℝ) (chiStar p) →
      ∀ c : ℝ, 2 < c →
        ∃ U : ℝ → ℝ,
          FrozenStationaryWaveProfile p c U ∧
          ContDiff ℝ 2 U ∧
          ContDiff ℝ 2 (frozenElliptic p U) ∧
          TravelingWaveRegularity p c U (frozenElliptic p U) ∧
          ShenUpperBoundPositive p c U ∧
          ∀ κ₁, kappa c < κ₁ →
            κ₁ < min ((1 + p.α) * kappa c)
              (min (p.m * kappa c + 1 / 2) 1) →
            HasWaveRightTailAsymptotic c κ₁ U := by
  intro p hα hχ0 hχsmall c hc
  let hcond := positiveSelfStepExactConditions_of_branchCap
    p hα hχ0 hχsmall hc
  obtain ⟨D, hD1, hDmin, hplateau⟩ :=
    exists_positivePlateau_D p
      (lt_of_lt_of_le hχsmall (min_le_left _ _))
      hcond.hκ0 (sub_pos.mpr hcond.hgap)
  let s : Paper1PositiveLocalStepScalarData p c D :=
    Classical.choice (paper1PositiveLocalStepScalarData_exists p D
      (lt_of_lt_of_le zero_lt_one hcond.hM))
  obtain ⟨U, hU, _hfix, A, hstat, hU2⟩ :=
    paperPositive_fixed_stationary_of_selfStep
      hcond hDmin hD1 hplateau s
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one hD1
  have hpos : ∀ x, 0 < U x := by
    intro x
    exact lt_of_lt_of_le
      (lowerBarrierPlateau_pos hcond.hκ0
        (sub_pos.mpr hcond.hgap) hDpos x)
      (hU.lower x)
  have hright : Tendsto U atTop (nhds 0) :=
    hU.bare.tendsto_atTop_zero hcond.hκ0
  have hleft : Tendsto U atBot (nhds 1) := by
    apply positiveStationary_tendsto_atBot_one p hα hχ0
      (lt_of_lt_of_le hχsmall (min_le_left _ _))
      (lt_of_lt_of_le zero_lt_one hcond.hM) hcond.hκ0
      (sub_pos.mpr hcond.hgap) hDpos
      (by simpa [paperPositiveSelfStepModulus] using hU)
      A s.hlam s.hΛ0 hstat
  have hprofile : FrozenStationaryWaveProfile p c U :=
    FrozenStationaryWaveProfile.mk_auto_limits
      (lt_trans two_pos hc) hpos hU.bare.cunif_bdd hstat hleft hright
  have hstrict : ∀ x,
      U x < upperBarrier (kappa c) (MChi p) x :=
    positiveStationary_strict_upperBarrier p hα hχ0 hχsmall hc
      hU.bare hpos hU2 hstat hright
  have hχ1 : p.χ < 1 := by
    have hhalf : p.χ < (1 / 2 : ℝ) :=
      lt_of_lt_of_le hχsmall (min_le_left _ _)
    linarith
  have hupper : ShenUpperBoundPositive p c U :=
    ShenUpperBoundPositive.of_pos_strict_upperBarrier_MChi
      hχ0 hχ1 hpos hstrict
  have htail : ∀ κ₁, kappa c < κ₁ →
      κ₁ < min ((1 + p.α) * kappa c)
        (min (p.m * kappa c + 1 / 2) 1) →
      HasWaveRightTailAsymptotic c κ₁ U :=
    lowerPinnedWaveTrap_tail_family_for_branch
      (p := p) (c := c) (κtilde := positiveBranchTailCap p c)
      (D := D) hDpos.le (by simp [positiveBranchTailCap])
      hU.bare hU.lower
  have hV2 : ContDiff ℝ 2 (frozenElliptic p U) :=
    frozenElliptic_contDiff_two_of_inWaveTrapSet p hU.bare
  have hreg : TravelingWaveRegularity p c U (frozenElliptic p U) :=
    hprofile.travelingWaveRegularity_of_green_step
      A s.hlam hU.bare hU2 hV2
  exact ⟨U, hprofile, hU2, hV2, hreg, hupper, htail⟩
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Chemotaxis

theorem solution : Theorem_1_1 := by
  constructor
  · intro p hα hχ c hc
    obtain ⟨U, hprofile, hUmono, hVmono, hupper, htail⟩ :=
      paper1_negativeConstruction_selfStep p hα hχ c hc
    exact
      ⟨U, frozenElliptic p U,
        hprofile.to_monotoneTravelingWave hUmono hVmono,
        hupper, by simpa [negativeBranchTailCap] using htail⟩
  · intro p hα hχ0 hχsmall c hc
    obtain ⟨U, hprofile, _hU2, _hV2, _hreg, hupper, htail⟩ :=
      paper1_positiveConstruction_selfStep p hα hχ0 hχsmall c hc
    exact
      ⟨U, frozenElliptic p U, hprofile.to_travelingWave, hupper, htail⟩
