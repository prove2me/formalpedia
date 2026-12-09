-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.actualSmoothVerificationBudget
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T04:09:19.27008+00:00
-- url     : https://prove2.me/submissions/0a2c250f-6f4b-41b4-affc-1fc2039f3505

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_64.hex_22.Thm_Renaud2019_Parisian_Bridges_compactTestGeneratorExpansion
import Theorems.hex_13.hex_0b.Thm_Renaud2019_Parisian_Bridges_smoothCompactGeneratorGloballyContinuous
import Theorems.hex_05.hex_80.Thm_Renaud2019_Parisian_Bridges_slidingStepSequence
import Theorems.hex_39.hex_8a.Thm_Renaud2019_Parisian_Bridges_expectedMaskedInitialPayoff
import Theorems.hex_45.hex_b4.Thm_Renaud2019_Parisian_Bridges_actualExpectedSlidingCashLimit
import Theorems.hex_67.hex_b7.Thm_Renaud2019_Parisian_Bridges_expectedDiscountTerminalIncrementLimit
import Theorems.hex_64.hex_fd.Thm_Renaud2019_Parisian_Bridges_expectedKillingCancelsGenerator
import Theorems.hex_a8.hex_e6.Thm_Renaud2019_Parisian_Bridges_weightedFrozenSemigroupUpper
import Theorems.hex_a2.hex_ba.Thm_Renaud2019_Parisian_Bridges_smoothSlidingCashBudget
import Theorems.hex_b6.hex_1a.Thm_Renaud2019_Parisian_Bridges_realProjectedPaymentPaths
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

open scoped Classical in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (hDm : Measurable (Function.uncurry D)) (x T R A p q : ℝ)
    (hT : 0 < T) (hR : 0 < R) (hRA : R ≤ A) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hDi : Integrable (D (T+1).toNNReal) P)
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f)
    (hleft : ∀ y ≤ -A, f y = 0) (hright : ∀ y ≥ A, f y = 0)
    (hfB : ∀ z, 0 ≤ f z ∧ f z ≤ 1) (C : ℝ) (hC : 0 ≤ C)
    (hdb : ∀ y, ‖deriv f y‖ ≤ C) (hLip : ∀ u v, |f u-f v| ≤ C*|u-v|)
    (hHJB : ∀ y ∈ Icc (-R) R, L.generator f y ≤ (q+(if y < 0 then p else 0))*f y)
    (B : ℝ → Ω → ℝ) (hBm : Measurable (Function.uncurry B))
    (hB : ∀ t ω, 0 ≤ B t ω ∧ B t ω ≤ 1)
    (hBa : ∀ s, Measurable[𝓕 s.toNNReal] (B s))
    (hBc : ∀ ω, Continuous (fun t => B t ω))
    (hBL : ∀ ω, LipschitzOnWith ((p+q).toNNReal) (fun s => B s ω) (Ici 0))
    (S : ℝ → Set Ω) (hS : Antitone S) (hmS : MeasurableSet {z : ℝ × Ω | z.2 ∈ S z.1})
    (hSa : ∀ s, MeasurableSet[𝓕 s.toNNReal] (S s))
    (Ui cash : Ω → ℝ) (hci : Integrable cash P) :
    let X (s : ℝ) (ω : Ω) := L.X s.toNNReal ω
    let l (s : ℝ) (ω : Ω) := D s.toNNReal ω
    let U (s : ℝ) (ω : Ω) := x+X s ω-l s ω
    let k (y : ℝ) := q+(if y < 0 then p else 0)
    let J (ω : Ω) := ∫ t, (if t ∈ Ioc (0:ℝ) T ∧ (∀ s<t, ω ∈ S s) then
         B t ω*(∫ u in Ioo (0:ℝ) 1, deriv f (x+X t ω-((1-u)*l t ω+u*rightLimit D t.toNNReal ω))) else 0)
          ∂(dividendMeasure D ω).restrict (Icc 0 (T+1))
    (∀ s ω, ω ∈ S s → U s ω ∈ Icc (-R) R) →
    (∀ ω, ∀ᵐ s ∂volume, 0 < s → HasDerivAt (fun t => B t ω) (-(k (U s ω))*B s ω) s) →
    (∀ᵐ ω ∂P, (∀ᶠ s in 𝓝[>] (0:ℝ), ω ∈ S s) ∧ Tendsto (fun s => U s ω) (𝓝[>] (0:ℝ)) (𝓝 (Ui ω)) ∧
      Tendsto (fun s => B s ω) (𝓝[>] (0:ℝ)) (𝓝 1)) →
    (∀ ω, cash ω ≤ J ω) → (∫ ω,cash ω ∂P) ≤ ∫ ω,f (Ui ω) ∂P := by
  classical
  dsimp only
  intro hUB hBD hinit hcash
  letI : IsProbabilityMeasure P := L.isProbability
  let X (s : ℝ) (ω : Ω) := L.X s.toNNReal ω
  let l (s : ℝ) (ω : Ω) := D s.toNNReal ω
  let U (s : ℝ) (ω : Ω) := x+X s ω-l s ω
  let k (y : ℝ) := q+(if y < 0 then p else 0)
  let b (s : ℝ) (ω : Ω) := -(k (U s ω))*B s ω
  let Q := ∫ ω,f (Ui ω) ∂P
  let K := ∫ s in Ioo (0:ℝ) T, ∫ ω in S s,b s ω*f (U s ω) ∂P
  let J (ω : Ω) := ∫ t, (if t ∈ Ioc (0:ℝ) T ∧ (∀ s<t, ω ∈ S s) then
       B t ω*(∫ u in Ioo (0:ℝ) 1, deriv f (x+X t ω-((1-u)*l t ω+u*rightLimit D t.toNNReal ω))) else 0)
        ∂(dividendMeasure D ω).restrict (Icc 0 (T+1))
  have hmK : Measurable (fun z : ℝ × Ω => (z.1.toNNReal,z.2)) :=
    (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
  have hmX : Measurable (Function.uncurry X) := (chat04_levy_joint_time_state_measurable L).comp hmK
  have hml : Measurable (Function.uncurry l) := hDm.comp hmK
  have hmU : Measurable (Function.uncurry U) := (measurable_const.add hmX).sub hml
  have hmb : Measurable (Function.uncurry b) := by
    refine ((measurable_const.add ?_).neg).mul hBm
    exact Measurable.ite (measurableSet_lt hmU measurable_const) measurable_const measurable_const
  have hk (y : ℝ) : 0 ≤ k y ∧ k y ≤ p+q := by unfold k; split <;> constructor <;> linarith
  have hb (s : ℝ) (ω : Ω) : ‖b s ω‖ ≤ ↑((p+q).toNNReal) := by
    rw [Real.coe_toNNReal _ (add_nonneg hp hq),Real.norm_eq_abs]
    change |-(k (U s ω))*B s ω| ≤ _
    rw [abs_mul,abs_neg,abs_of_nonneg (hk (U s ω)).1,abs_of_nonneg (hB s ω).1]
    exact (mul_le_mul (hk (U s ω)).2 (hB s ω).2 (hB s ω).1 (add_nonneg hp hq)).trans_eq (mul_one _)
  have hSm (s : ℝ) : MeasurableSet (S s) := (measurable_const.prodMk measurable_id) hmS
  have hBb (s : ℝ) (ω : Ω) : ‖B s ω‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_nonneg (hB s ω).1]; exact (hB s ω).2
  have hfB' (y : ℝ) : ‖f y‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_nonneg (hfB y).1]; exact (hfB y).2
  have hfc := hf.continuous
  have hd := hf.continuous_deriv (by norm_num)
  have hf' (y : ℝ) : HasDerivAt f (deriv f y) y := (hf.differentiable (by norm_num) y).hasDerivAt
  have hma (s : ℝ) : Measurable[𝓕 s.toNNReal] (U s) :=
    (measurable_const.add (L.adapted _)).sub (hD.2.2.2 _)
  have hΓ := Renaud2019.Parisian.Bridges.smoothCompactGeneratorGloballyContinuous L f A (hR.trans_le hRA) hf hleft
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact (Icc (-R) R)).exists_bound_of_continuousOn hΓ.continuousOn
  have hGbound (s : ℝ) (ω : Ω) (hw : ω ∈ S s) : ‖B s ω*L.generator f (U s ω)‖ ≤ max 0 M := by
    rw [norm_mul]
    exact (mul_le_mul (hBb s ω) ((hM _ (hUB s ω hw)).trans (le_max_right _ _)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hKillBound (s : ℝ) (ω : Ω) (_ : ω ∈ S s) : ‖b s ω*f (U s ω)‖ ≤ p+q := by
    rw [norm_mul]
    have H := hb s ω
    rw [Real.coe_toNNReal _ (add_nonneg hp hq)] at H
    exact (mul_le_mul H (hfB' _) (norm_nonneg _) (add_nonneg hp hq)).trans_eq (mul_one _)
  have hPoint (s : ℝ) (ω : Ω) (hw : ω ∈ S s) :
      B s ω*L.generator f (U s ω)+b s ω*f (U s ω) ≤ 0 := by
    have H := mul_le_mul_of_nonneg_left (hHJB _ (hUB s ω hw)) (hB s ω).1
    change B s ω*L.generator f (U s ω)+(-(k (U s ω))*B s ω)*f (U s ω) ≤ 0
    linarith only [H, show B s ω*(k (U s ω)*f (U s ω)) +
      (-(k (U s ω))*B s ω)*f (U s ω) = 0 by ring]
  obtain ⟨hΓi,hKill⟩ := Renaud2019.Parisian.Bridges.expectedKillingCancelsGenerator P S hmS T
    (fun s ω => B s ω*L.generator f (U s ω)) (fun s ω => b s ω*f (U s ω))
    (hBm.mul (hΓ.measurable.comp hmU)) (hmb.mul (hfc.measurable.comp hmU))
    (max 0 M) (p+q) (le_max_left _ _) (add_nonneg hp hq) hGbound hKillBound hPoint
  obtain ⟨h,ε,hh,hlim,hε,hεl,hStep⟩ := Renaud2019.Parisian.Bridges.slidingStepSequence _
    (Renaud2019.Parisian.Bridges.compactTestGeneratorExpansion L f R A hR hRA hf hleft hright)
  have hQ := Renaud2019.Parisian.Bridges.expectedMaskedInitialPayoff P S hSm B U Ui
    (fun _ => hBm.comp (measurable_const.prodMk measurable_id)) (fun _ => hmU.comp (measurable_const.prodMk measurable_id))
    hB f hfc hfB hinit
  have hCL := Renaud2019.Parisian.Bridges.actualExpectedSlidingCashLimit L D hD hDm x T hT hDi
    h (fun n => (hh n).1) (fun n => (hh n).2) hlim (deriv f) f hd hf' hfB C hC hdb hLip B hBm hBc hBb S hS hmS
  have hKL := Renaud2019.Parisian.Bridges.expectedDiscountTerminalIncrementLimit P h
    (fun n => (hh n).1) hlim X l B b x T ((p+q).toNNReal) hmX hml hBm hmb
    (fun ω s hs => (Renaud2019.Parisian.Bridges.realProjectedPaymentPaths L D hD ω).2.2.2.1 s hs.le)
    (fun ω => (Renaud2019.Parisian.Bridges.realProjectedPaymentPaths L D hD ω).2.1)
    hBL hb hBD f hfc hfB' S hmS
  let F (n : ℕ) (s : ℝ) (ω : Ω) := f (x+X (s+h n) ω-l s ω)
  have hmF (n : ℕ) : Measurable (Function.uncurry (F n)) := by
    have H : Measurable (fun z : ℝ × Ω => (z.1+h n,z.2)) := (measurable_fst.add_const _).prodMk measurable_snd
    exact hfc.measurable.comp ((measurable_const.add (hmX.comp H)).sub hml)
  have hCash : (∫ ω,cash ω ∂P) ≤ ∫ ω,J ω ∂P := integral_mono hci hCL.1 hcash
  apply Renaud2019.Parisian.Bridges.smoothSlidingCashBudget P T Q (∫ ω,cash ω ∂P) hT.le h ε (fun n => (hh n).1)
    hlim hεl S hS hmS B (fun s ω => f (U s ω)) (fun s ω => L.generator f (U s ω))
    (fun s ω => b s ω*f (U s ω)) F hBm (hfc.measurable.comp hmU) (hΓ.measurable.comp hmU) hmF
    hB (fun _ _ => hfB _) (fun _ _ _ => hfB _) (∫ ω,J ω ∂P) K hQ hCL.2 hKL hΓi ?_ hKill hCash
  apply Eventually.of_forall
  intro n s hs
  have hs₀ : 0 ≤ s := hs.1.le
  have hsn₀ : 0 ≤ s+h n := add_nonneg hs₀ (hh n).1.le
  have he : (s+h n).toNNReal-s.toNNReal = (h n).toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub (Real.toNNReal_mono (le_add_of_nonneg_right (hh n).1.le)),
      Real.coe_toNNReal _ hsn₀,Real.coe_toNNReal _ hs₀,Real.coe_toNNReal _ (hh n).1.le]
    ring
  have hst : s.toNNReal < (s+h n).toNNReal :=
    (Real.toNNReal_lt_toNNReal_iff (by linarith [(hh n).1])).mpr (by linarith [(hh n).1])
  have H := Renaud2019.Parisian.Bridges.weightedFrozenSemigroupUpper L s.toNNReal (s+h n).toNNReal hst
    f (L.generator f) hfc.measurable hΓ.measurable C hC hLip hfB (U s) (hma s) (S s) (hSa s)
    R hR.le (hUB s) (B s) (hBa s) (hB s) (ε n) (hε n).le (by
      simpa only [he, Real.coe_toNNReal _ (hh n).1.le] using hStep n)
  simp only [he, Real.coe_toNNReal _ (hh n).1.le] at H
  have e (ω : Ω) : F n s ω = f (U s ω+(L.X (s+h n).toNNReal ω-L.X s.toNNReal ω)) := by
    unfold F U X l
    congr 1
    ring
  simpa only [e] using H
