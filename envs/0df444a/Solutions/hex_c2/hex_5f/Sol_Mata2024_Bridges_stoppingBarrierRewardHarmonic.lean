-- Prove2me | solution 1 for Mata2024.Bridges.stoppingBarrierRewardHarmonic
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:12:38.336232+00:00
-- url     : https://prove2.me/submissions/bb6032ca-9087-4abb-b0de-4c3fa7443020

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Theorems.hex_ca.hex_89.Thm_Mata2024_Bridges_canonicalBandRewardKernel
import Theorems.hex_ea.hex_a4.Thm_Mata2024_Bridges_canonicalBandRewardMatchesModel
import Theorems.hex_69.hex_c3.Thm_Mata2024_Bridges_canonicalBandRewardSplitAtSilentStop
import Theorems.hex_66.hex_e7.Thm_Mata2024_Bridges_stoppedStateFutureKernelBounded
import Theorems.hex_68.hex_eb.Thm_Mata2024_Bridges_rightContinuousProcessJointVersion
import Theorems.hex_89.hex_86.Thm_Mata2024_Bridges_occupationOuterIntegrable
import Theorems.hex_0f.hex_96.Thm_Noba2021_Bridges_cadlagTimeShift
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (b α C x : ℝ) (hb : 0 < b) (hα : 0 < α) (hC : 0 ≤ C)
    (τ : Ω→WithTop ℝ≥0) (hτ : IsStoppingTime F τ) (hfin : ∀ ω, τ ω≠⊤)
    (U : Ω→ℝ) (hU : Measurable[hτ.measurableSpace] U)
    (hBefore : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t:WithTop ℝ≥0)<τ ω → x+M.X t ω∈Icc 0 b)
    (hValue : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, τ ω=(s:WithTop ℝ≥0) → U ω=x+M.X s ω)
    (f : ℝ→ℝ) (hfm : Measurable f) (hf : ∀ z, ‖f z‖≤C) :
    let V (y : ℝ) := fullOccupation M α y (barrier M b y) f
    Integrable (fun ω => disc α (τ ω)*V (U ω)) P ∧
    V x = occupation P α (fun t ω => x+M.X t ω) τ f+
      ∫ ω, disc α (τ ω)*V (U ω) ∂P := by
  dsimp only
  let N : Noba2021.Model P F :=
    ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  let B (y : ℝ) := fullOccupation M α y (barrier M b y) f
  let R (t : ℝ≥0) (ω : Ω) := x+M.X t ω
  let A (ω : Ω) := ∫ t in Ici (0:ℝ),
    if (t.toNNReal:WithTop ℝ≥0)<τ ω then Real.exp (-α*t)*f (R t.toNNReal ω) else 0
  let s (ω : Ω) : ℝ≥0 := (τ ω).untopD 0
  let X (ω : Ω) (t : ℝ≥0) := M.X t ω
  let V (ω : Ω) (t : ℝ≥0) := X ω (s ω+t)-X ω (s ω)
  let c (ω : Ω) := disc α (τ ω)
  obtain ⟨G,hmG,hBG,hG⟩ := Mata2024.Bridges.canonicalBandRewardKernel b α C hb hα hC f hfm
    (fun z _ => hf z)
  have he (y : ℝ) : B y = ∫ ω,G (y,X ω) ∂P :=
    Mata2024.Bridges.canonicalBandRewardMatchesModel M b α hb f G hG y
  have hs (ω : Ω) : τ ω=(s ω:WithTop ℝ≥0) :=
    (ENNReal.coe_toNNReal (hfin ω)).symm
  have hc (ω : Ω) : c ω=Real.exp (-α*(s ω:ℝ)) := if_neg (hfin ω)
  have hsplit : ∀ᵐ ω ∂P, G (x,X ω)=A ω+c ω*G (U ω,V ω) := by
    filter_upwards [hBefore,hValue,M.levy.cadlag_ae] with ω ho hV hp
    have H (t : ℝ≥0) (ht : t<s ω) : x+X ω t∈Icc 0 b :=
      ho t (by rw [hs ω]; exact WithTop.coe_lt_coe.mpr ht)
    have hU' : U ω=x+X ω (s ω) := hV (s ω) (hs ω)
    have K := Mata2024.Bridges.canonicalBandRewardSplitAtSilentStop b α C x hb hα hC (X ω) hp
      (s ω) H f hfm (fun z _ => hf z)
    have hVp : IsCadlag (V ω) := (Noba2021.Bridges.cadlagTimeShift (X ω) hp (s ω)).1
    rw [hG x (X ω) hp,hc,hG (U ω) (V ω) hVp,hU']
    dsimp only [V]
    simp only [A,R,X,hs]
    convert K using 1
    all_goals
      first
      | rfl
      | congr 1 <;> try rfl
        all_goals try exact Subsingleton.elim _ _
      | apply setIntegral_congr_fun measurableSet_Ici
        intro t ht
        congr 1 <;> try rfl
        all_goals try exact Subsingleton.elim _ _
  have hmX : Measurable X := measurable_pi_lambda _ (fun t => (M.adapted t).mono (F.le t) le_rfl)
  have hmB : Measurable B := by
    rw [show B = (fun y => ∫ ω,G (y,X ω) ∂P) from funext he]
    exact (hmG.comp (measurable_fst.prodMk (hmX.comp measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable
  have hBc (y : ℝ) : ‖B y‖ ≤ C/α := by
    rw [he]
    have J := norm_integral_le_of_norm_le (integrable_const (C/α) : Integrable (fun _ : Ω => C/α) P)
      (ae_of_all _ (fun ω => hBG (y,X ω)))
    simpa only [integral_const,probReal_univ,one_smul] using J
  have hcm : Measurable c := (Noba2021.Bridges.discountContinuous α hα).measurable.comp
    (hτ.measurable.mono hτ.measurableSpace_le le_rfl)
  have hcb (ω : Ω) : ‖c ω‖≤1 := by
    rw [hc,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (s ω).coe_nonneg
  have hPost : Integrable (fun ω => c ω*B (U ω)) P := by
    apply Integrable.mono' (integrable_const (C/α))
      (hcm.mul (hmB.comp (hU.mono hτ.measurableSpace_le le_rfl))).aestronglyMeasurable
    exact ae_of_all _ (fun ω => by
      change ‖c ω*B (U ω)‖ ≤ C/α
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hcb ω) (norm_nonneg _)).trans (by simpa using hBc (U ω)))
  refine ⟨hPost,?_⟩
  obtain ⟨E,hmE,hE⟩ := Mata2024.Bridges.rightContinuousProcessJointVersion P M.X
    (fun t => (M.adapted t).mono (F.le t) le_rfl) (M.levy.cadlag_ae.mono (fun _ h t => (h t).1))
  have hA : Integrable A P := Mata2024.Bridges.occupationOuterIntegrable P α hα R
    (fun p => x+E p) τ τ f C hC hfm hf (measurable_const.add hmE)
    (hτ.measurable.mono hτ.measurableSpace_le le_rfl)
    (hE.mono (fun _ ho => ⟨fun t => congrArg (fun y => x+y) (ho t).symm,rfl⟩))
  have hPrePost : Integrable (fun ω => c ω*G (U ω,V ω)) P := by
    have hI : Integrable (fun ω => G (x,X ω)) P :=
      (integrable_const (C/α)).mono' (hmG.comp (measurable_const.prodMk hmX)).aestronglyMeasurable
        (ae_of_all _ fun ω => hBG (x,X ω))
    exact (hI.sub hA).congr (hsplit.mono (fun ω h => by change G (x,X ω)-A ω=_; linarith))
  change B x = (∫ ω,A ω ∂P)+(∫ ω,c ω*B (U ω) ∂P)
  rw [he x,integral_congr_ae hsplit,integral_add hA hPrePost]
  congr 1
  have H := Mata2024.Bridges.stoppedStateFutureKernelBounded N τ hτ U hU G hmG
    (C/α) (div_nonneg hC hα.le) hBG α hα
  change (∫ ω,c ω*G (U ω,V ω) ∂P)=_ at H
  exact H.trans (integral_congr_ae (ae_of_all _ (fun ω => congrArg (fun y => c ω*y) (he (U ω)).symm)))
