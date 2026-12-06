-- Prove2me | solution 1 for Kyprianou.Ch09.Games.sourceLowPutGameWithExplicitTerminalV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T03:54:21.773694+00:00
-- url     : https://prove2.me/submissions/c86e40ac-61d1-422c-b9d0-09d8b9349002

import Definitions.hex_1f.hex_bf.Def_Kyprianou_Ch09_GameRegimesExplicitTerminal
import Definitions.hex_c9.hex_41.Def_Kyprianou_Ch09_SourceMcKean
import Theorems.hex_ee.hex_ce.Thm_Kyprianou_Ch09_Games_sourceZeroMcKeanFormulaV1
import Theorems.hex_63.hex_1f.Thm_Kyprianou_Ch09_Games_lowPutAnalyticV1
import Theorems.hex_91.hex_92.Thm_Kyprianou_Ch09_Games_lowPutSaddleFromStoppedV1
import Theorems.hex_1d.hex_e6.Thm_Kyprianou_Ch09_Games_sourceBoundedGameIntegrableV1
import Theorems.hex_bf.hex_98.Thm_Kyprianou_Ch09_Games_sourceStrictUpperContactBVWithDriftV1
import Theorems.hex_0f.hex_78.Thm_Kyprianou_Ch09_sourceBVPositiveDriftV1
import Theorems.hex_d8.hex_a3.Thm_Kyprianou_Ch09_McKean_mckeanActualKilledInfimum
import Theorems.hex_15.hex_9b.Thm_Kyprianou_Ch09_McKean_mckeanCandidateInfimumEnvelope
import Theorems.hex_4b.hex_90.Thm_Kyprianou_Ch09_McKean_mckeanStoppedHinge
import Theorems.hex_0e.hex_29.Thm_Kyprianou_Ch09_McKean_mckeanFiniteThresholdContact
import Theorems.hex_66.hex_75.Thm_Kyprianou_Ch09_McKean_sourceStrictBelowAdmissible
import Theorems.hex_9b.hex_d1.Thm_Kyprianou_Ch09_McKean_sourceStoppedStateJointLaw
import Theorems.hex_ef.hex_74.Thm_Kyprianou_Ch09_McKean_stoppedBoundedPayoffIntegrable
import Mathlib.MeasureTheory.Measure.Dirac

open Filter MeasureTheory Set
open Kyprianou.Ch09.B1 Kyprianou.Ch09.Games Kyprianou.Ch09.McKean
open scoped NNReal
set_option autoImplicit false

/-- Low-penalty saddle for the explicit terminal-penalty game. It uses the
same underlying law for the shifted-strike ordinary put and the game. -/
theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X S : ℝ≥0 → Ω → ℝ) (ψ W : ℝ → ℝ) (d : ℝ) (Jm : Measure ℝ) (K δ z : ℝ)
    (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S Jm)
    (hMean : Integrable (S 1) P) (hM : (∫ w, S 1 w ∂P) < d)
    (hψ : 0 < ψ 1) (hK : 0 < K) (hδ : 0 ≤ δ) (hW : IsScale ψ 0 W)
    (hZlo : gameLowerBarrier K (d - ∫ w, S 1 w ∂P) (ψ 1) < z)
    (hZhi : z < Real.log K) (hP : gamePenaltyAt K (ψ 1) z W = δ) :
    ∀ x : ℝ,
      penalisedPutGameWithTerminal P F X K δ x δ =
        putLowPenaltyValue K (ψ 1) z δ x W ∧
      PutGameSaddleWithTerminal P F X K δ x δ
        (firstStrictBelow (fun t w => x + X t w) z)
        (firstStrictAbove (fun t w => x + X t w) (Real.log K)) := by
  let p := d - ∫ w, S 1 w ∂P
  let r := ψ 1
  let Kz := Real.exp z * r / p
  have hp : 0 < p := sub_pos.mpr hM
  have hKz : 0 < Kz := div_pos (mul_pos (Real.exp_pos _) hψ) hp
  have hKzEq : Kz * p / r = Real.exp z := by
    dsimp only [Kz]
    field_simp [show r ≠ 0 from hψ.ne', hp.ne']
  have hkz : gameLowerBarrier Kz p r = z := by
    change Real.log (Kz * p / r) = z
    rw [hKzEq, Real.log_exp]
  have hC : K - Kz ≤ δ := by
    have h0 : 0 < K * p / r := div_pos (mul_pos hK hp) hψ
    have hL := Real.exp_lt_exp.mpr hZlo
    change Real.exp (Real.log (K * p / r)) < Real.exp z at hL
    rw [Real.exp_log h0, ← hKzEq] at hL
    have hL' := (div_lt_div_iff_of_pos_right hψ).1 hL
    have hL'' := (mul_lt_mul_iff_of_pos_right hp).1 hL'
    exact (sub_nonpos.mpr hL''.le).trans hδ
  let ν : Measure Unit := Measure.dirac ()
  let e : Unit → WithTop ℝ≥0 := fun _ => ⊤
  letI : IsProbabilityMeasure ν := Measure.dirac.isProbabilityMeasure
  have he : AEMeasurable e ν := aemeasurable_const
  have hD := (Kyprianou.Ch09.sourceBVPositiveDriftV1 P F X S ψ d Jm hX hBV hMean hM).1
  have hDomain : McKeanDomain P ν X 0 e :=
    ⟨Or.inl ⟨rfl,ae_of_all _ fun _ => rfl⟩,Or.inr ⟨rfl,hD⟩⟩
  let U := mckeanPutFormula P ν X e Kz
  let m := killedInfimumMoment P ν X e
  obtain ⟨hmExact,hUExact⟩ := sourceZeroMcKeanFormulaV1 P ν F X S ψ W d Jm Kz
    hX hBV hMean hM hψ hW hKz
  have hUz : U = fun y => putGameCandidate Kz r z y W := by
    change U = _ at hUExact
    change _ = (fun y => putGameCandidate Kz r (gameLowerBarrier Kz p r) y W) at hUExact
    rwa [hkz] at hUExact
  have hZ : Real.log (Kz * m) = z := by
    change m = p / r at hmExact
    rw [hmExact, ← mul_div_assoc, hKzEq, Real.log_exp]
  obtain ⟨hI,hIn⟩ := mckeanActualKilledInfimum P ν F X e 0 Kz hX he hKz hDomain
  obtain ⟨hm,_,hUC,hMaj,_,_⟩ := mckeanCandidateInfimumEnvelope
    (P.prod ν) (fun u : Ω × Unit => pathInfAt X (e u.2) u.1) hI hIn Kz hKz
  change 0 < m at hm
  change Continuous U at hUC
  change (∀ y, putGain Kz y ≤ U y ∧ U y ≤ Kz) at hMaj
  have hUB (y : ℝ) : 0 ≤ U y ∧ U y ≤ Kz :=
    ⟨(le_max_right _ _).trans (hMaj y).1,(hMaj y).2⟩
  have hHi (y : ℝ) : Integrable (fun u : Ω × Unit =>
      max (Kz*m-Real.exp (y+pathInfAt X (e u.2) u.1)) 0) (P.prod ν) := by
    have hJ : AEMeasurable (fun u : Ω × Unit =>
      max (Kz*m-Real.exp (y+pathInfAt X (e u.2) u.1)) 0) (P.prod ν) :=
      ((aemeasurable_const : AEMeasurable (fun _ : Ω × Unit => Kz*m) (P.prod ν)).sub
      (Real.measurable_exp.comp_aemeasurable
        ((aemeasurable_const : AEMeasurable (fun _ : Ω × Unit => y) (P.prod ν)).add hI))).max
      aemeasurable_const
    refine (integrable_const (Kz*m)).mono' hJ.aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_self _ (Real.exp_nonneg _)) (mul_nonneg hKz.le hm.le)
  have hUMono : Antitone U := by
    intro a b hab
    apply div_le_div_of_nonneg_right _ hm.le
    apply integral_mono (hHi b) (hHi a)
    intro u
    exact max_le_max
      (sub_le_sub_left (Real.exp_le_exp.mpr (add_le_add_left hab _)) _) le_rfl
  have hShift (y : ℝ) : putGameCandidate K r z y W = K-Kz+U y := by
    rw [show U y = putGameCandidate Kz r z y W from congrFun hUz y]
    unfold putGameCandidate
    ring
  have hVA : Antitone (fun y => putGameCandidate K r z y W) := by
    intro a b hab
    change putGameCandidate K r z b W ≤ putGameCandidate K r z a W
    rw [hShift b,hShift a]
    exact add_le_add_right (hUMono hab) _
  obtain ⟨_,_,_,hFloor,hObstacles,hContact,hStay,hAbove⟩ :=
    lowPutAnalyticV1 K p r z δ ψ W hK hp hψ hδ hZhi hW hP hVA
  have hUAnalytic : (fun y => putGameCandidate Kz r (gameLowerBarrier Kz p r) y W) = U := by
    rw [hkz,hUz]
  rw [hUAnalytic] at hFloor hStay
  intro x
  let τ := firstStrictBelow (fun t w => x + X t w) z
  let σ := firstStrictAbove (fun t w => x + X t w) (Real.log K)
  let V := fun y => putLowPenaltyValue K r z δ y W
  have hτ : AdmissibleStop F τ := sourceStrictBelowAdmissible P F X hX x z
  obtain ⟨hσ,hFinite,hPath⟩ := sourceStrictUpperContactBVWithDriftV1
    P F X ψ d S Jm hX hBV hD x (Real.log K)
  have hHolder := mckeanFiniteThresholdContact P ν F X e 0 Kz hX he hKz hDomain x
  dsimp only at hHolder
  rw [hZ] at hHolder
  have hBounds := mckeanStoppedHinge P ν F X e 0 Kz hX he hKz hDomain x
  dsimp only at hBounds
  rw [hZ] at hBounds
  have hInt (ρ : Ω → WithTop ℝ≥0) (hρ : AdmissibleStop F ρ) :
      Integrable (stoppedGain X U 0 x (fun _ => 0) ρ) P := by
    obtain ⟨hρm,hState,_,_⟩ := sourceStoppedStateJointLaw P F X hX ρ hρ
    exact stoppedBoundedPayoffIntegrable P X U 0 x Kz le_rfl hUC.measurable hUB
      ρ hρm (measurable_snd.comp hState)
  have hG : Measurable (putGain K) := (measurable_const.sub Real.measurable_exp).max measurable_const
  have hGB (y : ℝ) : 0 ≤ putGain K y ∧ putGain K y ≤ K :=
    ⟨le_max_right _ _, max_le (sub_le_self _ (Real.exp_nonneg _)) hK.le⟩
  have hGame (a b : Ω → WithTop ℝ≥0) (ha : AdmissibleStop F a) (hb : AdmissibleStop F b) :
      Integrable (gameGain X (putGain K) (fun y => putGain K y + δ) 0 x
        (fun _ => δ) (fun _ => δ) a b) P :=
    sourceBoundedGameIntegrableV1 P F X hX (putGain K) (fun y => putGain K y + δ)
      0 x (K+δ) δ δ le_rfl hG (hG.add measurable_const)
      (fun y => ⟨(hGB y).1,(hGB y).2.trans (le_add_of_nonneg_right hδ)⟩)
      (fun y => ⟨add_nonneg (hGB y).1 hδ,add_le_add_left (hGB y).2 _⟩) a b ha hb
  have hCancel : ∀ᵐ w ∂P, ∀ t : ℝ≥0, σ w = ↑t → V (x+X t w) = putGain K (x+X t w)+δ := by
    filter_upwards [hPath] with w hw t ht
    by_cases hx : x ≤ Real.log K
    · exact hAbove _ ((hw.1 hx).2 t ht).ge
    · have hh : (t : WithTop ℝ≥0) = 0 := ht.symm.trans (hw.2 (lt_of_not_ge hx))
      have h0 : t = 0 := by exact_mod_cast hh
      subst t
      simpa [hX.1.start_zero] using hAbove x (le_of_not_ge hx)
  have hRun : ((∀ᵐ w ∂P, σ w ≠ ⊤) ∧
      (∀ᵐ w ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σ w →
        V (x+X t w) = K-Kz+U (x+X t w))) ∨
      ((∀ᵐ w ∂P, σ w = 0) ∧ V x = putGain K x+δ) := by
    rcases le_or_gt x (Real.log K) with hx|hx
    · exact Or.inl ⟨hFinite,hPath.mono fun w hw t ht => hStay _ ((hw.1 hx).1 t ht)⟩
    · exact Or.inr ⟨hPath.mono fun w hw => hw.2 hx,hAbove x hx.le⟩
  obtain ⟨hValue,hSaddle⟩ := lowPutSaddleFromStoppedV1 P F X K δ x (K-Kz) U V τ σ hτ hσ
    hX.1.start_zero hδ hC hFloor (fun y => (hObstacles y).1) (fun y => (hObstacles y).2)
    (hHolder.mono fun w hw t ht => hContact _ (hw t ht)) hCancel
    (fun ρ hρ hle => hBounds.2 ρ hρ (ae_of_all _ hle)) hBounds.1 hInt hGame hRun
  exact ⟨hValue,hτ,hσ,fun a ha => (hSaddle a σ ha hσ).1,fun b hb => (hSaddle τ b hτ hb).2⟩
