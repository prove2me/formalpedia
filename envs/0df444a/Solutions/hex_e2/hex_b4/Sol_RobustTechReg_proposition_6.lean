-- Prove2me | solution 1 for RobustTechReg.proposition_6
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:43:54.846332+00:00
-- url     : https://prove2.me/submissions/34ba538d-9eec-472e-b08a-f13b37e2c4c9

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_ca.hex_18.Def_RobustTechReg_outcome
import Definitions.hex_83.hex_9c.Def_RobustTechReg_revenueSandbox

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open RobustTechReg

noncomputable section

universe u
variable {Ω : Type u} [MeasurableSpace Ω]

private def value : StatePayoff := ⟨id, fun x => -x⟩

private def economy (P : Measure Ω) [IsProbabilityMeasure P] : Model Ω where
  P := P
  isProb := inferInstance
  θ := 0
  θ_meas := measurable_const
  θ_binary := fun _ => Or.inl rfl
  v := value
  hv := ⟨fun _ _ _ _ h => h, fun _ _ _ _ h => neg_lt_neg h,
    contDiff_id.contDiffOn, contDiff_id.neg.contDiffOn, rfl, neg_zero⟩

private def market (P : Measure Ω) [IsProbabilityMeasure P] (ξ : Ω → ℝ)
    (hξ : Measurable ξ) (hlaw : P.map ξ = volume.restrict (Set.Icc 0 1)) (L : TechSpace) :
    Setting (economy P) L where
  G := MeasureTheory.Filtration.const _ ⊥ bot_le
  G_rc := by
    intro l
    refine iInf_le_of_le (1 : ℝ) (iInf_le_of_le zero_lt_one ?_)
    exact iSup_le fun _ => iSup_le fun _ => le_rfl
  signal := by
    refine ⟨0, fun _ _ => 0, fun _ => measurable_const, fun _ _ => continuousWithinAt_const, ?_⟩
    intro l
    change (⊥ : MeasurableSpace Ω) = _
    simp [MeasurableSpace.comap_const]
  absCont := by simp [Model.prior, economy]
  adverse := by simp [Model.prior, economy]
  rich := by
    refine ⟨ξ, hξ, hlaw, ?_⟩
    change Indep _ (MeasurableSpace.comap (fun _ : Ω => (0 : ℝ)) _ ⊔ ⨆ _ : L.Lvl, ⊥) P
    simpa [MeasurableSpace.comap_const] using (indep_bot_right (MeasurableSpace.comap ξ inferInstance) (μ := P))

private def levels : TechSpace where
  carrier := {1}
  isCompact := isCompact_singleton
  nonempty := Set.singleton_nonempty _
  nonneg := by simp
  discrete_or_continuous := Or.inl (Set.finite_singleton _)

private lemma one_level (x : levels.Lvl) : (x : ℝ) = 1 := x.property

private lemma only_level (x y : levels.Lvl) : x = y :=
  Subtype.ext ((one_level x).trans (one_level y).symm)

private lemma zero_belief (P : Measure Ω) [IsProbabilityMeasure P] {L : TechSpace}
    (F : Filtration L.Lvl ‹MeasurableSpace Ω›) (l : Ω → L.Lvl) :
    belief (economy P) F l = 0 := condExp_zero

private lemma identity_pref (P : Measure Ω) [IsProbabilityMeasure P] :
    value ∈ AgentPrefs (economy P).v :=
  ⟨id, strictMono_id, convexOn_id convex_univ, rfl⟩

private lemma payoff (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration levels.Lvl ‹MeasurableSpace Ω›) (l : Ω → levels.Lvl) :
    payVal (economy P) F value l = -1 := by
  rw [payVal, zero_belief]
  change (∫ ω, value.ind 0 (l ω) ∂P) = _
  simp [StatePayoff.ind, value, one_level]

private lemma prohibit (P : Measure Ω) [IsProbabilityMeasure P] {L : TechSpace}
    (S : Setting (economy P) L) : InPhi S (fun _ _ => ⊤) := by
  refine ⟨fun _ => measurable_const, fun _ => continuous_const.lowerSemicontinuous, ?_⟩
  exact uniformIntegrable_const le_rfl ENNReal.one_ne_top (memLp_const (μ := P) _)

private theorem uniformCounterexample (P : Measure Ω) [IsProbabilityMeasure P] (ξ : Ω → ℝ)
    (hξ : Measurable ξ) (hlaw : P.map ξ = volume.restrict (Set.Icc 0 1)) :
    ¬ (∀ {Ω : Type u} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (u : StatePayoff) (hu : u ∈ AgentPrefs M.v)
    (lam : ℝ) (hlam : 0 < lam) (ℓR : Ω → L.Lvl) (hℓR : IsRevBoundary S u lam ℓR),
    SolvesRevL S u lam (revenueSandbox S u ℓR)) := by
  intro claim
  let S := market P ξ hξ hlaw levels
  let k : Ω → levels.Lvl := fun _ => levels.bot
  have hb : IsRevBoundary S value 1 k := by
    have eq (l : Ω → levels.Lvl) : l = k := funext fun _ => only_level _ _
    refine ⟨⟨isStoppingTime_const _ _, fun l _ => ?_⟩, fun l _ => ?_⟩ <;> rw [eq l]
    exact Eventually.of_forall fun _ => le_rfl
  let φ := revenueSandbox S value k
  have price (x : levels.Lvl) (ω : Ω) : φ x ω = ((-1 : ℝ) : EReal) := by
    simp only [φ, revenueSandbox, if_pos (only_level x (k ω)).le, payoff]
    simp [value, StatePayoff.ind]
  have obj (F : Learning S) (l : Ω → levels.Lvl) : agentObj S F value φ l = 0 := by
    simp only [agentObj, zero_belief, Pi.zero_apply, price, one_level, StatePayoff.ind, value,
      zero_mul, zero_add, sub_zero, one_mul, ← EReal.coe_sub, sub_self, EReal.coe_zero]
    simp [eExp]
  let F : Learning S := ⟨S.G, S.G_rc, fun _ => le_rfl⟩
  have hs : IsStopLevel F.F k := isStoppingTime_const _ _
  have hstar : ∃ l, IsLStar S F value φ l := by
    refine ⟨k, ⟨hs, fun l _ => ?_⟩, fun l _ => Eventually.of_forall fun _ => (only_level _ _).le⟩
    rw [obj, obj]
  have hp : Participates S F value φ := by
    refine le_iSup₂_of_le k hs ?_
    rw [obj]
    simp [StatePayoff.ind, value]
  have rev : revOutcome S F value φ 1 = ((-2 : ℝ) : EReal) := by
    rw [revOutcome, if_pos ⟨hp, hstar⟩]
    change ((payVal (economy P) F.F value _ : ℝ) : EReal) +
      ((1 : ℝ) : EReal) * eExp P _ = _
    rw [payoff]
    simp only [price]
    have he : eExp P (fun _ => ((-1 : ℝ) : EReal)) = ((-1 : ℝ) : EReal) := by
      norm_num [eExp, lintegral_const]
      exact fun h => (EReal.coe_ne_top (1 : ℝ) (by simpa using h)).elim
    rw [he, EReal.coe_one, one_mul, ← EReal.coe_add]
    norm_num
  have halt (G : Learning S) : revOutcome S G value (fun _ _ => ⊤) 1 = 0 := by
    have ho : agentValue S G value (fun _ _ => ⊤) = ⊥ := by
      simp [agentValue, agentObj, eExp, economy, lintegral_const]
    have hno : ¬ Participates S G value (fun _ _ => ⊤) := by
      rw [Participates, ho]
      exact not_le.mpr (EReal.bot_lt_coe _)
    simp [revOutcome, hno]
  have h := (claim S value (identity_pref P) 1 zero_lt_one k hb).2 _ (prohibit P S)
  have hle : (0 : EReal) ≤ revOutcome S F value φ 1 :=
    le_trans (le_iInf fun G => (halt G).ge) (h.trans (iInf_le _ F))
  rw [rev] at hle
  exact (show ¬ (0 : ℝ) ≤ -2 by norm_num) (EReal.coe_le_coe_iff.mp (by simpa using hle))

theorem solution : ¬ (∀ {Ω : Type} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace} (S : Setting M L) (u : StatePayoff) (hu : u ∈ AgentPrefs M.v)
    (lam : ℝ) (hlam : 0 < lam) (ℓR : Ω → L.Lvl) (hℓR : IsRevBoundary S u lam ℓR),
    SolvesRevL S u lam (revenueSandbox S u ℓR)) := by
  let P : Measure ℝ := volume.restrict (Set.Icc 0 1)
  letI : IsProbabilityMeasure P := ⟨by simp [P, Real.volume_Icc]⟩
  exact uniformCounterexample.{0} P id measurable_id (Measure.map_id)
