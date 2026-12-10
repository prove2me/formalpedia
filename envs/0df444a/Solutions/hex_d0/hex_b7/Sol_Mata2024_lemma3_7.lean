-- Prove2me | solution 1 for Mata2024.lemma3_7
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:13:16.837849+00:00
-- url     : https://prove2.me/submissions/ac1b22da-7896-4f93-9000-fba5bfd0e1fa
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_49.hex_87.Thm_Mata2024_candidate_properties
import Theorems.hex_7f.hex_59.Thm_Mata2024_lemma3_3
import Theorems.hex_f4.hex_2f.Thm_Mata2024_lemma3_6
import Theorems.hex_d0.hex_f0.Thm_Mata2024_Bridges_candidateDerivBorelProfile
import Theorems.hex_58.hex_ce.Thm_Mata2024_Bridges_mataClineToNoba
import Theorems.hex_60.hex_e0.Thm_Mata2024_Bridges_generatorIntegrableFromUnitMoment
import Theorems.hex_30.hex_f5.Thm_Mata2024_Bridges_clippedBandPayoff
import Theorems.hex_1a.hex_15.Thm_Mata2024_Bridges_clippedBandPayoffLipschitz
import Theorems.hex_e5.hex_d6.Thm_Mata2024_Bridges_barrierPoissonInteriorAe
import Theorems.hex_a5.hex_16.Thm_Mata2024_Bridges_poissonGeneratorResidualEverywhere
import Theorems.hex_0d.hex_eb.Thm_Noba2021_Bridges_unitMomentImpliesLargeJumpMoment
import Theorems.hex_ef.hex_24.Thm_Noba2021_Bridges_controlSlopeConsequences
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q r β : ℝ) (hq : 0 < q)
    (hr : 0 < r) (hβ : 1 < β) (w : ℝ → ℝ) (hw : Payoff w (q+r) r β) (hreg : ResolventRegular M) :
    let b := candidate M (q+r) r β w
    let f := (fun x => barrierValue M q r β (candidate M (q+r) r β w) x w)
    ∃ d e : ℝ → ℝ, Cline1 f d ∧ (¬ BV M → Cline2 f d e) ∧ Slopes f β ∧
      (∀ x > 0, Integrable (jumpIntegrand f d x) M.ν) ∧
      (∀ x∈Ioc 0 b, generator M f d e x-(q+r)*f x+r*w x=0) ∧
      (∀ x > b,d x=1 ∧ e x=0) := by
  classical
  dsimp only
  let α := q+r
  let b := candidate M α r β w
  let f (x : ℝ) := barrierValue M q r β b x w
  let d := deriv f
  let N : Noba2021.Model P F :=
    ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  have hα : 0 < α := add_pos hq hr
  have hβ' : 0 < β := zero_lt_one.trans hβ
  obtain ⟨_,hb,hEl,_,_,_,hZero⟩ := Mata2024.candidate_properties P F M hM q r β hq hr hβ w hw
  obtain ⟨_,_,hEx,_,_⟩ := Mata2024.lemma3_3 P F M hM q r β hq hr hβ w hw b hEl
  obtain ⟨_,hs,d₀,e₀,h₁,h₂,_⟩ := Mata2024.lemma3_6 P F M hM q r β hq hr hβ w hw hreg
  have hde (x : ℝ) (hx : 0<x) : d x=d₀ x := (h₁.2.2.1 x hx).deriv
  have hc : ContinuousOn d (Ioi 0) := h₁.2.1.congr (fun x hx => hde x hx)
  have h₁' : Cline1 f d := ⟨h₁.1,hc,fun x hx => by rw [hde x hx]; exact h₁.2.2.1 x hx,h₁.2.2.2⟩
  have hm : Measurable d := measurable_deriv f
  have he (x : ℝ) (hx : b<x) : d x=1 := (hEx x hx).deriv
  obtain ⟨K,hK⟩ := Mata2024.Bridges.mataClineToNoba f d (fun _ => 0) hm h₁'
  rcases hb.eq_or_lt with heq|hp
  · have hb0 : b=0 := heq.symm
    have H (h : ¬ BV M) : False := h (hZero hb0).1
    have H' (h : ¬ Noba2021.BV N) : Noba2021.Cline2 f d (fun _ => 0) := (H h).elim
    have J := Mata2024.Bridges.generatorIntegrableFromUnitMoment N hM.1 f d (fun _ => 0) K H'
    exact ⟨d,fun _ => 0,h₁',fun h => (H h).elim,hs,J,
      (by intro x hx; have Hx : x ≤ b := hx.2; rw [hb0] at Hx; exact (hx.1.not_ge Hx).elim),fun x hx => ⟨he x hx,rfl⟩⟩
  have hProf : ∃ e, (¬ BV M → Cline2 f d e) ∧ ∀ x>b,e x=0 := by
    by_cases h : BV M
    · exact ⟨fun _ => 0,fun h' => (h' h).elim,fun _ _ => rfl⟩
    · obtain ⟨e,_,hC,hE⟩ := Mata2024.Bridges.candidateDerivBorelProfile f d₀ e₀ b hp
        h₁ (h₂ h) hEx
      exact ⟨e,fun _ => hC,fun x hx => (hE x hx).2⟩
  obtain ⟨e,h₂',hE⟩ := hProf
  obtain ⟨hN,hNC⟩ := Mata2024.Bridges.mataClineToNoba f d e hm h₁'
  have hN2 (h : ¬ Noba2021.BV N) : Noba2021.Cline2 f d e := hNC (h₂' h)
  have hL : LipschitzWith ⟨β,hβ'.le⟩ f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq]
    exact (Noba2021.Bridges.controlSlopeConsequences f β hβ'.le hs).1 x y
  have hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν :=
    ⟨measurable_abs.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall abs_nonneg)).mpr
        (Noba2021.Bridges.unitMomentImpliesLargeJumpMoment P F N hM.1)⟩
  obtain ⟨g,C,hC,hgc,hgB,hgEq,hgC,hEq⟩ := Mata2024.Bridges.clippedBandPayoff M b α hp w hw.1
  have hCa : 0≤β*α/r := div_nonneg (mul_nonneg hβ'.le hα.le) hr.le
  have hgLip : LipschitzWith ⟨β*α/r,hCa⟩ g := by
    rw [show g=(fun y => w (max 0 (min b y))) from funext hgC]
    exact Mata2024.Bridges.clippedBandPayoffLipschitz b α r β hb hCa w hw
  have Eq : (fun y => barrierValue M q r β b y g) = f := by
    funext y
    change v M α β b y + r * fullOccupation M α y (barrier M b y) g =
      v M α β b y + r * fullOccupation M α y (barrier M b y) w
    rw [hEq y]
  have hAE := Mata2024.Bridges.barrierPoissonInteriorAe M hM b q r β C hp hα hβ' hC g d e
    ⟨β*α/r,hCa⟩ hgLip hgB hBig (Eq.symm ▸ hN) (fun h => Eq.symm ▸ hN2 h) (Eq.symm ▸ hs)
  dsimp only at hAE
  rw [Eq] at hAE
  have Ha : ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) b), generator M f d e x-α*f x+r*w x=0 := by
    filter_upwards [hAE,ae_restrict_mem measurableSet_Ioo] with x ho hx
    rw [← hgEq ⟨hx.1.le,hx.2.le⟩]
    have hy := congrFun Eq x
    change generator M f d e x-α*barrierValue M q r β b x g+r*g x=0 at ho
    rwa [hy] at ho
  have hcw : ContinuousOn w (Ioi 0) := hw.1.mono Ioi_subset_Ici_self
  obtain ⟨E,hEC,hEe,hG⟩ := Mata2024.Bridges.poissonGeneratorResidualEverywhere M hM
    b α r hp f d e w ⟨β,hβ'.le⟩ hL hBig hm h₁' h₂' hcw hE Ha
  have hIN := Mata2024.Bridges.generatorIntegrableFromUnitMoment N hM.1 f d E hN
    (fun h => (Mata2024.Bridges.mataClineToNoba f d E hm h₁').2 (hEC h))
  exact ⟨d,E,h₁',hEC,hs,hIN,hG,fun x hx => ⟨he x hx,hEe x hx⟩⟩
