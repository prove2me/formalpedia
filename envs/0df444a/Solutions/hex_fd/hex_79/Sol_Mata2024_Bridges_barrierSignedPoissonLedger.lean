-- Prove2me | solution 1 for Mata2024.Bridges.barrierSignedPoissonLedger
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:51:50.67047+00:00
-- url     : https://prove2.me/submissions/5aca1c7b-e827-477d-84b3-07eb32823daa

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_79.hex_a8.Thm_Mata2024_Bridges_discountedBoundedOnBandLinear
import Theorems.hex_58.hex_ce.Thm_Mata2024_Bridges_mataClineToNoba
import Theorems.hex_78.hex_24.Thm_Mata2024_Bridges_originalBarrierFiniteGeneratorLedgerFromUnitMoment
import Theorems.hex_fe.hex_f3.Thm_Mata2024_Bridges_barrierPerpetualGeneratorLedgerFromFiniteFromUnitMoment
import Theorems.hex_38.hex_5e.Thm_Mata2024_Bridges_positiveBarrierCashFromUnitMoment
import Theorems.hex_bd.hex_02.Thm_Mata2024_Bridges_zeroBarrierCashFromUnitMoment
import Theorems.hex_46.hex_e7.Thm_Mata2024_Bridges_bvBarrierLowerCashPureJumpFromUnitMoment
import Theorems.hex_de.hex_a5.Thm_Noba2021_Bridges_barrierStieltjesChargedPathData
import Theorems.hex_c7.hex_5b.Thm_Noba2021_Bridges_bvNegativeDriftImmediateLowerPassage
import Theorems.hex_a5.hex_1b.Thm_Noba2021_Bridges_ubvStrictPassageZero
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Integrable (M.X 1) P)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (q r β a b : ℝ) (hq : 0<q) (hr : 0<r) (hβ : 1<β)
    (ha : 0≤a) (hab : a≤b) (hEl : Eligible M b) (w : ℝ→ℝ) (hw : Payoff w (q+r) r β)
    (f d e g : ℝ→ℝ) (hd : Measurable d) (hs : Slopes f β)
    (h₁ : Cline1 f d) (h₂ : ¬BV M → Cline2 f d e)
    (hAff : ∀ z≥a,f z=f a+(z-a)) (hLower : ∀ z≤0,f z=f 0+β*z)
    (hSlope : downRegular M → Tendsto (fun t => (f t-f 0)/t) (𝓝[>] (0:ℝ)) (𝓝 β))
    (hgm : Measurable g)
    (hGen : ∀ x>0,g x=generator M f d e x-(q+r)*f x+r*w x)
    (hRight : ∀ x≥0, ContinuousWithinAt g (Ici x) x)
    (hBnd : ∀ B≥0, ∃ C≥0,∀ x∈Icc (0:ℝ) B, |g x|≤C) :
    ∃ Y : Ω×ℝ→ℝ, Measurable Y ∧
      (∀ᵐ ω ∂P,Y (ω,0)=b ∧ (∀ t≥0,Y (ω,t)∈Icc 0 b) ∧
        ContinuousWithinAt (fun t => Y (ω,t)) (Ici (0:ℝ)) 0) ∧
      barrierValue M q r β b b w-f b =
        ∫ ω, ∫ t in Ici (0:ℝ),Real.exp (-(q+r)*t)*g (Y (ω,t)) ∂volume ∂P := by
  let α := q+r
  let N : Noba2021.Model P F :=
    ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  let π := Noba2021.barrier N b b
  let G (x : ℝ) := g x-r*w (max 0 x)
  have hα : 0<α := add_pos hq hr
  have hb : 0≤b := ha.trans hab
  have hW : Continuous (fun x => w (max 0 x)) := by
    exact hw.1.comp_continuous (continuous_const.max continuous_id) (fun _ => mem_Ici.mpr (le_max_left _ _))
  have hGm : Measurable G := hgm.sub (hW.measurable.const_mul r)
  have hGR (x : ℝ) (hx : 0≤x) : ContinuousWithinAt G (Ici x) x :=
    (hRight x hx).sub (hW.continuousWithinAt.const_mul r)
  have hG (x : ℝ) (hx : 0<x) : G x=Noba2021.generator N f d e x-α*f x := by
    dsimp [G]
    rw [max_eq_right hx.le,hGen x hx]
    change generator M f d e x-α*f x+r*w x-r*w x=generator M f d e x-α*f x
    ring
  have hBW (B : ℝ) : ∃ C≥0, ∀ x∈Icc (0:ℝ) B, |w x|≤C := by
    have H : IsCompact ((fun x => w (max 0 x)) '' Icc (0:ℝ) B) := isCompact_Icc.image hW
    obtain ⟨C,hC⟩ := H.isBounded.subset_ball (0:ℝ)
    refine ⟨max C 0,le_max_right ..,fun x hx => ?_⟩
    have J := hC (show w (max 0 x)∈_ from ⟨x,hx,rfl⟩)
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,max_eq_right hx.1] at J
    exact J.le.trans (le_max_left ..)
  have hGB (B : ℝ) (hB : 0≤B) : ∃ C≥0,∀ x∈Icc (0:ℝ) B, |G x|≤C := by
    obtain ⟨D,hD,hBD⟩ := hBnd B hB
    obtain ⟨E,hE,hBE⟩ := hBW B
    refine ⟨D+r*E,by positivity,fun x hx => ?_⟩
    unfold G
    rw [max_eq_right hx.1]
    exact (abs_sub _ _).trans (by rw [abs_mul,abs_of_pos hr]; gcongr; exacts [hBD _ hx,hBE _ hx])
  obtain ⟨N₁,N₂⟩ := Mata2024.Bridges.mataClineToNoba f d e hd h₁
  have hN₂ (h : ¬Noba2021.BV N) : Noba2021.Cline2 f d e := N₂ (h₂ h)
  obtain ⟨Y,A,B,hY,hPath⟩ :=
    Noba2021.Bridges.barrierStieltjesChargedPathData N b b hEl ⟨hb,le_rfl⟩
  have hYB : ∀ᵐ ω ∂P, ∀ t≥0,Y (ω,t)∈Icc 0 b :=
    hPath.mono (fun _ h => h.2.2.2.2.2.2.2.2.1)
  have hπ : Noba2021.Admissible N α b π := by
    rcases hEl with hp|⟨he,hBV⟩
    · exact (Mata2024.Bridges.positiveBarrierCashFromUnitMoment P F N hM α hα b b hp).1
    · simpa only [π,he] using (Mata2024.Bridges.zeroBarrierCashFromUnitMoment P F N hM α hα 0 hBV).1
  have hAt (T : ℝ≥0) : Tendsto (fun t : ℝ => (f t-f 0)/t) (𝓝[>] 0) (𝓝 β) ∨
      ∀ᵐ ω ∂P, ∃ S : Set ℝ,S.Countable ∧ ((B ω).measure.restrict (Ioc 0 (T:ℝ))) Sᶜ=0 := by
    by_cases h : downRegular M
    · exact Or.inl (hSlope h)
    · right
      have hv : Noba2021.BV N := by
        by_contra hb'
        exact h ((Noba2021.Bridges.ubvStrictPassageZero N hb').mono (fun _ ho => ho.2))
      have hdr : 0≤N.γ-(∫ z in {z : ℝ | |z|<1}, z ∂N.ν) := by
        by_contra! hh
        exact h (Noba2021.Bridges.bvNegativeDriftImmediateLowerPassage N hv hBig hh)
      have H := Mata2024.Bridges.bvBarrierLowerCashPureJumpFromUnitMoment N hv hBig hdr b b hb T
      filter_upwards [H,hPath] with ω ⟨S,hS,hμ⟩ ho
      exact ⟨S,hS,ho.2.2.1.symm ▸ hμ⟩
  have hA := (Noba2021.reflection_exists P F N b b hEl).1.2.mono (fun _ ho => ho.1)
  obtain ⟨C,hC,hBC⟩ := hGB b hb
  have hI := Mata2024.Bridges.barrierPerpetualGeneratorLedgerFromFiniteFromUnitMoment
    N hM α b β b hα hEl hb Y hY hYB f G h₁.1 hGm C hC hBC (by
      intro n
      let T : ℝ≥0 := (n+1:ℕ)
      have hT : 0<T := by unfold T; positivity
      have H := Mata2024.Bridges.originalBarrierFiniteGeneratorLedgerFromUnitMoment
        N hM hBig α b β hα hβ.le π hπ b.toNNReal T hT
        (by simpa only [Real.coe_toNNReal _ hb] using hA)
        f d e hs N₁ hN₂ a (by rwa [Real.coe_toNNReal _ hb]) hAff hLower G hGm hG hGR hGB Y hY A B
        (by simpa only [Real.coe_toNNReal _ hb] using hPath) (hAt T)
      simpa only [T,NNReal.coe_natCast] using H)
  let I (u : ℝ→ℝ) := ∫ ω, ∫ t in Ici (0:ℝ),Real.exp (-α*t)*u (Y (ω,t)) ∂volume ∂P
  have hGW : I G = I (fun x => g x-r*w x) := by
    apply integral_congr_ae
    filter_upwards [hYB] with ω ho
    apply setIntegral_congr_fun measurableSet_Ici
    intro t ht
    dsimp [G]
    rw [max_eq_right (ho t ht).1]
  have hIW : fullOccupation M α b (barrier M b b) w = I w := by
    apply integral_congr_ae
    filter_upwards [hPath] with ω ho
    apply setIntegral_congr_fun measurableSet_Ici
    intro t ht
    have E := (ho.1 t.toNNReal).2.2
    rw [Real.coe_toNNReal _ ht] at E
    change Real.exp (-α*t)*w (reserve M b (barrier M b b) t.toNNReal ω)=_
    change Y (ω,t)=reserve M b (barrier M b b) t.toNNReal ω at E
    exact congrArg (fun y => Real.exp (-α*t)*w y) E.symm
  obtain ⟨Cg,hCg,hCg'⟩ := hBnd b hb
  obtain ⟨Cw,hCw,hCw'⟩ := hBW b
  have hLin := Mata2024.Bridges.discountedBoundedOnBandLinear P Y hY b α (max Cg Cw) r hα
    (hCg.trans (le_max_left ..)) hYB g w hgm (hw.1.mono fun _ h => h.1)
    (fun x hx => (by simpa only [Real.norm_eq_abs] using hCw' x hx : ‖w x‖≤Cw).trans (le_max_right ..))
    (fun x hx => (by simpa only [Real.norm_eq_abs] using hCg' x hx : ‖g x‖≤Cg).trans (le_max_left ..))
  change v M α β b b-f b=I G at hI
  refine ⟨Y,hY,hPath.mono (fun ω ho => by
    rcases ho with ⟨_,_,_,_,_,_,hRc,_,hB,_,_,hStart⟩
    exact ⟨hStart,hB,hRc 0⟩),?_⟩
  change barrierValue M q r β b b w-f b=I g
  change I (fun x => g x-r*w x)=I g-r*I w at hLin
  rw [hGW,hLin] at hI
  change v M α β b b+r*fullOccupation M α b (barrier M b b) w-f b=I g
  rw [hIW]
  linarith
