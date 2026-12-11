-- Prove2me | solution 1 for Mata2024.Bridges.stoppedRelativeBarrierPoisson
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:17:14.993899+00:00
-- url     : https://prove2.me/submissions/bf8e4d79-1d24-4fb5-a577-e89e35265225

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_04.hex_93.Thm_Mata2024_Bridges_stoppingBarrierCashValueFromUnitMoment
import Theorems.hex_c2.hex_5f.Thm_Mata2024_Bridges_stoppingBarrierRewardHarmonic
import Theorems.hex_15.hex_a2.Thm_Mata2024_Bridges_stoppedCoordinateSupFromUnitMoment
import Theorems.hex_fa.hex_cd.Thm_Noba2021_Bridges_relativeBandExitClock
import Theorems.hex_9b.hex_90.Thm_Noba2021_Bridges_cadlagStoppedObservable
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (b q r β δ C : ℝ) (hb : 0 < b) (hα : 0 < q+r) (hδ : 0 < δ) (hC : 0 ≤ C)
    (w : ℝ→ℝ) (hm : Measurable w) (hB : ∀ y, ‖w y‖ ≤ C)
    (t : ℝ≥0) (ht : t≤1) :
    let τ (ω : Ω) := min (firstAbove M.X δ ω) (firstAbove (fun t ω => -M.X t ω) δ ω)
    let σ (ω : Ω) := min (τ ω) (t:WithTop ℝ≥0)
    ∃ Z : Ω→ℝ, Measurable Z ∧ Integrable Z P ∧
      (∀ᵐ ω ∂P, Z ω=M.X ((σ ω).untopD 0) ω) ∧
      ∀ y∈Icc δ (b-δ),
        let G x := barrierValue M q r β b x w
        Integrable (fun ω => disc (q+r) (σ ω)*G (y+Z ω)) P ∧
        G y=(∫ ω,disc (q+r) (σ ω)*G (y+Z ω) ∂P)+
          r*occupation P (q+r) (fun u ω => y+M.X u ω) σ w := by
  dsimp only
  let α := q+r
  let N : Noba2021.Model P F :=
    ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  let τ (ω : Ω) := min (firstAbove M.X δ ω) (firstAbove (fun t ω => -M.X t ω) δ ω)
  let σ (ω : Ω) := min (τ ω) (t:WithTop ℝ≥0)
  obtain ⟨hτ,hBnd⟩ := Noba2021.Bridges.relativeBandExitClock N δ hδ
  have hσ : IsStoppingTime F σ := hτ.min_const t
  obtain ⟨Z,hZ,hZE⟩ := Noba2021.Bridges.cadlagStoppedObservable N σ hσ 0
  have hZm := hZ.mono hσ.measurableSpace_le le_rfl
  have hf (ω : Ω) : σ ω≠⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
  have he : ∀ᵐ ω ∂P, Z ω=M.X ((σ ω).untopD 0) ω := by
    filter_upwards [hZE] with ω ho
    cases hs : σ ω with
    | top => exact ((hf ω) hs).elim
    | coe s => simpa only [zero_add,hs,WithTop.untopD_coe] using ho s hs
  obtain ⟨hI,hS⟩ := Mata2024.Bridges.stoppedCoordinateSupFromUnitMoment N hM.1 1
  have hZb : Integrable Z P := hI.abs.mono' hZm.aestronglyMeasurable (by
    filter_upwards [he,hS] with ω hz hs
    have hST : (σ ω).untopD 0≤t := by
      cases hσ' : σ ω with
      | top => exact ((hf ω) hσ').elim
      | coe s =>
        simp only [WithTop.untopD_coe]
        exact WithTop.coe_le_coe.mp (hσ'.symm.trans_le (min_le_right _ _))
    rw [Real.norm_eq_abs,hz]
    exact (hs _ (hST.trans ht)).trans (le_abs_self _))
  refine ⟨Z,hZm,hZb,he,?_⟩
  intro y hy
  let U (ω : Ω) := y+Z ω
  have hU : Measurable[hσ.measurableSpace] U := measurable_const.add hZ
  have hb' : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, (u:WithTop ℝ≥0)<σ ω → y+M.X u ω∈Icc 0 b := by
    filter_upwards [hBnd] with ω ho
    intro u hu
    have H := abs_le.mp (ho.1 u (hu.trans_le (min_le_left _ _)))
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hVal : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, σ ω=(s:WithTop ℝ≥0) → U ω=y+M.X s ω := by
    filter_upwards [hZE] with ω ho
    intro s hs
    simp only [U,ho s hs,zero_add,N]
  obtain ⟨hVi,hVE⟩ := Mata2024.Bridges.stoppingBarrierCashValueFromUnitMoment N hM.1
    b α y β hb hα σ hσ U hU hb' hVal
  obtain ⟨hOi,hOE⟩ := Mata2024.Bridges.stoppingBarrierRewardHarmonic M b α C y hb hα hC
    σ hσ hf U hU hb' hVal w hm hB
  let f (z : ℝ) := barrierValue M q r β b z w
  have e (ω : Ω) :
      disc α (σ ω)*f (U ω)=disc α (σ ω)*v M α β b (U ω)+
        r*(disc α (σ ω)*fullOccupation M α (U ω) (barrier M b (U ω)) w) := by
    unfold f barrierValue α
    ring
  have hEq : (fun ω => disc α (σ ω)*f (U ω)) = _ := funext e
  change Integrable (fun ω => disc α (σ ω)*f (U ω)) P ∧
    f y=(∫ ω,disc α (σ ω)*f (U ω) ∂P)+r*occupation P α (fun u ω => y+M.X u ω) σ w
  rw [hEq]
  have hVi' : Integrable (fun ω => disc α (σ ω)*v M α β b (U ω)) P := hVi
  have hOi' : Integrable (fun ω => disc α (σ ω)*fullOccupation M α (U ω) (barrier M b (U ω)) w) P := hOi
  refine ⟨hVi'.add (hOi'.const_mul r),?_⟩
  rw [integral_add hVi' (hOi'.const_mul r),integral_const_mul]
  have hVE' : v M α β b y = ∫ ω,disc α (σ ω)*v M α β b (U ω) ∂P := hVE
  have hOE' : fullOccupation M α y (barrier M b y) w = _ := hOE
  change v M α β b y+r*fullOccupation M α y (barrier M b y) w = _
  rw [hVE',hOE']
  ring
