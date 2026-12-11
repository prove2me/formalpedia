-- Prove2me | solution 1 for Mata2024.Bridges.tripleBarrierPoissonGenerator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:44:16.222538+00:00
-- url     : https://prove2.me/submissions/6f4cec5f-bcf6-4ecc-a467-99ff64995d68

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_e3.hex_74.Thm_Mata2024_Bridges_stoppedRelativeBarrierPoisson
import Theorems.hex_fb.hex_e8.Thm_Mata2024_Bridges_finiteStoppedOccupationProduct
import Theorems.hex_bd.hex_14.Thm_Mata2024_Bridges_averageRetainsStoppedPoissonLocally
import Theorems.hex_85.hex_bf.Thm_Mata2024_Bridges_normalizedStoppedOccupationLimit
import Theorems.hex_95.hex_ba.Thm_Mata2024_Bridges_positiveAveragePreservesLipschitz
import Theorems.hex_22.hex_7b.Thm_Mata2024_Bridges_positiveAveragePreservesBound
import Theorems.hex_15.hex_a2.Thm_Mata2024_Bridges_stoppedCoordinateSupFromUnitMoment
import Theorems.hex_68.hex_eb.Thm_Mata2024_Bridges_rightContinuousProcessJointVersion
import Theorems.hex_25.hex_aa.Thm_Mata2024_Bridges_smoothStoppedGeneratorWithSource
import Theorems.hex_b9.hex_ab.Thm_Mata2024_Bridges_tripleAverageGeneratorDefectExact
import Theorems.hex_fa.hex_cd.Thm_Noba2021_Bridges_relativeBandExitClock
import Theorems.hex_3e.hex_cb.Thm_Noba2021_Bridges_triplePositiveAverageRegularity
import Theorems.hex_ef.hex_24.Thm_Noba2021_Bridges_controlSlopeConsequences
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (b q r β δ ε C x : ℝ) (hb : 0 < b) (hα : 0 < q+r) (hβ : 0<β) (hC : 0≤C)
    (hδ : 0 < δ) (hε : 0 < ε) (hx : δ ≤ x) (hxb : x+6*ε ≤ b-δ)
    (g d e : ℝ→ℝ) (Lg : ℝ≥0) (hg : LipschitzWith Lg g) (hgB : ∀ y, ‖g y‖≤C)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (h₁ : Noba2021.Cline1 (fun y => barrierValue M q r β b y g) d)
    (h₂ : ¬ BV M → Noba2021.Cline2 (fun y => barrierValue M q r β b y g) d e)
    (hs : Slopes (fun y => barrierValue M q r β b y g) β) :
    let A (f : ℝ→ℝ) (y : ℝ) := (∫ s in ε..2*ε,f (y+s))/ε
    let V (y : ℝ) := barrierValue M q r β b y g
    let H (y : ℝ) := generator M V d e y-(q+r)*V y
    A (A (A H)) x+r*A (A (A g)) x=0 := by
  classical
  dsimp only
  let α := q+r
  let N : Noba2021.Model P F :=
    ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  let A (f : ℝ→ℝ) (y : ℝ) := (∫ s in ε..2*ε,f (y+s))/ε
  let V (y : ℝ) := barrierValue M q r β b y g
  let V1 := A V
  let V2 := A V1
  let V3 := A V2
  let g1 := A g
  let g2 := A g1
  let g3 := A g2
  let L : ℝ≥0 := ⟨β,hβ.le⟩
  let τ (ω : Ω) := min (firstAbove M.X δ ω) (firstAbove (fun t ω => -M.X t ω) δ ω)
  obtain ⟨hτ,hBand⟩ := Noba2021.Bridges.relativeBandExitClock N δ hδ
  have hmτ : Measurable (fun ω => (τ ω : ℝ≥0∞)) := hτ.measurable.mono hτ.measurableSpace_le le_rfl
  have hτ0 : ∀ᵐ ω ∂P, (0:ℝ≥0∞)<(τ ω:ℝ≥0∞) := by
    filter_upwards [hBand] with ω ho
    by_contra! h
    have ht : τ ω = (0:WithTop ℝ≥0) := le_antisymm (not_lt.mp h) bot_le
    have H := ho.2 0 ht
    simpa only [N,congrFun M.levy.start_zero ω,abs_zero,hδ.not_ge] using H
  have hL : LipschitzWith L V := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq,Real.dist_eq]
    exact (Noba2021.Bridges.controlSlopeConsequences V β hβ.le hs).1 x y
  have hL1 := Mata2024.Bridges.positiveAveragePreservesLipschitz V L hL ε hε
  have hL2 := Mata2024.Bridges.positiveAveragePreservesLipschitz V1 L hL1 ε hε
  have hg1 := Mata2024.Bridges.positiveAveragePreservesLipschitz g Lg hg ε hε
  have hg2 := Mata2024.Bridges.positiveAveragePreservesLipschitz g1 Lg hg1 ε hε
  have hg3 := Mata2024.Bridges.positiveAveragePreservesLipschitz g2 Lg hg2 ε hε
  have hgB1 := Mata2024.Bridges.positiveAveragePreservesBound g C hC hgB ε hε
  have hgB2 := Mata2024.Bridges.positiveAveragePreservesBound g1 C hC hgB1 ε hε
  have hgB3 := Mata2024.Bridges.positiveAveragePreservesBound g2 C hC hgB2 ε hε
  obtain ⟨_,hV3,hSmooth,_,B₂,B₃,hB₂,hB₃,hb₂,hb₃⟩ :=
    Noba2021.Bridges.triplePositiveAverageRegularity V β ε hβ hε hs
  obtain ⟨Y,hmY,hY⟩ := Mata2024.Bridges.rightContinuousProcessJointVersion P M.X
    (fun t => (M.adapted t).mono (F.le t) le_rfl) (M.levy.cadlag_ae.mono (fun _ h t => (h t).1))
  let Q (t : ℝ) := r*occupation P α (fun u ω => x+M.X u ω)
    (fun ω => min (τ ω) (t.toNNReal:WithTop ℝ≥0)) g3
  have hQ : Tendsto (fun t => Q t/t) (𝓝[>]0) (𝓝 (r*g3 x)) := by
    have H := Mata2024.Bridges.normalizedStoppedOccupationLimit M τ hmτ hτ0 α C x hα hC
      g3 hg3.continuous hgB3
    simpa only [Q,mul_div_assoc] using H.const_mul r
  have hH (t : ℝ≥0) (ht : t≤1) :
      let σ (ω : Ω) := min (τ ω) (t:WithTop ℝ≥0)
      let S (ω : Ω) : ℝ≥0 := (σ ω).untopD 0
      V3 x=(∫ ω,Real.exp (-α*(S ω:ℝ))*V3 (x+M.X (S ω) ω) ∂P)+Q (t:ℝ) := by
    dsimp only
    let σ (ω : Ω) := min (τ ω) (t:WithTop ℝ≥0)
    let S (ω : Ω) : ℝ≥0 := (σ ω).untopD 0
    let D (ω : Ω) := disc α (σ ω)
    let μ := volume.restrict (Ioc (0:ℝ) (t:ℝ))
    let P' := P.prod μ
    letI : IsFiniteMeasure μ := ⟨by simp [μ]⟩
    let c (p : Ω×ℝ) := if (p.2.toNNReal:ℝ≥0∞) < (show ℝ≥0∞ from τ p.1) then Real.exp (-α*max 0 p.2) else 0
    have hc : Measurable c := Measurable.ite
      (measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_snd.real_toNNReal)
        (hmτ.comp measurable_fst))
      (Real.continuous_exp.measurable.comp ((measurable_const.max measurable_snd).const_mul (-α)))
      measurable_const
    have hcB (p : Ω×ℝ) : 0≤c p ∧ c p≤1 := by
      unfold c
      split_ifs
      · exact ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (le_max_left _ _))⟩
      · exact ⟨le_rfl,zero_le_one⟩
    have hσ : IsStoppingTime F σ := hτ.min_const t
    have hFin (ω : Ω) : σ ω≠⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
    have hD (ω : Ω) : D ω=Real.exp (-α*(S ω:ℝ)) := if_neg (hFin ω)
    have hDm : Measurable D := (Noba2021.Bridges.discountContinuous α hα).measurable.comp
      (hσ.measurable.mono hσ.measurableSpace_le le_rfl)
    have hDb (ω : Ω) : 0≤D ω ∧ D ω≤1 := by
      rw [hD]
      exact ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (S ω).coe_nonneg)⟩
    obtain ⟨I,hIm,hIi,hIE,hHarm⟩ := Mata2024.Bridges.stoppedRelativeBarrierPoisson M hM
      b q r β δ C hb hα hδ hC g hg.continuous.measurable hgB t ht
    obtain ⟨hS,hSup⟩ := Mata2024.Bridges.stoppedCoordinateSupFromUnitMoment N hM.1 1
    have hYi : Integrable Y P' := by
      have ha : ∀ᵐ p ∂P', p.2∈Ioc (0:ℝ) (t:ℝ) :=
        (Measure.quasiMeasurePreserving_snd (μ := P) (ν := μ)).ae (ae_restrict_mem measurableSet_Ioc)
      have h := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := μ)).ae (hY.and hSup)
      refine (hS.abs.comp_fst μ).mono' hmY.aestronglyMeasurable ?_
      filter_upwards [ha,h] with p hp hh
      have hT : p.2.toNNReal≤1 := by
        exact_mod_cast ((Real.coe_toNNReal _ hp.1.le).trans_le (hp.2.trans (by exact_mod_cast ht)))
      calc
        ‖Y p‖ = |M.X p.2.toNNReal p.1| := by rw [Real.norm_eq_abs,hh.1 p.2]
        _ ≤ _ := (hh.2 _ hT).trans (le_abs_self _)
    have hA (y : ℝ) (hy : y∈Icc δ (b-δ)) :
        V y=(∫ ω,D ω*V (y+I ω) ∂P)+r*(∫ p,c p*g (y+Y p) ∂P') := by
      have H := (hHarm y hy).2
      have J := Mata2024.Bridges.finiteStoppedOccupationProduct P τ hmτ M.X Y hmY hY
        α C y hα hC g hg.continuous.measurable hgB t
      have J' : occupation P α (fun u ω => y+M.X u ω) σ g =
          ∫ p,c p*g (y+Y p) ∂P' := J
      change V y=(∫ ω,D ω*V (y+I ω) ∂P)+r*occupation P α (fun u ω => y+M.X u ω) σ g at H
      rwa [J'] at H
    have H₁ := Mata2024.Bridges.averageRetainsStoppedPoissonLocally P P' V g L Lg hL hg
      I D hIm hIi hDm (fun w => (hDb w).1) (fun w => (hDb w).2)
      Y c hmY hYi hc (fun z => (hcB z).1) (fun z => (hcB z).2) δ (b-δ) ε r hε hA
    have H₂ := Mata2024.Bridges.averageRetainsStoppedPoissonLocally P P' V1 g1 L Lg hL1 hg1
      I D hIm hIi hDm (fun w => (hDb w).1) (fun w => (hDb w).2)
      Y c hmY hYi hc (fun z => (hcB z).1) (fun z => (hcB z).2) δ (b-δ-2*ε) ε r hε H₁
    have H₃ := Mata2024.Bridges.averageRetainsStoppedPoissonLocally P P' V2 g2 L Lg hL2 hg2
      I D hIm hIi hDm (fun w => (hDb w).1) (fun w => (hDb w).2)
      Y c hmY hYi hc (fun z => (hcB z).1) (fun z => (hcB z).2) δ (b-δ-2*ε-2*ε) ε r hε H₂
    have hx' : x∈Icc δ (b-δ-2*ε-2*ε-2*ε) := ⟨hx,by change x≤b-δ-2*ε-2*ε-2*ε; linarith⟩
    have H := H₃ x hx'
    have hQ' : Q (t:ℝ)=r*(∫ p,c p*g3 (x+Y p) ∂P') := by
      simp only [Q,Real.toNNReal_coe]
      have J := Mata2024.Bridges.finiteStoppedOccupationProduct P τ hmτ M.X Y hmY hY
        α C x hα hC g3 hg3.continuous.measurable hgB3 t
      apply congrArg (fun z : ℝ => r*z)
      refine J.trans ?_
      apply integral_congr_ae
      apply Eventually.of_forall
      intro p
      rfl
    rw [hQ']
    refine H.trans (congrArg (fun z : ℝ => z+r*(∫ p,c p*g3 (x+Y p) ∂P')) ?_)
    apply integral_congr_ae
    filter_upwards [hIE] with ω ho
    change D ω*V3 (x+I ω)=_
    rw [hD,ho]
  have hID := Mata2024.Bridges.smoothStoppedGeneratorWithSource N hM.1 hBig
    V3 L hV3 hSmooth B₂ B₃ hB₂ hB₃ hb₂ hb₃ τ hτ δ α x hδ hα.le
    (hBand.mono (fun _ h => h.2)) Q (r*g3 x) hQ hH
  have H := Mata2024.Bridges.tripleAverageGeneratorDefectExact N V d e α β ε x hβ hε
    (hδ.le.trans hx) hBig h₁ h₂ hs hL
  change Noba2021.generator N V3 (deriv V3) (iteratedDeriv 2 V3) x-α*V3 x = _ at H
  change (let H₀ (y : ℝ) := Noba2021.generator N V d e y-α*V y
    A (A (A H₀)) x+r*g3 x=0)
  dsimp only
  exact (congrArg (fun z : ℝ => z+r*g3 x) H.symm).trans hID
