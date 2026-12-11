-- Prove2me | solution 1 for Mata2024.Bridges.startingReserveGapAtExpClock
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:54:03.667991+00:00
-- url     : https://prove2.me/submissions/24bb59db-c22a-4aa4-a7c2-657d4b0ee8f4

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_bb.hex_3b.Thm_Mata2024_Bridges_baseLevyInteriorPassageContinuity
import Theorems.hex_f2.hex_18.Thm_Mata2024_Bridges_shiftedFirstPassagesMeasurable
import Theorems.hex_42.hex_ca.Thm_Mata2024_Bridges_exponentialClockAvoidsRandomTime
import Theorems.hex_4e.hex_77.Thm_Mata2024_Bridges_clockSurvivalExpectationContinuous
import Theorems.hex_a4.hex_4b.Thm_Mata2024_Bridges_modelStartingGapExitSandwich
import Theorems.hex_62.hex_7a.Thm_Mata2024_Bridges_finiteMassOrderedWidthGapEventually
import Theorems.hex_da.hex_f0.Thm_Noba2021_reserve_perturbation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false
noncomputable section

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (q b x : ℝ) (hq : 0<q) (hx : x∈Ioo 0 b)
    (Z : ℝ→Ω×ℝ→ℝ) (hmZ : ∀ y,Measurable (Z y))
    (hZ : ∀ y, ∀ᵐ ω ∂P, ∀ t,Z y (ω,t)=reserve M y (barrier M b y) t.toNNReal ω)
    (u v : ℝ→ℝ) (hu : ContinuousAt u 0) (hv : ContinuousAt v 0)
    (hu0 : u 0=x) (hv0 : v 0=x)
    (hwin : ∀ᶠ ε : ℝ in 𝓝[>]0, 0≤u ε ∧ u ε≤x ∧ x≤v ε ∧ v ε≤b ∧ v ε=u ε+ε) :
    let μ := P.prod (expMeasure q)
    let T (ω : Ω) : ℝ≥0∞ := min (firstAbove (fun t w => x+M.X t w) b ω)
      (firstBelow (fun t w => x+M.X t w) 0 ω)
    let m (z : Ω×ℝ) := if (z.2.toNNReal:ℝ≥0∞)<T z.1 then (1:ℝ) else 0
    let d (ε : ℝ) (z : Ω×ℝ) := (Z (v ε) z-Z (u ε) z)/ε
    Measurable m ∧ (∀ z,m z=0 ∨ m z=1) ∧
      (∀ᶠ ε : ℝ in 𝓝[>]0,∀ᵐ z ∂μ,d ε z∈Icc (0:ℝ) 1) ∧
      Tendsto (fun ε : ℝ => ∫ z,|d ε z-m z| ∂μ) (𝓝[>]0) (𝓝 0) := by
  dsimp only
  let μ := P.prod (expMeasure q)
  letI : IsProbabilityMeasure (expMeasure q) := isProbabilityMeasure_expMeasure hq
  let N : Noba2021.Model P F := ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  let U (y : ℝ) (ω : Ω) : ℝ≥0∞ := firstAbove (fun t w => y+M.X t w) b ω
  let D (y : ℝ) (ω : Ω) : ℝ≥0∞ := firstBelow (fun t w => y+M.X t w) 0 ω
  let T (ω : Ω) := min (U x ω) (D x ω)
  let e (z : Ω×ℝ) : ℝ≥0∞ := z.2.toNNReal
  let m (z : Ω×ℝ) := if e z<T z.1 then (1:ℝ) else 0
  let d (ε : ℝ) (z : Ω×ℝ) := (Z (v ε) z-Z (u ε) z)/ε
  let τ₁ (ε : ℝ) (z : Ω×ℝ) := min (U (v ε) z.1) (D (u ε) z.1)
  let τ₂ (ε : ℝ) (z : Ω×ℝ) := min (U (u ε) z.1) (D (v ε) z.1)
  let L (ε : ℝ) (z : Ω×ℝ) := if e z<τ₁ ε z then (1:ℝ) else 0
  let R (ε : ℝ) (z : Ω×ℝ) := if e z<τ₂ ε z then (1:ℝ) else 0
  have hmU (y : ℝ) := (Mata2024.Bridges.shiftedFirstPassagesMeasurable M b y).1
  have hmD (y : ℝ) := (Mata2024.Bridges.shiftedFirstPassagesMeasurable M b y).2
  have hmT : Measurable T := (hmU x).min (hmD x)
  have hme : Measurable e := measurable_coe_nnreal_ennreal.comp measurable_snd.real_toNNReal
  have hmm : Measurable m := Measurable.ite (measurableSet_lt hme (hmT.comp measurable_fst))
    measurable_const measurable_const
  have hmm₀ (z : Ω×ℝ) : m z=0 ∨ m z=1 := by unfold m; split <;> simp
  have hmτ₁ (ε : ℝ) : Measurable (τ₁ ε) :=
    ((hmU (v ε)).comp measurable_fst).min ((hmD (u ε)).comp measurable_fst)
  have hmτ₂ (ε : ℝ) : Measurable (τ₂ ε) :=
    ((hmU (u ε)).comp measurable_fst).min ((hmD (v ε)).comp measurable_fst)
  have hmL (ε : ℝ) : Measurable (L ε) :=
    Measurable.ite (measurableSet_lt hme (hmτ₁ ε)) measurable_const measurable_const
  have hmR (ε : ℝ) : Measurable (R ε) :=
    Measurable.ite (measurableSet_lt hme (hmτ₂ ε)) measurable_const measurable_const
  have hoU (y y' : ℝ) (hy : y≤y') (ω : Ω) : U y' ω≤U y ω := by
    unfold U firstAbove
    apply sInf_le_sInf
    rintro z ⟨t,ht,hyx,rfl⟩
    exact ⟨t,ht,by linarith,rfl⟩
  have hoD (y y' : ℝ) (hy : y≤y') (ω : Ω) : D y ω≤D y' ω := by
    unfold D firstBelow
    apply sInf_le_sInf
    rintro z ⟨t,ht,hyx,rfl⟩
    exact ⟨t,ht,by linarith,rfl⟩
  have hPos : ∀ᶠ ε : ℝ in 𝓝[>]0, 0<ε := self_mem_nhdsWithin
  have hb : 0<b := hx.1.trans hx.2
  have hBound : ∀ᶠ ε : ℝ in 𝓝[>]0,∀ᵐ z ∂μ, 0≤L ε z ∧ R ε z≤1 ∧
      L ε z ≤ m z ∧ m z≤R ε z ∧ L ε z≤d ε z ∧ d ε z≤R ε z := by
    filter_upwards [hPos,hwin] with ε hp hW
    obtain ⟨h0,h1,h2,h3,heq⟩ := hW
    have hgap := Noba2021.reserve_perturbation P F N b (u ε) ε hb h0 hp.le (heq ▸ h3)
    have hcash := Mata2024.Bridges.modelStartingGapExitSandwich N b (u ε) ε hb h0 hp.le (heq ▸ h3)
    have pull (p : Ω→Prop) (h : ∀ᵐ ω ∂P,p ω) : ∀ᵐ z ∂μ,p z.1 :=
      Measure.quasiMeasurePreserving_fst.ae h
    filter_upwards [pull _ hgap,pull _ hcash,pull _ (hZ (u ε)),pull _ (hZ (v ε))]
      with z hg hc hu hv
    obtain ⟨ω,t⟩ := z
    have hω := (hg.2.2 t.toNNReal).2.2
    have hd : d ε (ω,t)∈Icc (0:ℝ) 1 := by
      dsimp only [d]
      rw [hu t,hv t,heq]
      exact ⟨div_nonneg hω.1 hp.le,(div_le_iff₀ hp).mpr (by rw [one_mul]; exact hω.2)⟩
    have hL₀ : 0≤L ε (ω,t) := by unfold L; split <;> norm_num
    have hR₁ : R ε (ω,t)≤1 := by unfold R; split <;> norm_num
    have hm₀ (ω : Ω) (t : ℝ) : 0 ≤ m (ω,t) := by unfold m; split <;> norm_num
    have hm₁ (ω : Ω) (t : ℝ) : m (ω,t)≤1 := by unfold m; split <;> norm_num
    refine ⟨hL₀,hR₁,?_,?_,?_,?_⟩
    · by_cases H : e (ω,t)<τ₁ ε (ω,t)
      · have H' : e (ω,t)<T ω := H.trans_le (min_le_min (hoU x (v ε) h2 ω) (hoD (u ε) x h1 ω))
        simp only [L,m,if_pos H,if_pos H',le_rfl]
      · simpa only [L,if_neg H] using hm₀ ω t
    · by_cases H : e (ω,t)<T ω
      · have H' : e (ω,t)<τ₂ ε (ω,t) := H.trans_le (min_le_min (hoU (u ε) x h1 ω) (hoD x (v ε) h2 ω))
        simp only [m,R,if_pos H,if_pos H',le_rfl]
      · have H' : 0≤R ε (ω,t) := by unfold R; split <;> norm_num
        simpa only [m,if_neg H] using H'
    · by_cases H : e (ω,t)<τ₁ ε (ω,t)
      · have hhh := H
        change (t.toNNReal:WithTop ℝ≥0) < min
          (Noba2021.firstAbove (fun t w => (v ε)+N.X t w) b ω)
          (Noba2021.firstBelow (fun t w => (u ε)+N.X t w) 0 ω) at hhh
        rw [heq] at hhh
        have H' := (hc t.toNNReal).1 t.toNNReal hhh
        have hh : d ε (ω,t)=1 := by
          dsimp only [d]
          rw [hu t,hv t,heq]
          change (Noba2021.reserve N (u ε+ε) (Noba2021.barrier N b (u ε+ε)) t.toNNReal ω-
            Noba2021.reserve N (u ε) (Noba2021.barrier N b (u ε)) t.toNNReal ω)/ε=1
          rw [H'.1,H'.2]
          field_simp [hp.ne'] <;> ring
        simp only [L,if_pos H,hh,le_rfl]
      · simpa only [L,if_neg H] using hd.1
    · by_cases H : e (ω,t)<τ₂ ε (ω,t)
      · simpa only [R,if_pos H] using hd.2
      · have hhh := le_of_not_gt H
        change min (Noba2021.firstAbove (fun t w => (u ε)+N.X t w) b ω)
          (Noba2021.firstBelow (fun t w => (v ε)+N.X t w) 0 ω) ≤
          (t.toNNReal:WithTop ℝ≥0) at hhh
        rw [heq] at hhh
        have hh : d ε (ω,t)=0 := by
          dsimp only [d]
          rw [hu t,hv t,heq]
          change (Noba2021.reserve N (u ε+ε) (Noba2021.barrier N b (u ε+ε)) t.toNNReal ω-
            Noba2021.reserve N (u ε) (Noba2021.barrier N b (u ε)) t.toNNReal ω)/ε=0
          rw [(hc t.toNNReal).2 hhh,sub_self,zero_div]
        simp only [R,if_neg H,hh,le_rfl]
  have hcont := Mata2024.Bridges.baseLevyInteriorPassageContinuity M hM b x hx
  have H (z : Ω×ℝ) (hz : ContinuousAt (fun y => U y z.1) x ∧
        ContinuousAt (fun y => D y z.1) x) :
      ContinuousAt (fun ε => τ₁ ε z) 0 ∧ ContinuousAt (fun ε => τ₂ ε z) 0 := by
    have huU : ContinuousAt (fun y => U y z.1) (u 0) := by rw [hu0]; first | exact hz.1 | exact hz.2
    have hvU : ContinuousAt (fun y => U y z.1) (v 0) := by rw [hv0]; first | exact hz.1 | exact hz.2
    have huD : ContinuousAt (fun y => D y z.1) (u 0) := by rw [hu0]; first | exact hz.1 | exact hz.2
    have hvD : ContinuousAt (fun y => D y z.1) (v 0) := by rw [hv0]; first | exact hz.1 | exact hz.2
    exact ⟨(hvU.comp hv).min (huD.comp hu),(huU.comp hu).min (hvD.comp hv)⟩
  have h₁ : ∀ᵐ z ∂μ,ContinuousAt (fun ε => τ₁ ε z) 0 :=
    (Measure.quasiMeasurePreserving_fst.ae hcont).mono (fun z hz => (H z hz).1)
  have h₂ : ∀ᵐ z ∂μ,ContinuousAt (fun ε => τ₂ ε z) 0 :=
    (Measure.quasiMeasurePreserving_fst.ae hcont).mono (fun z hz => (H z hz).2)
  have hAvoid := Mata2024.Bridges.exponentialClockAvoidsRandomTime P q hq T hmT
  have hA₁ : ∀ᵐ z ∂μ,e z≠τ₁ 0 z := by simpa only [τ₁,T,hu0,hv0] using hAvoid
  have hA₂ : ∀ᵐ z ∂μ,e z≠τ₂ 0 z := by simpa only [τ₂,T,hu0,hv0] using hAvoid
  have hR₀ := Mata2024.Bridges.clockSurvivalExpectationContinuous μ τ₂ e hmτ₂ hme 0 h₂ hA₂
  have hL₀ := Mata2024.Bridges.clockSurvivalExpectationContinuous μ τ₁ e hmτ₁ hme 0 h₁ hA₁
  have he : R 0=L 0 := by funext z; simp only [R,L,τ₁,τ₂,hu0,hv0]
  have hz : Tendsto (fun ε : ℝ => (∫ z,R ε z ∂μ)-(∫ z,L ε z ∂μ))
      (𝓝[>]0) (𝓝 0) := by
    have H := hR₀.tendsto.sub hL₀.tendsto
    change Tendsto (fun ε : ℝ => (∫ z,R ε z ∂μ)-(∫ z,L ε z ∂μ))
      (𝓝 0) (𝓝 ((∫ z,R 0 z ∂μ)-(∫ z,L 0 z ∂μ))) at H
    simpa only [he,sub_self] using H.mono_left nhdsWithin_le_nhds
  have hZ₀ : Tendsto (fun ε : ℝ => ∫ z,R ε z-L ε z ∂μ) (𝓝[>]0) (𝓝 0) := by
    apply hz.congr'
    apply Eventually.of_forall
    intro ε
    have hI (F : ℝ→Ω×ℝ→ℝ) (hF : Measurable (F ε))
        (h : ∀ z,F ε z=0 ∨ F ε z=1) : Integrable (F ε) μ :=
      Integrable.of_bound hF.aestronglyMeasurable 1 (ae_of_all _ (fun z => by rcases h z with hh|hh <;> simp [hh]))
    exact (integral_sub (hI R (hmR ε) (fun z => by unfold R; split <;> simp))
      (hI L (hmL ε) (fun z => by unfold L; split <;> simp))).symm
  refine ⟨hmm,hmm₀,hBound.mono (fun ε h => h.mono (fun z H =>
    ⟨H.1.trans H.2.2.2.2.1,H.2.2.2.2.2.trans H.2.1⟩)),?_⟩
  exact Mata2024.Bridges.finiteMassOrderedWidthGapEventually μ m d L R hmm
    (fun z => by rcases hmm₀ z with h|h <;> simp [h]) (fun ε _ =>
      ((hmZ (v ε)).sub (hmZ (u ε))).div_const ε)
    (fun ε _ => hmL ε) (fun ε _ => hmR ε) hBound hZ₀
