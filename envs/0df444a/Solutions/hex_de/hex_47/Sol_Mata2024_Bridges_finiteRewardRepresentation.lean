-- Prove2me | solution 1 for Mata2024.Bridges.finiteRewardRepresentation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:12:09.823543+00:00
-- url     : https://prove2.me/submissions/5b2dcced-2db2-4c2f-abc6-082342126cd5

import Theorems.hex_4d.hex_38.Thm_Mata2024_Bridges_admissibleFiniteCashFromUnitMoment
import Theorems.hex_23.hex_df.Thm_Mata2024_Bridges_finiteExtremaFromUnitMoment
import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_86.hex_2b.Thm_Noba2021_Bridges_realReserveMeasurableCadlagVersion
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ) (M : Model P F)
    (hM : Integrable (M.X 1) P) (q x K : ℝ) (hq : 0 ≤ q) (hK : 0 ≤ K)
    (π : Policy Ω) (hπ : Admissible M q x π) (T : ℝ≥0)
    (w : ℝ → ℝ) (hw : ContinuousOn w (Ici 0))
    (hW : ∀ u ≥ 0, ∀ v ≥ 0, |w u-w v| ≤ K*|u-v|) :
    let A (t : ℝ) (ω : Ω) := Real.exp (-q*t)*w (reserve M x π t.toNNReal ω)
    let Wp := ∫⁻ ω, ∫⁻ t in Icc (0:ℝ) (T:ℝ), ENNReal.ofReal (A t ω) ∂volume ∂P
    let Wn := ∫⁻ ω, ∫⁻ t in Icc (0:ℝ) (T:ℝ), ENNReal.ofReal (-A t ω) ∂volume ∂P
    let E (t : ℝ) := Real.exp (-q*t)*(∫ ω, w (reserve M x π t.toNNReal ω) ∂P)
    IntervalIntegrable E volume 0 (T:ℝ) ∧ Wp < ⊤ ∧ Wn < ⊤ ∧
      (Wp : EReal) - (Wn : EReal) = (((∫ t in (0:ℝ)..(T:ℝ), E t) : ℝ) : EReal) := by
  dsimp only
  let N : Noba2021.Model P F := ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  let μ := volume.restrict (Icc (0:ℝ) (T:ℝ))
  haveI : IsFiniteMeasure μ := ⟨by dsimp [μ]; rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨Y,hY,hpath⟩ := Noba2021.Bridges.realReserveMeasurableCadlagVersion N π hπ.1 x
  let A (p : Ω×ℝ) := Real.exp (-q*p.2)*w (max 0 (Y p))
  have hf : Continuous (fun z : ℝ => w (max 0 z)) :=
    hw.comp_continuous (continuous_const.max continuous_id) (fun x => le_max_left 0 x)
  have hm : Measurable A := ((Real.continuous_exp.measurable.comp
    (measurable_const.mul measurable_snd))).mul (hf.measurable.comp hY)
  have hI := Mata2024.Bridges.admissibleFiniteCashFromUnitMoment N hM q x hq π hπ T
  let Xmax (ω : Ω) := LevyExtrema.SBA.runSup (fun t => |M.X t ω|) T
  have hXI : Integrable Xmax P :=
    Mata2024.Bridges.finiteExtremaFromUnitMoment P F N hM T
  let C (ω : Ω) := |w 0| + K*(|x|+Xmax ω+π.L T ω+π.R T ω)
  have hC : Integrable C P := by
    exact (integrable_const _).add (((((integrable_const _).add hXI).add hI.1).add hI.2.1).const_mul K)
  have hAe : ∀ᵐ ω ∂P, ∀ t ≥ 0, A (ω,t) =
      Real.exp (-q*t)*w (reserve M x π t.toNNReal ω) := by
    filter_upwards [hpath,hπ.2.1] with ω ho hnon
    intro t ht
    dsimp [A]
    rw [ho.1 t ht]
    change Real.exp (-q*t)*w (max 0 (reserve M x π t.toNNReal ω)) = _
    rw [max_eq_right (hnon _)]
  have hInt : Integrable A (P.prod μ) := by
    refine (hC.comp_fst μ).mono' hm.aestronglyMeasurable ?_
    -- Use a measurable version of the envelope on the product, since its integrability is a.e.
    have hcAe : ∀ᵐ p ∂(P.prod μ), ‖A p‖ ≤ C p.1 := by
      let C₀ := hC.aemeasurable.mk C
      have hC₀ : Measurable C₀ := hC.aemeasurable.measurable_mk
      have hCe : ∀ᵐ ω ∂P, C ω = C₀ ω := hC.aemeasurable.ae_eq_mk
      have hm0 : MeasurableSet {p : Ω×ℝ | ‖A p‖ ≤ C₀ p.1} :=
        measurableSet_le hm.norm (hC₀.comp measurable_fst)
      have hh : ∀ᵐ p ∂(P.prod μ), ‖A p‖ ≤ C₀ p.1 := by
        apply (Measure.ae_prod_iff_ae_ae hm0).mpr
        filter_upwards [hAe,hπ.2.1,hπ.1.2.2,M.levy.cadlag_ae,hCe] with ω hA' hNon hπ' hCad hEq
        obtain ⟨B,hB,hv⟩ := Noba2021.Bridges.cadlagCompactBound (fun t => M.X t ω) hCad T
        have hBd : BddAbove ((fun t => |M.X t ω|) '' Icc 0 T) :=
          ⟨B,by rintro z ⟨t,ht,he⟩; rw [← he]; exact hv t ht.2⟩
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have htT : t.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr ht.2
        have hX : |M.X t.toNNReal ω| ≤ Xmax ω :=
          le_csSup hBd ⟨t.toNNReal,⟨bot_le,htT⟩,rfl⟩
        have hL : 0 ≤ π.L t.toNNReal ω := hπ'.2.2.1.trans (hπ'.1 bot_le)
        have hR : 0 ≤ π.R t.toNNReal ω := hπ'.2.2.2.1.trans (hπ'.2.1 bot_le)
        have hRes : |reserve M x π t.toNNReal ω| ≤
            |x|+Xmax ω+π.L T ω+π.R T ω := by
          unfold reserve
          calc
            _ ≤ |x+M.X t.toNNReal ω-π.L t.toNNReal ω|+|π.R t.toNNReal ω| := abs_add_le _ _
            _ ≤ (|x+M.X t.toNNReal ω|+|π.L t.toNNReal ω|)+|π.R t.toNNReal ω| :=
              add_le_add_left (abs_sub _ _) _
            _ ≤ _ := by
              rw [abs_of_nonneg hL,abs_of_nonneg hR]
              linarith [abs_add_le x (M.X t.toNNReal ω),hπ'.1 htT,hπ'.2.1 htT]
        have hPay := hW _ (hNon t.toNNReal) 0 le_rfl
        simp only [sub_zero] at hPay
        have hPay' : |w (reserve M x π t.toNNReal ω)| ≤ C ω := by
          calc
            _ ≤ |w (reserve M x π t.toNNReal ω)-w 0|+|w 0| := by
              simpa [sub_add_cancel] using abs_add_le (w (reserve M x π t.toNNReal ω)-w 0) (w 0)
            _ ≤ _ := by dsimp [C]; linarith [hPay,mul_le_mul_of_nonneg_left hRes hK]
        have hExp : Real.exp (-q*t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) ht.1)
        rw [← hEq,Real.norm_eq_abs,hA' t ht.1,abs_mul,abs_of_nonneg (Real.exp_nonneg _)]
        exact (mul_le_of_le_one_left (abs_nonneg _) hExp).trans hPay'
      have hCProd := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := μ)).ae_eq_comp hCe
      filter_upwards [hh,hCProd] with p hp hq'
      exact hp.trans_eq hq'.symm
    exact hcAe
  have hRp (s : ℝ) (hs : 0 ≤ s) :
      (∫ ω, A (ω,s) ∂P) = Real.exp (-q*s)*(∫ ω, w (reserve M x π s.toNNReal ω) ∂P) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (hAe.mono (fun ω h => h s hs))
  have htI : Integrable (fun t : ℝ => ∫ ω, A (ω,t) ∂P) μ := hInt.integral_prod_right
  have htEq : (fun t : ℝ => ∫ ω, A (ω,t) ∂P) =ᵐ[μ]
      (fun t : ℝ => Real.exp (-q*t)*(∫ ω, w (reserve M x π t.toNNReal ω) ∂P)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hRp t ht.1
  let I := ∫ p, A p ∂(P.prod μ)
  have hiEq : (∫ t in (0:ℝ)..(T:ℝ), Real.exp (-q*t) *
      (∫ ω, w (reserve M x π t.toNNReal ω) ∂P)) = I := by
    rw [intervalIntegral.integral_of_le T.coe_nonneg,restrict_Ioc_eq_restrict_Icc]
    rw [← integral_congr_ae htEq]
    exact (integral_prod_symm _ hInt).symm
  have he (σ : ℝ) :
      (∫⁻ ω, ∫⁻ t in Icc (0:ℝ) (T:ℝ), ENNReal.ofReal
        (σ*(Real.exp (-q*t)*w (reserve M x π t.toNNReal ω))) ∂volume ∂P) =
      ∫⁻ p, ENNReal.ofReal (σ*A p) ∂(P.prod μ) := by
    rw [lintegral_prod (fun p => ENNReal.ofReal (σ*A p))
      (ENNReal.measurable_ofReal.comp (measurable_const.mul hm)).aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [hAe] with ω ho
    apply setLIntegral_congr_fun measurableSet_Icc
    intro t ht
    change ENNReal.ofReal (σ*(Real.exp (-q*t)*w (reserve M x π t.toNNReal ω))) =
      ENNReal.ofReal (σ*A (ω,t))
    rw [ho t ht.1]
  have hpos := he 1
  have hneg := he (-1)
  simp only [one_mul,neg_one_mul] at hpos hneg
  have hmfin : (∫⁻ p, ENNReal.ofReal (-A p) ∂(P.prod μ)) ≠ ⊤ := hInt.neg.lintegral_lt_top.ne
  refine ⟨?_,?_,?_,?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg]
    rw [IntegrableOn,restrict_Ioc_eq_restrict_Icc]
    exact htI.congr htEq
  · rw [hpos]
    exact hInt.lintegral_lt_top
  · rw [hneg]
    exact hmfin.lt_top
  · rw [hpos,hneg,hiEq]
    dsimp only [I]
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hInt,EReal.coe_sub,
      EReal.coe_ennreal_toReal hInt.lintegral_lt_top.ne,EReal.coe_ennreal_toReal hmfin]
