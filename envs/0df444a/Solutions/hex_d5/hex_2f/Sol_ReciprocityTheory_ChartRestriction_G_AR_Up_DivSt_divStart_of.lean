-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.DivSt.divStart_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:30:13.995847+00:00
-- url     : https://prove2.me/submissions/5836daaf-4207-44f9-84d1-470c928d41de

import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_ba.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasStatement
import Definitions.hex_c0.hex_82.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_JetsPf
import Definitions.hex_46.hex_a2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CoefficientConvolutionOfSubCoefficients
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_57.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DivStartPf
import Theorems.hex_46.hex_8d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_DivSt_sec_sub
import Theorems.hex_97.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_DivSt_sec_lead
import Theorems.hex_34.hex_37.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_DivSt_nfac_nonneg__30ef8672819a
import Theorems.hex_81.hex_c7.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_DivSt_lead_le
import Theorems.hex_1e.hex_6a.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_DivSt_pnorm_sub_le__9a0fedfcc007
import Theorems.hex_53.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_DivSt_key_real
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.DivSt
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory
open scoped ENNReal
open DivSt
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.DivSt
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E]
    (hFM : FundSetMeasStatement (E := E)) : DivStartStatement (E := E) := by
  intro r X Xa Fl hPD hFin δ t ht x0 ho FF hFF f hf hint cc
  have hsB : ∀ q, X.IsBddSec Xa.L (Fl.s q) := fun q => (Fl.s_van q).1.1
  have hwB : X.IsBddSec Xa.L Fl.w0 := Fl.weightForm_vanishes.1.1
  have hfB : X.IsBddSec (Xa.Fp + Xa.T • Xa.L) f := hf.1
  choose Cs hCs using fun q => (hsB q).2
  obtain ⟨Cw, hCw⟩ := hwB.2
  choose Ct' hCt' using fun k => (ht k).2
  obtain ⟨Cf, hCf⟩ := hfB.2
  set A0 : ℝ := (∑ q, |Cs q|) + |Cw| with hA0
  set Ct : ℝ := ∑ k, |Ct' k| with hCtdef
  have hA0n : 0 ≤ A0 := by positivity
  have hCtn : 0 ≤ Ct := by positivity
  have hsA0 : ∀ x ∈ X.dom, ∀ q, X.pnorm Xa.L (Fl.s q) x ≤ A0 := fun x hx q =>
    (hCs q x hx).trans ((le_abs_self _).trans (le_add_of_le_of_nonneg
      (Finset.single_le_sum (f := fun q => |Cs q|) (fun _ _ => abs_nonneg _) (Finset.mem_univ q)) (abs_nonneg _)))
  have hwA0 : ∀ x ∈ X.dom, X.pnorm Xa.L Fl.w0 x ≤ A0 := fun x hx =>
    (hCw x hx).trans ((le_abs_self _).trans (le_add_of_nonneg_left (by positivity)))
  have htC : ∀ x ∈ X.dom, ∀ k, X.pnorm Xa.Fp (t k) x ≤ Ct := fun x hx k =>
    (hCt' k x hx).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun k => |Ct' k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)))
  set C1 : ℝ := ∑ α ∈ ReciprocityTheory.ChartRestriction.G.AR.multiLt (nd X) (Xa.T - nd X), ∑ k, ‖cc α k‖ with hC1
  have hC1n : 0 ≤ C1 := by positivity
  have hsec := sec_lead X Fl t (fun k => (ht k).1) (fun q => (hsB q).1) hwB.1 (Xa.T - nd X) (Nat.sub_le _ _) cc
  refine ⟨⟨sec_sub X hfB.1 hsec, Cf + C1 * Ct * A0 ^ Xa.T, fun x hx => ?_⟩, ?_⟩
  · exact (pnorm_sub_le' X _ _ _ x).trans (add_le_add (hCf x hx)
      (lead_le X Fl t _ (Nat.sub_le _ _) cc hx hA0n hCtn (hsA0 x hx) (hwA0 x hx) (htC x hx)))

  obtain ⟨Ks, hKs⟩ := Fl.s_le_w
  obtain ⟨Kw, hKw⟩ := Fl.denom_le_family
  set K : ℝ := |Ks| + |Kw| with hKdef
  have hK : 0 ≤ K := by positivity
  have hT : 0 < Xa.T := lt_of_lt_of_le (Nat.mul_pos (by norm_num) (pow_pos (by have := Xa.n_ge; omega) 2)) Xa.T_ge
  set B : ℝ := 2 * (C1 * Ct) ^ 2 * K ^ Xa.T with hBdef
  have hB : 0 ≤ B := by positivity
  have hpt : ∀ z ∈ FF, ENNReal.ofReal (X.pnorm (Xa.Fp + Xa.T • Xa.L)
        (fun x => f x - leadM X Fl.s Fl.w0 t Xa.T (Xa.T - nd X) cc x) (cpt X x0 z) ^ 2 *
        (∑ k, X.pnorm Xa.L (Xa.w k) (cpt X x0 z) ^ 2) ^ (-(Xa.T : ℝ))) ≤
      2 * ENNReal.ofReal (X.pnorm (Xa.Fp + Xa.T • Xa.L) f (cpt X x0 z) ^ 2 *
        (∑ k, X.pnorm Xa.L (Xa.w k) (cpt X x0 z) ^ 2) ^ (-(Xa.T : ℝ))) + ENNReal.ofReal B := by
    intro z hz
    have hx : cpt X x0 z ∈ X.dom := (hFF.2.1 hz)
    set x := cpt X x0 z with hxdef
    clear_value x
    set W := ∑ k, X.pnorm Xa.L (Xa.w k) x ^ 2 with hWdef
    have hW : 0 ≤ W := by positivity
    set e := W ^ (-(Xa.T : ℝ)) with hedef
    have he : 0 ≤ e := Real.rpow_nonneg hW _
    have hWe : W ^ Xa.T * e ≤ 1 := by
      rcases eq_or_lt_of_le hW with h0 | h0
      · rw [hedef, ← h0, Real.zero_rpow (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hT.ne')), mul_zero]
        norm_num
      · rw [hedef, Real.rpow_neg hW, Real.rpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ h0.ne')]
    set A := Real.sqrt K * Real.sqrt W with hAdef
    have hA : 0 ≤ A := by positivity
    have hsA : ∀ q, X.pnorm Xa.L (Fl.s q) x ≤ A := by
      intro q
      have h1 : X.pnorm Xa.L (Fl.s q) x ^ 2 ≤ K * W := by
        calc X.pnorm Xa.L (Fl.s q) x ^ 2 ≤ ∑ q', X.pnorm Xa.L (Fl.s q') x ^ 2 :=
              Finset.single_le_sum (f := fun q' => X.pnorm Xa.L (Fl.s q') x ^ 2) (fun _ _ => sq_nonneg _)
                (Finset.mem_univ q)
          _ ≤ Ks * W := hKs x hx
          _ ≤ K * W := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))) hW
      rw [hAdef, ← Real.sqrt_mul hK]
      exact Real.le_sqrt_of_sq_le h1
    have hwA : X.pnorm Xa.L Fl.w0 x ≤ A := by
      have h1 : X.pnorm Xa.L Fl.w0 x ^ 2 ≤ K * W :=
        (hKw x hx).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))) hW)
      rw [hAdef, ← Real.sqrt_mul hK]
      exact Real.le_sqrt_of_sq_le h1
    have hl := lead_le X Fl t (Xa.T - nd X) (Nat.sub_le Xa.T (nd X)) cc hx hA hCtn hsA hwA (htC x hx)
    have hpf := DivSt.pnorm_sub_le' X (Xa.Fp + Xa.T • Xa.L) f (leadM X Fl.s Fl.w0 t Xa.T (Xa.T - nd X) cc) x
    set pf := X.pnorm (Xa.Fp + Xa.T • Xa.L) f x
    set pl := X.pnorm (Xa.Fp + Xa.T • Xa.L) (leadM X Fl.s Fl.w0 t Xa.T (Xa.T - nd X) cc) x
    set pd := X.pnorm (Xa.Fp + Xa.T • Xa.L) (fun x => f x - leadM X Fl.s Fl.w0 t Xa.T (Xa.T - nd X) cc x) x
    have hpd0 : 0 ≤ pd := mul_nonneg (norm_nonneg _) (nfac_nonneg' X _ _)
    have hpf0 : 0 ≤ pf := mul_nonneg (norm_nonneg _) (nfac_nonneg' X _ _)
    have hpl0 : 0 ≤ pl := mul_nonneg (norm_nonneg _) (nfac_nonneg' X _ _)
    clear_value pd pf pl
    have hreal : pd ^ 2 * e ≤ 2 * (pf ^ 2 * e) + B := by
      have := key_real hpd0 hpl0 he hK hW hAdef hpf hl hWe
      rw [hBdef]
      calc pd ^ 2 * e ≤ _ := this
        _ = _ := by ring
    calc ENNReal.ofReal (pd ^ 2 * e) ≤ ENNReal.ofReal (2 * (pf ^ 2 * e) + B) := ENNReal.ofReal_le_ofReal hreal
      _ ≤ ENNReal.ofReal (2 * (pf ^ 2 * e)) + ENNReal.ofReal B := ENNReal.ofReal_add_le
      _ = 2 * ENNReal.ofReal (pf ^ 2 * e) + ENNReal.ofReal B := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have hmeas : MeasurableSet FF := hFF.1
  have hfin := hFM r X x0 FF ho hFF hFin
  calc ∫⁻ z in FF, _ ∂muF X x0 ≤ ∫⁻ z in FF, (2 * ENNReal.ofReal (X.pnorm (Xa.Fp + Xa.T • Xa.L) f (cpt X x0 z) ^ 2 *
        (∑ k, X.pnorm Xa.L (Xa.w k) (cpt X x0 z) ^ 2) ^ (-(Xa.T : ℝ))) + ENNReal.ofReal B) ∂muF X x0 :=
        setLIntegral_mono' hmeas hpt
    _ = 2 * ∫⁻ z in FF, ENNReal.ofReal (X.pnorm (Xa.Fp + Xa.T • Xa.L) f (cpt X x0 z) ^ 2 *
        (∑ k, X.pnorm Xa.L (Xa.w k) (cpt X x0 z) ^ 2) ^ (-(Xa.T : ℝ))) ∂muF X x0 +
          ENNReal.ofReal B * muF X x0 FF := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by norm_num), setLIntegral_const]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) hint, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin⟩
end ReciprocityTheory.ChartRestriction.G.AR.Up.DivSt
