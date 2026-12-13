-- Prove2me | solution 1 for KLP2012.Bridges.infiniteOriginDerivativeAllDiscounts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:45:34.578344+00:00
-- url     : https://prove2.me/submissions/6103e9c4-db6a-487b-9f13-694a8c816b6b

import Theorems.hex_bc.hex_1c.Thm_RefractedLevy2010_scalePair
import Theorems.hex_64.hex_c2.Thm_RefractedLevy2010_Bridges_scaleOriginExactWithoutStanding
import Theorems.hex_74.hex_5e.Thm_KLP2012_Bridges_zeroDiscountDerivativeReadback
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_08.hex_93.Thm_AvramDividend_Classical_scale_derivZeroPlus_top_of_bv_infinite_negative_activity
import Theorems.hex_40.hex_fd.Thm_AvramDividend_Classical_deriv_tendsto_atTop_of_derivZeroPlus_top
import Theorems.hex_fa.hex_c2.Thm_KLP2012_Bridges_pureJumpUnboundedOrigin
import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
  (X.σ = 0 → X.ν (Iio (0 : ℝ)) = ⊤ → Tendsto (deriv W) (𝓝[>] (0 : ℝ)) atTop) := by
  intro hσ hInf
  by_cases hBV : X.BoundedVariation
  · have hd : 0<X.drift := lt_of_not_ge (fun h=>hX.1 ⟨hBV,Or.inl h⟩)
    have hBv (s : ℝ) (hs : 0<s) (V : ℝ → ℝ) (hV : IsScaleFunction X s V) :
        Tendsto (deriv V) (𝓝[>] (0:ℝ)) atTop :=
      deriv_tendsto_atTop_of_derivZeroPlus_top V
        (scale_derivZeroPlus_top_of_bv_infinite_negative_activity X hX s hs V hV hBV (by simp [hInf]))
    rcases eq_or_lt_of_le hq with rfl|hpos
    · have hδ : RefractedLevy2010.Standing X (X.drift/2) := ⟨by linarith,fun _=>by linarith⟩
      obtain ⟨V,_,_,_,hV,_,_,_,_⟩ := RefractedLevy2010.scalePair X (X.drift/2) hδ 1 zero_le_one
      have HH := KLP2012.Bridges.zeroDiscountDerivativeReadback X hX W V hW hV
      have hBnd : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ),deriv V x-deriv W x<V 0*W 0+1 :=
        HH.eventually (Iio_mem_nhds (lt_add_one _))
      refine tendsto_atTop.2 fun B=>?_ 
      filter_upwards [hBnd,(hBv 1 one_pos V hV).eventually_ge_atTop (B+V 0*W 0+1)] with x hx hx'
      linarith
    · exact hBv q hpos W hW
  · exact KLP2012.Bridges.pureJumpUnboundedOrigin X q hq W hW hσ hBV
