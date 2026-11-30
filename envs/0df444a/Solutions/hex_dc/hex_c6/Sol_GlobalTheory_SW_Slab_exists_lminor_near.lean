-- Prove2me | solution 1 for GlobalTheory.SW.Slab.exists_lminor_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:23:20.470126+00:00
-- url     : https://prove2.me/submissions/41701fb1-e665-465c-aeea-d414be54e0b6

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_c3.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthonormalFlagTranslateHolds
import Definitions.hex_bd.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralTransportHermitianFrameChartMeasure
import Definitions.hex_b4.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MeasurePreservingMulLeft

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Slab
open Matrix Complex NumberField MeasureTheory
open scoped ComplexConjugate ComplexOrder Real Classical
namespace GlobalTheory.SW.Slab
namespace _root_.GlobalTheory.SW.Slab
theorem _root_.solution {r : ℕ} (S : Matrix (Fin r) (Fin r) ℂ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ G : Matrix (Fin r) (Fin r) ℂ, (∀ a b, ‖G a b - S a b‖ < δ) →
      ∀ i, ‖_root_.ReciprocityTheory.ChartRestriction.G.FD.lminor G i - _root_.ReciprocityTheory.ChartRestriction.G.FD.lminor S i‖ < 1 / 2 := by
  have hF : Continuous fun G : Fin r → Fin r → ℂ =>
      fun i : Fin (r + 1) => _root_.ReciprocityTheory.ChartRestriction.G.FD.lminor (Matrix.of G) i := by
    unfold _root_.ReciprocityTheory.ChartRestriction.G.FD.lminor; fun_prop
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.mp hF (fun a b => S a b) (1 / 2) (by norm_num)
  refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun G hG i => ?_⟩
  have hd : dist (fun a b => G a b) (fun a b => S a b) < δ := by
    rw [dist_pi_lt_iff hδ]
    intro a
    rw [dist_pi_lt_iff hδ]
    intro b
    rw [dist_eq_norm]
    exact (hG a b).trans_le (min_le_left _ _)
  have h2 := (dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)).mp (h _ hd) i
  rw [dist_eq_norm] at h2
  exact h2
end _root_.GlobalTheory.SW.Slab
end GlobalTheory.SW.Slab
