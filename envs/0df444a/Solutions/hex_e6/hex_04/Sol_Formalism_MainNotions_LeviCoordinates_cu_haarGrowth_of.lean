-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cu_haarGrowth_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:18:30.207271+00:00
-- url     : https://prove2.me/submissions/cf775f99-6df4-4e59-8dec-7d6fc2807e7f

import Definitions.hex_4b.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuCountOfPack
import Definitions.hex_fc.hex_48.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ProjectionStatementOfFinal
import Theorems.hex_0c.hex_7f.Thm_Formalism_MainNotions_BridgeLemma_CData_fdegAll_nonneg
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Set
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (X : CData) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A) (hL : cu.LocGrowth X) : cu.HaarGrowth X := by
  intro s hs hrate
  have he : Integrable X.e X.μf := hX.2.1.2.2.2.2.2.2.1
  have h1 : Integrable (fun g : X.I.Ginf => ∏ v, (‖coefOn (X.σ v) (X.w v) (X.w v) (g v)‖ *
      Real.exp (s * cartanDistance (X.I.ε v) (g v)))) (Measure.pi fun v => Formalism.REAL.muG (X.I.ε v)) :=
    Integrable.fintype_prod_dep (μ := fun v => Formalism.REAL.muG (X.I.ε v))
      (f := fun v g => ‖coefOn (X.σ v) (X.w v) (X.w v) g‖ * Real.exp (s * cartanDistance (X.I.ε v) g))
      (fun v => hL v s hs (hrate v))
  have h2 := (h1.const_mul (fdegAll X.I X.σ X.w)).mul_prod he.norm
  refine h2.congr (Filter.Eventually.of_forall fun g => ?_)
  show fdegAll X.I X.σ X.w * (∏ v, (‖coefOn (X.σ v) (X.w v) (X.w v) (g.1 v)‖ *
      Real.exp (s * cartanDistance (X.I.ε v) (g.1 v)))) * ‖X.e g.2‖ = ‖X.φ g‖ * cu_wt X s g
  unfold CData.φ phe phOf cu_wt
  rw [norm_mul, norm_mul, norm_star, norm_prod, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg X.fdegAll_nonneg,
    Finset.prod_mul_distrib, Finset.mul_sum, Real.exp_sum]
  ring
end Formalism.MainNotions.LeviCoordinates
