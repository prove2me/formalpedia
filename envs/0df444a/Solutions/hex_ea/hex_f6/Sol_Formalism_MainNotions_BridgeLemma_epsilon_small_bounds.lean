-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.epsilon_small_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T06:06:34.044324+00:00
-- url     : https://prove2.me/submissions/3c4a26a8-ed3f-4f29-9211-e0135679e161

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
open Formalism.HermitianLatticeCounting.S7 (Ydat epsN)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {cε : ℝ} (hcε : 0 < cε) (hcε2 : cε ≤ 1 / 2) {n f : ℕ} (hn : 1 ≤ n) (hf : 1 ≤ f) :
    0 < epsN cε n f ∧ 2 * (n : ℝ) ^ 2 * epsN cε n f ≤ 1 := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hfR : (1 : ℝ) ≤ f := by exact_mod_cast hf
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hnR
  have hf0 : (0 : ℝ) < f := lt_of_lt_of_le one_pos hfR
  unfold epsN
  refine ⟨by positivity, ?_⟩
  rw [mul_div_assoc', div_le_one (by positivity)]
  calc 2 * (n : ℝ) ^ 2 * cε ≤ 2 * (n : ℝ) ^ 2 * (1 / 2) := by gcongr
    _ = (n : ℝ) ^ 2 * 1 := by ring
    _ ≤ (n : ℝ) ^ 8 * (f : ℝ) ^ 2 := by
        exact mul_le_mul (pow_le_pow_right₀ hnR (by norm_num)) (one_le_pow₀ hfR) zero_le_one (by positivity)
end Formalism.MainNotions.BridgeLemma
