-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.FC.h_expand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:43:46.595283+00:00
-- url     : https://prove2.me/submissions/ffed95a9-8ba4-4a96-888a-d4b7fb01376d

import Mathlib
import Definitions.hex_e6.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGF
import Definitions.hex_37.hex_be.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DensInert
import Definitions.hex_c6.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGFC
import Theorems.hex_90.hex_47.Thm_PI_UnitaryGroupMassFormula_CntFormula_FC_h_smul_right
import Theorems.hex_8e.hex_b4.Thm_PI_UnitaryGroupMassFormula_CntFormula_FC_h_sum_left
import Theorems.hex_20.hex_3c.Thm_PI_UnitaryGroupMassFormula_CntFormula_FC_h_sum_right
import Theorems.hex_7a.hex_2e.Thm_Formalism_L2_SG_CntLocal_h_sum_left
import Theorems.hex_7d.hex_ca.Thm_Formalism_L2_SG_CntLocal_h_sum_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open Formalism.MainNotions.S ValuativeRel
open Classical
open PI.UnitaryGroupMassFormula.CntFormula.FC
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E] {M : Loc.Model F E}
  {V : Type} [AddCommGroup V] [Module E V]
namespace PI.UnitaryGroupMassFormula.CntFormula.FC
theorem _root_.solution (H : Loc.HermSp M V) {n : ℕ} (b : Fin n → V) (c d : Fin n → E) :
    H.h (∑ k, c k • b k) (∑ l, d l • b l) = ∑ k, ∑ l, c k * M.L.cj (d l) * H.h (b k) (b l) := by
  rw [h_sum_left]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [H.h_smul_left, h_sum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h_smul_right]
  ring
end PI.UnitaryGroupMassFormula.CntFormula.FC
