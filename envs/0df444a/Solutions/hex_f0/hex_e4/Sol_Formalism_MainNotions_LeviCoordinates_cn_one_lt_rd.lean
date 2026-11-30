-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cn_one_lt_rd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:22:43.117909+00:00
-- url     : https://prove2.me/submissions/fa98236c-63bc-4bc0-bd38-b9bb81d10722

import Definitions.hex_c0.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurablePsi
import Definitions.hex_3b.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnOneLtRd
import Theorems.hex_97.hex_c0.Thm_Formalism_MainNotions_BridgeLemma_one_le_autInst_f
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
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
open Formalism.HermitianLatticeCounting.S7 (dimN Vsph)
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (I : AutInst) : 1 < I.rd := by
  have hdeg : 1 < Module.finrank ℚ I.E := by
    have h1 : Module.finrank ℚ I.F * Module.finrank I.F I.E = Module.finrank ℚ I.E := Module.finrank_mul_finrank ℚ I.F I.E
    rw [I.cm.deg2] at h1
    have h2 : 1 ≤ Module.finrank ℚ I.F := Module.finrank_pos
    omega
  have h2 := NumberField.abs_discr_gt_two hdeg
  have h3 : (2 : ℝ) < |(discr I.E : ℝ)| := by exact_mod_cast h2
  unfold AutInst.rd
  have hf : (0 : ℝ) < (I.f : ℝ) := by exact_mod_cast one_le_autInst_f I
  exact Real.one_lt_rpow (by linarith) (by positivity)
end Formalism.MainNotions.LeviCoordinates
