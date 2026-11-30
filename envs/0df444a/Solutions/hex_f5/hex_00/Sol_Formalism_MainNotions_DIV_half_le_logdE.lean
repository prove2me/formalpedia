-- Prove2me | solution 1 for Formalism.MainNotions.DIV.half_le_logdE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:06:07.821934+00:00
-- url     : https://prove2.me/submissions/f435c5b0-d410-4efe-9a24-0a1b3fbaa0b1

import Mathlib
import Definitions.hex_d5.hex_36.Def_Formalism_SharpRestriction_Divisibility_FlipOneTwo
import Definitions.hex_49.hex_9b.Def_Formalism_DegreeFormula_PointDegree_FlagDeg
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_fa.hex_c2.Def_Formalism_SharpRestriction_Divisibility_IntegralModelsLocalData
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_81.hex_71.Def_Formalism_GelfandTransference_HadamardGelfand_Transference
import Definitions.hex_28.hex_80.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_LogDiscriminantLeSquareSizeFamily
import Theorems.hex_fd.hex_dc.Thm_Formalism_MainNotions_DIV_one_le_absDiscr
import Theorems.hex_6a.hex_1a.Thm_Formalism_MainNotions_DIV_two_le_rdE
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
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
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions
namespace Formalism.MainNotions.DIV
theorem _root_.solution (D : D7) (hq : 2 ≤ D.host.q) (hd : 2 ≤ D.host.d) : 1 / 2 ≤ logdE D := by
  have h2 := two_le_rdE D hq hd
  have h1 := one_le_absDiscr D
  have hn : (1 : ℝ) ≤ (Module.finrank ℚ D.host.E : ℝ) := by
    have : 0 < Module.finrank ℚ D.host.E := Module.finrank_pos
    exact_mod_cast this
  have hle : D.host.rdE ≤ |((NumberField.discr D.host.E : ℤ) : ℝ)| := by
    unfold Host.rdE
    calc _ ≤ |((NumberField.discr D.host.E : ℤ) : ℝ)| ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by rw [div_le_one (by linarith)]; exact hn)
      _ = _ := Real.rpow_one _
  unfold logdE
  have h3 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (h2.trans hle)
  have h4 := Real.log_two_gt_d9
  linarith
end Formalism.MainNotions.DIV
