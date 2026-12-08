-- Prove2me | solution 3 for Formalism.MainNotions.Ext.CutA.l0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:54:57.358989+00:00
-- url     : https://prove2.me/submissions/6a756df2-f5cd-4bd7-9a59-de0b2e9caefd

import Definitions.hex_28.hex_d8.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_LevelRestrictionOfGroupLawHolds
import Definitions.hex_16.hex_b8.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_BeConjOfNorm
import Definitions.hex_fb.hex_55.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SDiffGram
import Definitions.hex_a6.hex_26.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_BeConjNorm
import Definitions.hex_e8.hex_bf.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_BeConjOfNormHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext Formalism.MainNotions.Ext.CutA
open Formalism.MainNotions.GL3Theta Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3r7
theorem solution {p : ℕ} [Fact p.Prime] (g : G1 p) : PowerSeries.constantCoeff g.l = 0 := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold PowerSeries.constantCoeff; try unfold g.l; first | rfl | omega | ring | norm_num | simp_all | grind)
