-- Prove2me | solution 1 for GlobalTheory.ConjLoss.logWeight_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:11:18.159368+00:00
-- url     : https://prove2.me/submissions/4a2dcdd0-3262-4ad2-85fa-0f48d1117a94

import Mathlib
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_c7.hex_57.Def_Formalism_QuotientMetricDivisors_SixthReductionExplicit
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e0.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OneLeLetterBlockLength
import Definitions.hex_12.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumPadicLogLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField Classical
noncomputable section
open GlobalTheory GlobalTheory.ConjLoss
namespace GlobalTheory.ConjLoss
theorem _root_.solution {D : D7} (w : D.what₂.places.Pl) : 0 ≤ SizeData₂.lwP w :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
end GlobalTheory.ConjLoss
