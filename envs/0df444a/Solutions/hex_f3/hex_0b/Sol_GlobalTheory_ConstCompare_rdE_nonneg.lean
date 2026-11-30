-- Prove2me | solution 1 for GlobalTheory.ConstCompare.rdE_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:09:02.166255+00:00
-- url     : https://prove2.me/submissions/980e28c5-42d2-49d9-83c3-786adaf72ff1

import Mathlib
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DimensionConstantBounds
import Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstCompare
open Formalism.BasicNotions Formalism.MainNotions NumberField
open GlobalTheory.IndefiniteRowSideFullHecke
variable {D : D7}
namespace GlobalTheory.ConstCompare
theorem _root_.solution (D : D7) : 0 ≤ D.host.rdE := by
  unfold Host.rdE; positivity
end GlobalTheory.ConstCompare
