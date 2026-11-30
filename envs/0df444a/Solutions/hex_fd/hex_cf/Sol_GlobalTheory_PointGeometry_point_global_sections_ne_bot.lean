-- Prove2me | solution 1 for GlobalTheory.PointGeometry.point_global_sections_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:24:28.448655+00:00
-- url     : https://prove2.me/submissions/3f639bf9-408d-47b6-bb49-d7b1e62609fc

import Mathlib
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_ab.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PointGlobalSectionsNeBot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain
open scoped NNReal
open GlobalTheory GlobalTheory.PointGeometry
variable (F : Type) [Field F] [NumberField F]
variable {F}
variable [StarRing F]
variable (F)
namespace GlobalTheory.PointGeometry
theorem _root_.solution (Y : (pointGeo F).Var) : (pointGeo F).H0 Y 0 ≠ ⊥ :=
  (top_ne_bot : (⊤ : Submodule F F) ≠ ⊥)
end GlobalTheory.PointGeometry
