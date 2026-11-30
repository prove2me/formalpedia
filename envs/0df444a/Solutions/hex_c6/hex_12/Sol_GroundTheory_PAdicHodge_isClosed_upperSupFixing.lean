-- Prove2me | solution 1 for GroundTheory.PAdicHodge.isClosed_upperSupFixing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:29:51.060353+00:00
-- url     : https://prove2.me/submissions/ee5c8654-3b63-4775-a035-5b928fc5de21

import Mathlib
import Definitions.hex_db.hex_8c.Def_GroundTheory_LocalFields_ConductorTransport
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_12.hex_15.Def_GroundTheory_PAdicHodge_FieldOfNormsUpper

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.LocalField ValuativeRel IntermediateField
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (Ω : Type*) [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
  (L : IntermediateField K Ω)
variable {K Ω L}
variable [IsGalois K Ω]
namespace GroundTheory.PAdicHodge
theorem _root_.solution (hL : IsAPF K Ω L) (u : ℝ) :
    IsClosed (upperSupFixing K Ω L u : Set Gal(Ω/K)) :=
  Subgroup.isClosed_of_isOpen _ (hL u)
end GroundTheory.PAdicHodge
