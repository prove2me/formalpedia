-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_continuous_archReindexBack_b0487755b57c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:42.893399+00:00
-- url     : https://prove2.me/submissions/32df58bc-9a4a-42af-81cb-ecc49a0b9f16

import Mathlib
import Definitions.hex_5a.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_Objects
import Definitions.hex_10.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_ReindexBasis
import Theorems.hex_00.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_continuous_reGL_88737358af81

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Heights₂.Heights.FiniteCovolume.Reindex
open NumberField GroundTheory.Automorphic Module Matrix Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsQuadraticExtension F E]
variable {W : Type*} [AddCommGroup W] [Module E W]
variable [NumberField E]
namespace GroundTheory.Heights₂.Heights.FiniteCovolume.Reindex
theorem _root_.solution (h : HermitianForm F E W) (v : Basis ι E W) (e : ι ≃ κ) :
    Continuous (archReindexBack h v e) :=
  Continuous.subtype_mk (continuous_pi fun w =>
    (continuous_reGL e.symm).comp ((continuous_apply w).comp continuous_subtype_val)) _
end GroundTheory.Heights₂.Heights.FiniteCovolume.Reindex
