-- Prove2me | solution 3 for GroundTheory.PAdicHodge.FieldOfNorms.equivFam_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:40:03.809603+00:00
-- url     : https://prove2.me/submissions/0b95681a-d3ce-4c70-8f96-fe86f8f24a36

import Mathlib
import Definitions.hex_1e.hex_27.Def_GroundTheory_PAdicHodge_FieldOfNormsDef
import Definitions.hex_52.hex_92.Def_GroundTheory_PAdicHodge_FieldOfNorms
import Theorems.hex_cb.hex_b4.Thm_GroundTheory_PAdicHodge_APFData_isTowerFor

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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.LocalField ValuativeRel Filter Topology IntermediateField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] [IsGalois K Ω]
  {L : IntermediateField K Ω} [IsGalois K L]
  [hsapf : Fact (IsStrictlyAPF K Ω L)] [hinf : Fact (¬ FiniteDimensional K L)]
open GroundTheory.PAdicHodge.FieldOfNorms
theorem solution (x : FieldOfNorms K Ω L) (n : ℕ) :
    (equivFam K Ω L x).1 n = x.1 (isTowerFor.finSub n) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold equivFam; try unfold isTowerFor.finSub; first | rfl | simp_all | ring | omega | grind | aesop)
