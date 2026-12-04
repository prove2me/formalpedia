-- Prove2me | solution 1 for GroundTheory.PAdicHodge.FieldOfNorms.mul_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:26:57.663737+00:00
-- url     : https://prove2.me/submissions/b0121676-b2e9-4713-bbf5-63c5303e09c4

import Mathlib
import Definitions.hex_1e.hex_27.Def_GroundTheory_PAdicHodge_FieldOfNormsDef
import Definitions.hex_52.hex_92.Def_GroundTheory_PAdicHodge_FieldOfNorms
import Theorems.hex_cc.hex_d8.Thm_GroundTheory_PAdicHodge_FieldOfNorms_equivFam_val
import Theorems.hex_cb.hex_b4.Thm_GroundTheory_PAdicHodge_APFData_isTowerFor
import Theorems.hex_a0.hex_56.Thm_GroundTheory_PAdicHodge_NormTower_Fam_mul_val
import Theorems.hex_cb.hex_b8.Thm_GroundTheory_PAdicHodge_relNorm_mul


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
namespace GroundTheory.PAdicHodge.FieldOfNorms
theorem _root_.solution (x y : FieldOfNorms K Ω L) (E : FinSub K Ω L) : (x * y).1 E = x.1 E * y.1 E := by
  obtain ⟨n, hn⟩ := (isTowerFor (L := L)).exists_le E
  have hx : ∀ z : FieldOfNorms K Ω L, z.1 E = relNorm hn ((equivFam K Ω L z).1 n) := fun z ↦ by
    rw [equivFam_val]; exact (z.2.2 E _ hn).symm
  rw [hx, hx x, hx y, equivFam_mul, NormTower.Fam.mul_val]
  exact relNorm_mul hn ((equivFam K Ω L x).2 n).1 ((equivFam K Ω L y).2 n).1
end GroundTheory.PAdicHodge.FieldOfNorms
