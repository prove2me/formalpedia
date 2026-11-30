-- Prove2me | solution 1 for CJ.extS_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T18:40:51.09401+00:00
-- url     : https://prove2.me/submissions/ea055b6b-762d-4e1d-98a9-7b568022f73a

import Mathlib
import Definitions.hex_0d.hex_df.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefJump
import Definitions.hex_1d.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_CoordBaseChange
import Definitions.hex_db.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_FinrankIInfKerEquiv
import Definitions.hex_9b.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefJumpProof
import Theorems.hex_b9.hex_17.Thm_CJ_mem_extS
import Theorems.hex_ce.hex_7e.Thm_PI_CoefExt_coord_baseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open CJ
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : Type} [AddCommGroup W] [Module K W]
namespace CJ
theorem _root_.solution {U : Type} [AddCommGroup U] [Module K U] (N : U →ₗ[K] W) :
    extS L (LinearMap.range N) = LinearMap.range (N.baseChange L) := by
  classical
  let b := Module.Basis.ofVectorSpace K L
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul l s =>
      obtain ⟨u, hu⟩ := s.2
      exact ⟨l ⊗ₜ u, by simp [LinearMap.baseChange_tmul, hu]⟩
    | add y z hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  · rintro _ ⟨y, rfl⟩
    rw [mem_extS b]
    intro i
    rw [PI.CoefExt.coord_baseChange, Finsupp.mapRange_apply]
    exact LinearMap.mem_range_self _ _
end CJ
