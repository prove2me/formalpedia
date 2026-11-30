-- Prove2me | solution 1 for CJ.comm_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:04:18.372453+00:00
-- url     : https://prove2.me/submissions/bda0be85-9057-4a9e-b196-fa01e8659efc

import Mathlib
import Definitions.hex_0d.hex_df.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefJump
import Definitions.hex_1d.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_CoordBaseChange
import Definitions.hex_db.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_FinrankIInfKerEquiv
import Definitions.hex_9b.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefJumpProof
import Theorems.hex_b6.hex_13.Thm_PI_CoefExt_coefEquiv_comm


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
open Formalism.WeaklyAdmissibleFiltrations
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {LL LL' : Type} [Field LL] [Field LL'] [Algebra Qp LL] [Algebra Qp LL']
    [Algebra LL LL'] [IsScalarTower Qp LL LL'] {k : ℕ}
namespace CJ
theorem _root_.solution (A : Matrix (Fin k) (Fin k) LL) (β : BdR →ₗ[Qp] BdR) (x : LL' ⊗[LL] ((Fin k → LL) ⊗[Qp] BdR)) :
    EE (Qp := Qp) (LL' := LL') BdR ((PI.CoefExt.actT A β - LinearMap.id).baseChange LL' x)
      = (PI.CoefExt.actT (A.map (algebraMap LL LL')) β - LinearMap.id :
        (Fin k → LL') ⊗[Qp] BdR →ₗ[LL'] (Fin k → LL') ⊗[Qp] BdR) (EE BdR x) := by
  rw [LinearMap.baseChange_sub, LinearMap.baseChange_id, LinearMap.sub_apply, map_sub, LinearMap.sub_apply,
    LinearMap.id_apply, LinearMap.id_apply]
  congr 1
  exact PI.CoefExt.coefEquiv_comm A β x
end CJ
