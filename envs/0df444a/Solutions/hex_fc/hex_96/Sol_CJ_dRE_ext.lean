-- Prove2me | solution 1 for CJ.dRE_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:45:48.150185+00:00
-- url     : https://prove2.me/submissions/32a711e5-dd3f-4079-9ff6-566459aed4fe

import Mathlib
import Definitions.hex_0d.hex_df.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefJump
import Definitions.hex_1d.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_CoordBaseChange
import Definitions.hex_db.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CoefficientBaseChange_FinrankIInfKerEquiv
import Definitions.hex_9b.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefJumpProof
import Theorems.hex_c2.hex_f2.Thm_CJ_extS_inf
import Theorems.hex_88.hex_00.Thm_CJ_extS_iInf
import Theorems.hex_10.hex_29.Thm_CJ_extS_ker
import Theorems.hex_ba.hex_9a.Thm_CJ_map_iInf_ker
import Theorems.hex_e0.hex_4a.Thm_CJ_map_inf_equiv
import Theorems.hex_b7.hex_42.Thm_CJ_comm_mul
import Theorems.hex_b1.hex_5b.Thm_CJ_dR_ext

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
theorem _root_.solution (M : G →* Matrix (Fin k) (Fin k) LL) (τ : K →ₐ[Qp] LL) :
    (extS LL' (DdRE PD (rep M) τ)).map ((EE (Qp := Qp) (LL := LL) (LL' := LL') (k := k) BdR :
        _ ≃ₗ[LL'] _) : _ →ₗ[LL'] _)
      = DdRE PD (rep (((IsScalarTower.toAlgHom Qp LL LL').mapMatrix :
          Matrix (Fin k) (Fin k) LL →ₐ[Qp] Matrix (Fin k) (Fin k) LL').toRingHom.toMonoidHom.comp M))
          ((IsScalarTower.toAlgHom Qp LL LL').comp τ) := by
  unfold DdRE
  rw [extS_inf, map_inf_equiv, dR_ext, extS_iInf]
  simp only [extS_ker]
  congr 1
  exact map_iInf_ker _ _ _ (fun c x => comm_mul _ (τ c) x)
end CJ
