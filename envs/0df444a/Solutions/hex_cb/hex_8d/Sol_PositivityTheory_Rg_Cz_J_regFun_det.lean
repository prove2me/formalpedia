-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.J.regFun_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:45:54.037236+00:00
-- url     : https://prove2.me/submissions/fd425328-cb7b-45e3-8f1d-a9123ef6935d

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_a5.hex_46.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_ProductIdentities
import Definitions.hex_0e.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_DeterminantDerivative_BigRep
import Theorems.hex_e0.hex_41.Thm_P2M_PositivityTheory_Rg_Cz_J_regFun_prod__f770d783208b
import Theorems.hex_55.hex_0f.Thm_P2M_PositivityTheory_Rg_Cz_J_regFun_sum__8c7bba005662
import Theorems.hex_38.hex_b0.Thm_P2M_PositivityTheory_Rg_Cz_J_regFun_cmul__37ee38758c41
import Theorems.hex_89.hex_59.Thm_PositivityTheory_Rg_Cz_J_regFun_entry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.J
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace PositivityTheory.Rg.Cz.J
theorem _root_.solution (τ : E →+* ℂ) : (fun y : GL (Fin a) (Cinf E) => coord τ y.val.det) ∈ regFun E a := by
  have e : (fun y : GL (Fin a) (Cinf E) => coord τ y.val.det) =
      fun y => ∑ σ : Equiv.Perm (Fin a), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, coord τ (y.val (σ i) i) := by
    funext y; rw [RingHom.map_det, Matrix.det_apply']; rfl
  rw [e]
  exact regFun_sum' _ _ fun σ _ => regFun_cmul' _ (regFun_prod' _ _ fun i _ => regFun_entry τ (σ i) i)
end PositivityTheory.Rg.Cz.J
