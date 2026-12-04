-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ScalarFramePf.Xs_frameAct_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:04:27.851753+00:00
-- url     : https://prove2.me/submissions/770b39b9-910f-46ce-9d08-f8072cd1fe17

import Mathlib
import Definitions.hex_ca.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfF
import Definitions.hex_b8.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_ExistsNeZeroMem
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_cd.hex_5b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfG
import Theorems.hex_d7.hex_33.Thm_Formalism_L2_SG_Pf_ScalarFramePf_frameAct_castSucc_mem
import Theorems.hex_56.hex_cf.Thm_Formalism_L2_SG_Pf_ScalarFramePf_frameAct_inv_back

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ScalarFramePf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace Formalism.L2.SG.Pf.ScalarFramePf
theorem _root_.solution (h : Fin (r + 1) → S.V) (ξ : Matrix (Fin (r + 1)) (Fin (r + 1)) (𝓞 E))
    (h1 : ∀ a b, b < a → ξ a b = 0) (h2 : ∀ a, ξ a a = 1) : Xs (frameAct h ξ⁻¹) = Xs h := by
  have hi := inv_unitri ξ h1 h2
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact frameAct_castSucc_mem h _ hi.1 a
  · rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    have := frameAct_castSucc_mem (frameAct h ξ⁻¹) ξ h1 a
    rwa [frameAct_inv_back h ξ h1 h2] at this
end Formalism.L2.SG.Pf.ScalarFramePf
