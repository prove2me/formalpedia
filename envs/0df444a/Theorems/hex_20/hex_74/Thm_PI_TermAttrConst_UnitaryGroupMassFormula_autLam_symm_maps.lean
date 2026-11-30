-- Prove2me | Theorems.hex_20.hex_74.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_autLam_symm_maps
-- name    : PI.TermAttrConst.UnitaryGroupMassFormula.autLam_symm_maps
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:21:35.505051+00:00
-- url     : https://prove2.me/theorems/207479ca-6288-50d5-91f2-823f789a0980
-- title:
--   Unitary Group Mass Formula: aut Lam symm maps
-- statement:
--   The Unitary Group Mass Formula construction uses the aut Lam symm maps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/LocPBLatTransport.lean#L87-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/LocPBLatTransport.lean#L87-L90

import Mathlib
import Definitions.hex_09.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LeadMinorEMulUpper
import Definitions.hex_4e.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LocPBLatTransport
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
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
variable {Λ : Submodule (𝓞 E) S.V}

theorem PI.TermAttrConst.UnitaryGroupMassFormula.autLam_symm_maps {n : S.V ≃ₗ[E] S.V} (hn : IsAutLam S Λ n) {v : S.V} (hv : v ∈ Λ) :
    n.symm v ∈ Λ := by sorry
