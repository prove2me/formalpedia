-- Prove2me | Theorems.hex_43.hex_56.Thm_PI_RepsIndep_Tr_XLam_mapL
-- name    : PI.RepsIndep.Tr.XLam_mapL
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:28:37.384975+00:00
-- url     : https://prove2.me/theorems/43560517-c3da-5a26-85cd-bd54c10f648e
-- title:
--   Tr: XLam map L
-- statement:
--   The Tr construction uses the XLam map L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RepresentationIndependence/IsFixedConvMap.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RepresentationIndependence/IsFixedConvMap.lean#L19-L21

import Definitions.hex_2c.hex_ba.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_GmapInjective
import Definitions.hex_e5.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RepresentationIndependence_IsFixedConvMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.RepsIndep PI.RepsIndep.Tr
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem PI.RepsIndep.Tr.XLam_mapL {T : E} {γ : S.V ≃ₗ[E] S.V} (hγ : γ ∈ Formalism.HermitianLatticesTheory.isom S.hT) (Λ : Submodule (𝓞 E) S.V)
    (F : LFlag S r T) : XLam (Formalism.HermitianLatticesTheory.gmap γ Λ) (mapL γ hγ F) = Formalism.HermitianLatticesTheory.gmap γ (XLam Λ F) := by sorry
