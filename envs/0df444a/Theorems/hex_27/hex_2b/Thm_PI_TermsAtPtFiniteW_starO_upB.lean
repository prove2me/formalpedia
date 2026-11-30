-- Prove2me | Theorems.hex_27.hex_2b.Thm_PI_TermsAtPtFiniteW_starO_upB
-- name    : PI.TermsAtPtFiniteW.starO_upB
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:51:46.208439+00:00
-- url     : https://prove2.me/theorems/272bb455-93e7-514a-8bb9-e0bb3c932d3a
-- title:
--   Terms At Pt Finite W: star O up B
-- statement:
--   The Terms At Pt Finite W construction uses the star O up B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/ZhatRed.lean#L54-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/ZhatRed.lean#L54-L75

import Mathlib
import Definitions.hex_e5.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CarrierRow
import Definitions.hex_0c.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelativeEquivalence_DCRelEquivAllHolds
import Definitions.hex_9a.hex_a9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TermAttrConst
import Definitions.hex_8e.hex_42.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TermCarrierStable
import Definitions.hex_54.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_Saturated
import Definitions.hex_0c.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_ZhatRed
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
open PI PI.TermsAtPtFiniteW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.TermsAtPtFiniteW.starO_upB (D : D7) {N : ℕ} (b1 b2 : ℕ) (A : Matrix (Fin N) (Fin N) (𝓞 D.host.E))
    (hA : LoB (((b1 * b2 : ℕ)) : 𝓞 D.host.E) A) (Ao : Matrix (Fin N) (Fin N) (𝓞 D.host.E))
    (hAo : ∀ i j, (Ao i j : D.host.E) = star ((A j i : 𝓞 D.host.E) : D.host.E)) :
    UpB ((b1 : ℕ) : 𝓞 D.host.E) Ao := by sorry
