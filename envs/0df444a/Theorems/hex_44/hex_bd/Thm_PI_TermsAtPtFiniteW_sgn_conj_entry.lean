-- Prove2me | Theorems.hex_44.hex_bd.Thm_PI_TermsAtPtFiniteW_sgn_conj_entry
-- name    : PI.TermsAtPtFiniteW.sgn_conj_entry
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:28:06.228469+00:00
-- url     : https://prove2.me/theorems/44bd7443-f65e-5124-9733-e7547b37ff5a
-- title:
--   Terms At Pt Finite W: sgn conj entry
-- statement:
--   The Terms At Pt Finite W construction uses the sgn conj entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/ZhatRed.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/ZhatRed.lean#L36-L39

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

theorem PI.TermsAtPtFiniteW.sgn_conj_entry {K : Type*} [CommRing K] (r : ℕ) (B : Matrix (Fin (r + 1)) (Fin (r + 1)) K) (i j) :
    ((sgnM r).map (Int.cast : ℤ → K) * B * (sgnM r).map (Int.cast : ℤ → K)) i j =
      (-1) ^ (r - i.val) * B i j * (-1) ^ (r - j.val) := by sorry
