-- Prove2me | Theorems.hex_3c.hex_58.Thm_PI_UnitaryGroupMassFormula_InSRelevantW_ell_eq_of
-- name    : PI.UnitaryGroupMassFormula.InSRelevantW.ell_eq_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:57:25.487127+00:00
-- url     : https://prove2.me/theorems/3c582b02-6a23-575b-ba0a-282f38ed3b7b
-- title:
--   In SRelevant W: ell eq of
-- statement:
--   The In SRelevant W construction uses the ell eq of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RelevantCarrierNonempty/InSCarrierNonempty.lean#L122-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RelevantCarrierNonempty/InSCarrierNonempty.lean#L122-L140

import Mathlib
import Definitions.hex_6f.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_FourParts
import Definitions.hex_aa.hex_4c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelevantCarrierNonempty_InSCarrierNonempty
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
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.InSRelevantW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.FourParts
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem PI.UnitaryGroupMassFormula.InSRelevantW.ell_eq_of {T T' : E} {G : FlagG S r T} {G' : FlagG S r T'}
    (h : ∀ i : Fin (r + 1), G'.fvec i - G.fvec i ∈ G.Xa i.val) {Y : S.V →ₗ[E] S.V} (hY : Y ∈ G.LieN) :
    G'.ell Y = G.ell Y := by sorry
