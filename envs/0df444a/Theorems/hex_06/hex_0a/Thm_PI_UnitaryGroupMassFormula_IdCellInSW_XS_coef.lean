-- Prove2me | Theorems.hex_06.hex_0a.Thm_PI_UnitaryGroupMassFormula_IdCellInSW_XS_coef
-- name    : PI.UnitaryGroupMassFormula.IdCellInSW.XS_coef
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:02:24.167579+00:00
-- url     : https://prove2.me/theorems/060a763b-9ef2-4da0-bea0-2a9e541b6887
-- title:
--   Id Cell In SW: XS coef
-- statement:
--   The Id Cell In SW construction uses the XS coef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IdentityCellTrace/TermIdIffInSOf.lean#L81-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IdentityCellTrace/TermIdIffInSOf.lean#L81-L107

import Mathlib
import Definitions.hex_16.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdentityCellTrace_AlgIdentity
import Definitions.hex_aa.hex_4c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelevantCarrierNonempty_InSCarrierNonempty
import Definitions.hex_6f.hex_90.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_FourParts
import Definitions.hex_55.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdentityCellTrace_TermIdIffInSOf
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.FourParts
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.IdCellInSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.UnitaryGroupMassFormula.IdCellInSW.XS_coef {D : D7} {T : D.host.E} (G : FlagG (VS D) D.R.rS T) (y : (VS D).V) (hy : y ∈ XS D G) :
    y ∈ G.X ∧ ∀ a, G.coefX y a ∈ Jd D a := by sorry
