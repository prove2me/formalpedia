-- Prove2me | Theorems.hex_0c.hex_86.Thm_Formalism_L2_SG_PoincareInHH_Cut_isFundamentalDomain_of_isFundDom
-- name    : Formalism.L2.SG.PoincareInHH.Cut.isFundamentalDomain_of_isFundDom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:43:43.332132+00:00
-- url     : https://prove2.me/theorems/0c86a6c4-6f97-51a5-bfdf-44314c62eac4
-- title:
--   Cut: is Fundamental Domain of is Fund Dom
-- statement:
--   The Cut construction uses the is Fundamental Domain of is Fund Dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FundamentalDomainTransfer/IsFundamentalDomainOfIsFundDom.lean#L9-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FundamentalDomainTransfer/IsFundamentalDomainOfIsFundDom.lean#L9-L21

import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_03.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FundamentalDomainTransfer_IsFundamentalDomainOfIsFundDom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.PoincareInHH.Cut

theorem Formalism.L2.SG.PoincareInHH.Cut.isFundamentalDomain_of_isFundDom (I : AutInst) (μ : Measure I.GA) [μ.IsMulLeftInvariant]
    (fund : Set I.GA) (h : I.IsFundDom μ fund) :
    IsFundamentalDomain (Formalism.MainNotions.LeviCoordinates.rr_GF I) fund μ := by sorry
