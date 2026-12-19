-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.CompactFormNormalFormDomination.normal_form_top_domination
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T23:51:38.824753+00:00
-- url     : https://prove2.me/submissions/cee041a7-95f0-4c13-845d-7a300628a8d1

import Definitions.hex_a5.hex_06.Def_CompanionTheory_AutomorphicTheory_CompactTopologicalForms_FinalC
import Definitions.hex_00.hex_84.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NormalFormHatCompact
import Definitions.hex_c3.hex_32.Def_CompanionTheory_AutomorphicTheory_CompactTopologicalForms_NormalFormTopDomination
import Theorems.hex_7f.hex_b9.Thm_Formalism_FourierDecayAlt_P_CutBP_CompactFormNormalFormDomination_nfTopDomAll_of_tieC
import Theorems.hex_a3.hex_04.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_normal_form_hat_compact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.CompactFormNormalFormDomination
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutBP.CompactFormNormalFormDomination
theorem _root_.solution : NFTopDomAll := nfTopDomAll_of_tieC NormalFormRelations.normal_form_hat_compact
end Formalism.FourierDecayAlt.P.CutBP.CompactFormNormalFormDomination
