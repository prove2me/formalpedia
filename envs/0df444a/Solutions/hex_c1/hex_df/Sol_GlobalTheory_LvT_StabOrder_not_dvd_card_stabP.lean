-- Prove2me | solution 1 for GlobalTheory.LvT.StabOrder.not_dvd_card_stabP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:19:54.263995+00:00
-- url     : https://prove2.me/submissions/6519306a-5510-4e9a-b614-948a7fc118cd

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_4b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdCardStabilizerForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.StabOrder
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem.Col2
variable {D : D7} {u : D.what₂.Word}
namespace GlobalTheory.LvT.StabOrder
theorem _root_.solution {X : Ch D u} (h : StabUnit X) (c : X.fm.clsP) : ¬ X.A.T ∣ Nat.card (X.fm.stabilizer₂ c) := fun hd =>
  h _ le_rfl (X.fm.til c) (hd.trans (Subgroup.card_dvd_of_injective (X.fm.stabMap c) (X.fm.stabMap_inj c)))
end GlobalTheory.LvT.StabOrder
