-- Prove2me | solution 2 for PositivityTheory.Exh.juxtP_of_fineUniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:46:50.954238+00:00
-- url     : https://prove2.me/submissions/dd42df22-decf-4a97-a671-ee420f31c358

import Definitions.hex_1b.hex_c2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_JuxtWords
import Definitions.hex_ae.hex_85.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_JuxtShl
import Definitions.hex_87.hex_8e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_JuxtSwap
import Definitions.hex_70.hex_0b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_JuxtUniq
import Definitions.hex_1a.hex_ba.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_JuxtDec
import Definitions.hex_8b.hex_61.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_JuxtPOfFineUniq
import Theorems.hex_9c.hex_da.Thm_PositivityTheory_Exh_juxtP
import Theorems.hex_c0.hex_0e.Thm_PositivityTheory_Exh_decLP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M
open PositivityTheory PositivityTheory.Exh
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.Exh
theorem _root_.solution (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) (hM : MidP k) (hR : RefineP k) (hS : SwapP k)
    (hC : CuspEmbP k) (hW : ShlP k) (hF : FineUniqP k) : JuxtP k :=
  juxtP hA hM hR hS hC hW (decLP hF)
end PositivityTheory.Exh
