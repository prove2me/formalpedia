-- Prove2me | solution 1 for GlobalTheory.PiCounts.card_parPi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:04:09.524191+00:00
-- url     : https://prove2.me/submissions/da855bbd-c5d2-43ab-ab7e-b720ca5a07ca

import Mathlib
import Definitions.hex_11.hex_52.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NodeYPredEqChainVertexAtRowZeroLast
import Definitions.hex_41.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_14.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridParamRegularCardMinusCount
import Theorems.hex_c0.hex_70.Thm_P2M_GlobalTheory_PiCounts_card_Cs__04123e270bff
import Theorems.hex_15.hex_44.Thm_GlobalTheory_PiCounts_card_entries_parPi
import Theorems.hex_d9.hex_74.Thm_GlobalTheory_PiCounts_card_parPi_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_83.hex_80.Thm_GlobalTheory_SignedHC_GridData_n_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.IndefR Formalism.IndefR.Links Finset
open GlobalTheory.SignedHC
open GlobalTheory GlobalTheory.PiCounts
variable {G : GridData}
namespace GlobalTheory.PiCounts
theorem _root_.solution (hm : G.NearMid) (hs : 1 ≤ G.s) (hg : G.s < G.ga) {i : ℕ} (hi : i ≤ G.m) :
    (G.parPi i).card = G.rankP i := by
  refine le_antisymm ?_ ((card_entries_parPi hm hs hg hi).symm.le.trans card_image_le)
  have := G.two_le_k
  refine (card_parPi_le (by omega)).trans ?_
  rw [card_Cs' hm hs hg hi, GridData.rankP, G.n_eq]
  omega
end GlobalTheory.PiCounts
