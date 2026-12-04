-- Prove2me | Theorems.hex_07.hex_fd.Thm_CompanionTheory_NFCpt_nFCoreNC_of_cut
-- name    : CompanionTheory.NFCpt.nFCoreNC_of_cut
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:17:15.599375+00:00
-- url     : https://prove2.me/theorems/07fd885a-bbc2-5e4d-b6b3-1b79d4e6526f
-- title:
--   NFCpt: n FCore NC of cut
-- statement:
--   The NFCpt construction uses the n FCore NC of cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/DiscreteGroupWaves/NFCoreC.lean#L53-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/DiscreteGroupWaves/NFCoreC.lean#L53-L303

import Definitions.hex_f2.hex_8d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFDomS
import Definitions.hex_8e.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFLeibMain
import Definitions.hex_d2.hex_ee.Def_CompanionTheory_AutomorphicTheory_DiscreteGroupWaves_NFCoreC
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.NFCpt
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Filter Topology MeasureTheory
noncomputable section

theorem CompanionTheory.NFCpt.nFCoreNC_of_cut (hL : NFLeibV) (hT : NFTieHatC) (hH : NFHatProdKBS) (hN : NFTrNormKB) (hM : NFOpOKMulG) :
    NFCoreNC := by sorry
