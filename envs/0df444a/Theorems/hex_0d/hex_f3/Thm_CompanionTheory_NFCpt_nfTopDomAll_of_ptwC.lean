-- Prove2me | Theorems.hex_0d.hex_f3.Thm_CompanionTheory_NFCpt_nfTopDomAll_of_ptwC
-- name    : CompanionTheory.NFCpt.nfTopDomAll_of_ptwC
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:53:31.308513+00:00
-- url     : https://prove2.me/theorems/0df32e2a-b174-5f86-aa23-d30268589821
-- title:
--   NFCpt: nf Top Dom All of ptw C
-- statement:
--   The NFCpt construction uses the nf Top Dom All of ptw C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/DiscreteGroupWaves/NFDomC.lean#L12-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/DiscreteGroupWaves/NFDomC.lean#L12-L79

import Definitions.hex_c6.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFMainS
import Definitions.hex_d2.hex_ee.Def_CompanionTheory_AutomorphicTheory_DiscreteGroupWaves_NFCoreC
import Definitions.hex_42.hex_3f.Def_CompanionTheory_AutomorphicTheory_DiscreteGroupWaves_NFDomC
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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem CompanionTheory.NFCpt.nfTopDomAll_of_ptwC (hP : NFDomPtwC) (hJ : NFJCutFF) : NFTopDomAll := by sorry
