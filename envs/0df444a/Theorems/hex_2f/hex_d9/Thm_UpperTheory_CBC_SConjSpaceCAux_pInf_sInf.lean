-- Prove2me | Theorems.hex_2f.hex_d9.Thm_UpperTheory_CBC_SConjSpaceCAux_pInf_sInf
-- name    : UpperTheory.CBC.SConjSpaceCAux.pInf_sInf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T10:19:08.573595+00:00
-- url     : https://prove2.me/theorems/2fd9aba8-e37d-58aa-8e3f-6be6c2483923
-- title:
--   SConj Space CAux: p Inf s Inf
-- statement:
--   The SConj Space CAux construction uses the p Inf s Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CyclicBaseChange/PSConjSpaceC.lean#L243-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CyclicBaseChange/PSConjSpaceC.lean#L243-L243

import Definitions.hex_87.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_SConjSpaceC
import Definitions.hex_74.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousMapGL
import Definitions.hex_af.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdelicGLHomeomorphInfiniteFinite
import Definitions.hex_ae.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliOperatorAlgebraStableUnderComplexConj
import Definitions.hex_cc.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_PSConjSpaceC
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep
open UpperTheory UpperTheory.CBC UpperTheory.CBC.SConjSpaceCAux
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem UpperTheory.CBC.SConjSpaceCAux.pInf_sInf (z : Cinf E) : pInf E (sInf E z) = z := by sorry
