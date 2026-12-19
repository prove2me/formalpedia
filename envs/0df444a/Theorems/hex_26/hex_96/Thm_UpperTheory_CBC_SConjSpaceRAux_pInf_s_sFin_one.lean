-- Prove2me | Theorems.hex_26.hex_96.Thm_UpperTheory_CBC_SConjSpaceRAux_pInf_s_sFin_one
-- name    : UpperTheory.CBC.SConjSpaceRAux.pInf_s_sFin_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T10:31:22.11288+00:00
-- url     : https://prove2.me/theorems/2696f5ac-8e97-592e-aed8-3f223486872d
-- title:
--   SConj Space RAux: p Inf s s Fin one
-- statement:
--   The SConj Space RAux construction uses the p Inf s s Fin one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CyclicBaseChange/PSConjSpaceR.lean#L120-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CyclicBaseChange/PSConjSpaceR.lean#L120-L146

import Definitions.hex_87.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_SConjSpaceC
import Definitions.hex_74.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousMapGL
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_38.hex_12.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_PSConjSpaceR
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Topology Matrix
open scoped ContDiff RestrictedProduct
open UpperTheory UpperTheory.CBC UpperTheory.CBC.SConjSpaceRAux
open UpperTheory.V.TR
open GlobalTheory.CuspRep (Ad Af GA pFin sFin finGL ratGL cornerGL map_cornerGL_of_zero IsCuspidal ratN unip BlockIx pFin_finGL)
open GlobalTheory.BarPull (map_map_comm continuous_mapGL map_unip)
variable {M : Type} [Field M] [NumberField M] [IsTotallyReal M]
variable {σ : M ≃+* M} {s : Ad M ≃+* Ad M}

theorem UpperTheory.CBC.SConjSpaceRAux.pInf_s_sFin_one (hs : IsGalAd σ s) : pInf M (s (sFin M 1)) = 0 := by sorry
