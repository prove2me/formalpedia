-- Prove2me | Theorems.hex_25.hex_43.Thm_GlobalTheory_OntoSizeRows_sizeRows_along
-- name    : GlobalTheory.OntoSizeRows.sizeRows_along
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:43:40.171531+00:00
-- url     : https://prove2.me/theorems/254305be-9ec1-508f-9b6d-5b97f96b4eb3
-- title:
--   Onto Size Rows: size Rows along
-- statement:
--   The Onto Size Rows construction uses the size Rows along property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndexBoundParameterRequirementsEventuallyFamily.lean#L109-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndexBoundParameterRequirementsEventuallyFamily.lean#L109-L133

import Mathlib
import Definitions.hex_f0.hex_a9.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SingleIndexPlacesAreTwisted
import Definitions.hex_ca.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OnWithOfIsEmpty
import Definitions.hex_0b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPageRunRecord
import Definitions.hex_02.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoPiMulWeightLengthLeMaxWeightDegreeSqStatement
import Definitions.hex_fd.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThickSetDensityLeInvFourLwStatement
import Definitions.hex_ca.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiveElementaryInequalitiesEventuallyStatement
import Definitions.hex_e5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndexBoundParameterRequirementsEventuallyFamily
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.FWT
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies
open GlobalTheory GlobalTheory.OntoSizeRows

theorem GlobalTheory.OntoSizeRows.sizeRows_along : Closed FamHyp fun Fm _ => ∃ x0 : ℝ, ∀ (x : ℝ) (hx : Fm.x1 < x), x0 ≤ x → ∀ ι : Fm.Ix x,
    GlobalTheory.IndexAssembly.SizeRows (Fm.parT x hx ι) (Fm.ex x hx ι).kap_def := by sorry
