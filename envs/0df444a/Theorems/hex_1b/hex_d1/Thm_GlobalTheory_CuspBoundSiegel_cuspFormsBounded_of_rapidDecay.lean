-- Prove2me | Theorems.hex_1b.hex_d1.Thm_GlobalTheory_CuspBoundSiegel_cuspFormsBounded_of_rapidDecay
-- name    : GlobalTheory.CuspBoundSiegel.cuspFormsBounded_of_rapidDecay
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:00:41.867583+00:00
-- url     : https://prove2.me/theorems/1bd18f13-ae30-539b-8080-997efcf781a0
-- title:
--   Cusp Bound Siegel: cusp Forms Bounded of rapid Decay
-- statement:
--   The Cusp Bound Siegel construction uses the cusp Forms Bounded of rapid Decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IdeleModuleDetDiagUnitsPosIdele.lean#L74-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IdeleModuleDetDiagUnitsPosIdele.lean#L74-L153

import Mathlib
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC GroundTheory.Global GroundTheory.Global.IdeleGroup
  GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CuspBoundSiegel
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.CuspBoundSiegel.cuspFormsBounded_of_rapidDecay (h : GlobalTheory.Published.CuspRapidDecaySiegelGL) : GlobalTheory.Published.CuspFormsBoundedGL := by sorry
