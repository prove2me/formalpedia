-- Prove2me | Theorems.hex_45.hex_aa.Thm_GlobalTheory_CompanionTheory_WS_rowAct_mul_left
-- name    : GlobalTheory.CompanionTheory.WS.rowAct_mul_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:10:08.937493+00:00
-- url     : https://prove2.me/theorems/45aaee7b-263a-54d0-84ed-91d6f378bedf
-- title:
--   WS: row Act mul left
-- statement:
--   The WS construction uses the row Act mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitWhittakerLeftUnipotent.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitWhittakerLeftUnipotent.lean#L15-L18

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
import Definitions.hex_e0.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWhittakerLeftUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WS

theorem GlobalTheory.CompanionTheory.WS.rowAct_mul_left {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (v g : GL (Fin 2) F) (w : F × F) :
    rowAct (v * g) w = rowAct g (rowAct v w) := by sorry
