-- Prove2me | Theorems.hex_14.hex_0e.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_locHeight_ti
-- name    : GlobalTheory.CompanionTheory.UnfoldingAlt.locHeight_ti
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:13:54.094852+00:00
-- url     : https://prove2.me/theorems/140e153b-65cc-514f-aded-2a1c79e568a6
-- title:
--   Unfolding Alt: loc Height ti
-- statement:
--   The Unfolding Alt construction uses the loc Height ti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModerateGrowthCompTransposeInv.lean#L16-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModerateGrowthCompTransposeInv.lean#L16-L27

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_25.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModerateGrowthCompTransposeInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt

theorem GlobalTheory.CompanionTheory.UnfoldingAlt.locHeight_ti {E : Type*} [NormedField E] {n : ℕ} (g : GL (Fin n) E) :
    locHeight (ti g) = locHeight g := by sorry
