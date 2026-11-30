-- Prove2me | Theorems.hex_19.hex_18.Thm_GlobalTheory_CompanionTheory_EisTF_fst_pos
-- name    : GlobalTheory.CompanionTheory.EisTF.fst_pos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T22:02:24.00851+00:00
-- url     : https://prove2.me/theorems/1918e4a8-45b2-5f0f-847b-4a27ceb27e7c
-- title:
--   Eis TF: fst pos
-- statement:
--   The Eis TF construction uses the fst pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProdFunHasCompactSupport.lean#L124-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProdFunHasCompactSupport.lean#L124-L133

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Definitions.hex_02.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdFunHasCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.mixedEmbedding IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing SchwartzMap Classical ContDiff
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisTF
open PositivityTheory.RgEis PositivityTheory.RgEis.TF GroundTheory.Global GroundTheory.Automorphic GroundTheory.Global.IdeleGroup
variable {k : Type} [Field k] [NumberField k]
variable {ι' : Type}

theorem GlobalTheory.CompanionTheory.EisTF.fst_pos {x : InfiniteAdeleRing k} (w : {w : InfinitePlace k // w.IsReal})
    (h : ‖x w.1 - 1‖ < 1) : 0 < (homeomorphMixedSpace k x).1 w := by sorry
