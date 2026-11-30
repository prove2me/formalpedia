-- Prove2me | Theorems.hex_40.hex_c2.Thm_GlobalTheory_CompanionTheory_EisTF_sq_fst
-- name    : GlobalTheory.CompanionTheory.EisTF.sq_fst
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T22:02:22.068205+00:00
-- url     : https://prove2.me/theorems/40c22fee-404a-5221-85e8-d5488db89c13
-- title:
--   Eis TF: sq fst
-- statement:
--   The Eis TF construction uses the sq fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProdFunHasCompactSupport.lean#L90-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProdFunHasCompactSupport.lean#L90-L92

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

theorem GlobalTheory.CompanionTheory.EisTF.sq_fst (v : ι' → InfiniteAdeleRing k) (w : {w : InfinitePlace k // w.IsReal})
    (j : ι') : ((homeomorphMixedSpace k (v j)).1 w) ^ 2 = ‖v j w.1‖ ^ 2 := by sorry
