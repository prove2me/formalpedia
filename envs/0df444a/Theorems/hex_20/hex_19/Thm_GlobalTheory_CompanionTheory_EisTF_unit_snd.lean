-- Prove2me | Theorems.hex_20.hex_19.Thm_GlobalTheory_CompanionTheory_EisTF_unit_snd
-- name    : GlobalTheory.CompanionTheory.EisTF.unit_snd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:02:26.987117+00:00
-- url     : https://prove2.me/theorems/2019a25b-1b60-5b5e-a1ab-91ad46e24e76
-- title:
--   Eis TF: unit snd
-- statement:
--   The Eis TF construction uses the unit snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProdFunHasCompactSupport.lean#L100-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ProdFunHasCompactSupport.lean#L100-L104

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

theorem GlobalTheory.CompanionTheory.EisTF.unit_snd [Fintype ι'] {v : ι' → InfiniteAdeleRing k} (hv : UnitVec v)
    (w : {w : InfinitePlace k // w.IsComplex}) :
    ∑ j, ‖(homeomorphMixedSpace k (v j)).2 w‖ ^ 2 = 1 := by sorry
