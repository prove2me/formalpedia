-- Prove2me | Theorems.hex_0b.hex_d5.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_span_eq_sum
-- name    : Formalism.L2.SG.LocalCountModules.LocCntCommon.span_eq_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:54:58.634692+00:00
-- url     : https://prove2.me/theorems/0bd52143-d8d5-5933-adf4-e42daef1a8ad
-- title:
--   Loc Cnt Common: span eq sum
-- statement:
--   The Loc Cnt Common construction uses the span eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/HSumRight.lean#L23-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/HSumRight.lean#L23-L33

import Definitions.hex_9c.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_ThetaC
import Definitions.hex_a8.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_HSumRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.LocCntCommon
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem Formalism.L2.SG.LocalCountModules.LocCntCommon.span_eq_sum (g : ι → V) (hG : IsUnit (gramH H g).det) (u : V)
    (hu : u ∈ Submodule.span E (Set.range g)) :
    u = ∑ i, (Matrix.vecMul (fun j => H.h u (g j)) (gramH H g)⁻¹) i • g i := by sorry
