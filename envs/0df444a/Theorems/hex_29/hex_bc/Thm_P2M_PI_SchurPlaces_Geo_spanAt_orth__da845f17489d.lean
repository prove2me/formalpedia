-- Prove2me | Theorems.hex_29.hex_bc.Thm_P2M_PI_SchurPlaces_Geo_spanAt_orth__da845f17489d
-- name    : P2M_PI_SchurPlaces_Geo_spanAt_orth__da845f17489d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T12:48:15.327312+00:00
-- url     : https://prove2.me/theorems/29bc6f9e-aa27-59a6-af04-7b04d8f95343
-- title:
--   P2 M PI Schur Places Geo span At orth  da845f17489d: P2 M PI Schur Places Geo span At orth  da845f17489d
-- statement:
--   The P2 M PI Schur Places Geo span At orth  da845f17489d construction uses the P2 M PI Schur Places Geo span At orth  da845f17489d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SubOneMulVecFix.lean#L138-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SubOneMulVecFix.lean#L138-L141

import Mathlib
import Definitions.hex_a9.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SchurCoreA
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_90.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SmatUnitary
import Definitions.hex_d7.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ClmEqZeroOfSpan
import Definitions.hex_b9.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SubOneMulVecFix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical InnerProductSpace
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.Pf.UkEmb
open PI PI.SchurPlaces PI.SchurPlaces.Geo
open PI.SchurPlaces Formalism.L2.SG.KappaOffDiagonal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)

theorem P2M_PI_SchurPlaces_Geo_spanAt_orth__da845f17489d (v : InfinitePlace X.B.I.F) (U : Submodule D.host.E (VS D).V) (w : Fin X.B.I.n → ℂ)
    (h : ∀ p ∈ U, hJ (X.B.I.ε v) (rvc X v p) w = 0) : ∀ y ∈ spanAt X v U, hJ (X.B.I.ε v) w y = 0 := by sorry

alias «PI».«SchurPlaces».«Geo».«spanAt_orth'» := P2M_PI_SchurPlaces_Geo_spanAt_orth__da845f17489d
