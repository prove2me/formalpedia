-- Prove2me | Theorems.hex_1b.hex_11.Thm_GlobalTheory_T_bessel_transport_isometry_frame_adapted
-- name    : GlobalTheory.T.bessel_transport_isometry_frame_adapted
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:14:16.639215+00:00
-- url     : https://prove2.me/theorems/1b1122d2-816a-5add-a5d1-0c8194a30fc3
-- title:
--   T: bessel transport isometry frame adapted
-- statement:
--   The T construction uses the bessel transport isometry frame adapted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselTransportIsometryFrameAdaptedStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BesselTransportIsometryFrameAdaptedStatement.lean#L9-L10

import Mathlib
import Definitions.hex_db.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselTransportIsometryFrameAdapted
import Definitions.hex_2e.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Direct
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_01.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselTransportIsometryFrameAdaptedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open Matrix MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocWSOf Formalism.L2.SG.PoincareInHH.PoincareSetting GlobalTheory.CovDom
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.bessel_transport_isometry_frame_adapted : ∀ (D : D7) (X : HidaSetting D) (θ : ℝ) (C : Choice X θ) (u : D.what₂.Word), GlobalTheory.SnMass.IsModelAt (Jc X) (Ac X C) ∧ GlobalTheory.SnMass.Adapted (Ac X C) (Pc X u) (fc X) (sc D) := by sorry
