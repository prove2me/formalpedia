-- Prove2me | Theorems.hex_2d.hex_0b.Thm_Formalism_L2_S_Pv_TauS_tauU_mul
-- name    : Formalism.L2.S.Pv.TauS.tauU_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:27:38.97104+00:00
-- url     : https://prove2.me/theorems/2d0b400a-b052-5c3f-b678-fcf9ad97704b
-- title:
--   Tau S: tau U mul
-- statement:
--   The Tau S construction uses the tau U mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/HJSpanLtZero.lean#L180-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/HJSpanLtZero.lean#L180-L185

import Mathlib
import Definitions.hex_75.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyInst
import Definitions.hex_e3.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProductExactness
import Definitions.hex_e9.hex_88.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HJSpanLtZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace ComplexConjugate ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.TauS
open Formalism.L2.SG.HidaSetting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)

theorem Formalism.L2.S.Pv.TauS.tauU_mul (u : D.what₂.Word) : ∀ s ∈ X.SinfU u, ∀ t ∈ X.SinfU u,
    Formalism.L2.SG.RealObj.EnergyInst.tauU X u (s * t) =
      Formalism.L2.SG.RealObj.EnergyInst.tauU X u s * Formalism.L2.SG.RealObj.EnergyInst.tauU X u t := by sorry
