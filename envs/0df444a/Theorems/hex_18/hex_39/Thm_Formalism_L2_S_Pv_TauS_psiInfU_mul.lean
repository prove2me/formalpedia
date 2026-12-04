-- Prove2me | Theorems.hex_18.hex_39.Thm_Formalism_L2_S_Pv_TauS_psiInfU_mul
-- name    : Formalism.L2.S.Pv.TauS.psiInfU_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:27:40.291684+00:00
-- url     : https://prove2.me/theorems/1839a293-d723-530a-854e-f3dc4179f3f2
-- title:
--   Tau S: psi Inf U mul
-- statement:
--   The Tau S construction uses the psi Inf U mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/HJSpanLtZero.lean#L167-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/TraceIntegralEstimates/HJSpanLtZero.lean#L167-L174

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

theorem Formalism.L2.S.Pv.TauS.psiInfU_mul (u : D.what₂.Word) {s t : X.B.I.Ginf} (hs : s ∈ X.SinfU u) (ht : t ∈ X.SinfU u) :
    X.psiInfU u (s * t) = X.psiInfU u s * X.psiInfU u t := by sorry
