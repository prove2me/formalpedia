-- Prove2me | Theorems.hex_0e.hex_39.Thm_Formalism_L2_SG_Pf_CarrierBase_inWb_Qi
-- name    : Formalism.L2.SG.Pf.CarrierBase.inWb_Qi
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:36:36.09646+00:00
-- url     : https://prove2.me/theorems/0e39ce93-b908-5bbd-815f-b4bd23ebbac1
-- title:
--   Carrier Base: in Wb Qi
-- statement:
--   The Carrier Base construction uses the in Wb Qi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierBase.lean#L205-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierBase.lean#L205-L228

import Mathlib
import Definitions.hex_15.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StepPtRepPf
import Definitions.hex_61.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierBase
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
open Formalism.L2.SG.RealObj.InfCut
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word) (v : InfinitePlace X.B.I.F)
  {g : ℝ} {k r : ℕ} {Qm : Matrix (Fin X.B.I.n) (Fin (2 * r + k + 1)) ℂ}
  {Qim : Matrix (Fin (2 * r + k + 1)) (Fin X.B.I.n) ℂ}

theorem Formalism.L2.SG.Pf.CarrierBase.inWb_Qi (hr : r = D.R.rS) (hQ : IsTransp X v g k r Qm Qim) (w : Fin X.B.I.n → ℂ)
    (hwe : ∀ a, hJ (X.B.I.ε v) (rv X.B.I v (X.eR a)) w = 0) (hwf : ∀ a, hJ (X.B.I.ε v) (rv X.B.I v (X.fR a)) w = 0) :
    Formalism.QuantumDeterminants.inWb k r (Qim *ᵥ w) := by sorry
