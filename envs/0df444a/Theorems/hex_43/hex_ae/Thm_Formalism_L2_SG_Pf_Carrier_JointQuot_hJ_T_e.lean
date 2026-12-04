-- Prove2me | Theorems.hex_43.hex_ae.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_hJ_T_e
-- name    : Formalism.L2.SG.Pf.Carrier.JointQuot.hJ_T_e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:36:16.746754+00:00
-- url     : https://prove2.me/theorems/43ae81b4-7cab-5699-b0b0-338ac6100949
-- title:
--   Joint Quot: h J T e
-- statement:
--   The Joint Quot construction uses the h J T e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierJointQuotStVGeo.lean#L234-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierJointQuotStVGeo.lean#L234-L248

import Mathlib
import Definitions.hex_c4.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotGeo
import Definitions.hex_57.hex_4c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotStRel
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Definitions.hex_6b.hex_3f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotStVGeo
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
open scoped ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointQuot
open Formalism.L2.SG.RealObj
variable {D : D7}
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {n r : ℕ} (ε : Fin n → Bool)

theorem Formalism.L2.SG.Pf.Carrier.JointQuot.hJ_T_e (e f : Fin r → Fin n → ℂ) (z' : Fin n → ℂ)
    (hfe : ∀ a b, Formalism.L2.SG.HidaSetting.hJ ε (f a) (e b) = if b = a then 1 else 0)
    (hfz' : ∀ a, Formalism.L2.SG.HidaSetting.hJ ε (f a) z' = 0) (T : Matrix (Fin n) (Fin n) ℂ)
    (hT : Formalism.L2.SG.HidaSetting.InS e z' T) (a c : Fin r) :
    Formalism.L2.SG.HidaSetting.hJ ε (f a) (T *ᵥ e c) = (if c = a then 1 else 0) +
      (if a.castSucc < c.castSucc then Formalism.L2.SG.HidaSetting.hJ ε (f a) (T *ᵥ e c) else 0) := by sorry
