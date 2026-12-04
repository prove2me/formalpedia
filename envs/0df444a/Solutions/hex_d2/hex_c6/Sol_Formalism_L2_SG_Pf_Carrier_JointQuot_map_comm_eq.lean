-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.JointQuot.map_comm_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:18:51.236029+00:00
-- url     : https://prove2.me/submissions/c809fc14-c93e-45d5-bf1e-c098194cec58

import Mathlib
import Definitions.hex_7a.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotMeas
import Definitions.hex_04.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_QuotIndepPf
import Definitions.hex_c4.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotGeo
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {C : Type*} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
namespace Formalism.L2.SG.Pf.Carrier.JointQuot
theorem _root_.solution {C' H' : Type*} [MeasurableSpace C'] [MeasurableSpace H'] (μC : Measure C') (φ : C' → H')
    (hφm : Measurable φ) (T : C' → C') (hT : MeasurePreserving T μC μC) (F : H' → H') (hFm : Measurable F)
    (hcomm : ∀ c, F (φ c) = φ (T c)) : (μC.map φ).map F = μC.map φ := by
  rw [Measure.map_map hFm hφm]
  have h : F ∘ φ = φ ∘ T := funext hcomm
  rw [h, ← Measure.map_map hφm hT.measurable, hT.map_eq]
end Formalism.L2.SG.Pf.Carrier.JointQuot
