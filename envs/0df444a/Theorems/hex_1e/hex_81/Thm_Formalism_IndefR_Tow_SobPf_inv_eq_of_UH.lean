-- Prove2me | Theorems.hex_1e.hex_81.Thm_Formalism_IndefR_Tow_SobPf_inv_eq_of_UH
-- name    : Formalism.IndefR.Tow.SobPf.inv_eq_of_UH
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:33:44.708164+00:00
-- url     : https://prove2.me/theorems/1e816598-a51f-526d-a350-5630986f6567
-- title:
--   Sob Pf: inv eq of UH
-- statement:
--   The Sob Pf construction uses the inv eq of UH property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/ArvOSobPfHaar.lean#L54-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/ArvOSobPfHaar.lean#L54-L61

import Definitions.hex_75.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfK
import Definitions.hex_96.hex_62.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfBdd
import Definitions.hex_a5.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Datum Matrix MeasureTheory Topology
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf
variable {n : ℕ}

theorem Formalism.IndefR.Tow.SobPf.inv_eq_of_UH {G k : Matrix (Fin n) (Fin n) ℂ} (hG : IsUnit G.det) (hk : k ∈ Formalism.QuantumDeterminants.UH G) :
    k⁻¹ = G⁻¹ * kᴴ * G := by sorry
