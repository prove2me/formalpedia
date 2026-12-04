-- Prove2me | Theorems.hex_2e.hex_7b.Thm_P2M_Formalism_L2_SG_Pf_AllRowsEtOne_phiJ_one__bdd7eb020a55
-- name    : P2M_Formalism_L2_SG_Pf_AllRowsEtOne_phiJ_one__bdd7eb020a55
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:28:03.255451+00:00
-- url     : https://prove2.me/theorems/2e7b82be-4479-5e3e-a281-0e60ba905160
-- title:
--   P2 M Formalism L2 SG Pf All Rows Et One phi J one  bdd7eb020a55: P2 M Formalism L2 SG Pf All Rows Et One phi J one  bdd7eb020a55
-- statement:
--   The P2 M Formalism L2 SG Pf All Rows Et One phi J one  bdd7eb020a55 construction uses the P2 M Formalism L2 SG Pf All Rows Et One phi J one  bdd7eb020a55 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsEtOne.lean#L273-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/AllRowsEtOne.lean#L273-L276

import Mathlib
import Definitions.hex_b8.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsEtAlg
import Definitions.hex_a0.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsKpp
import Definitions.hex_e9.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsWt
import Definitions.hex_84.hex_ea.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsEtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MonoidAlgebra MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsEtOne
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.SG.HidaSetting Formalism.L2.SG.AllRowsOf Formalism.L2.SG.Pf.AllRowsGA
  Formalism.L2.SG.Pf.AllRowsFin Formalism.L2.SG.Pf.AllRowsRhoX Formalism.L2.SG.Pf.AllRowsES Formalism.L2.SG.Pf.AllRowsTr
  Formalism.L2.SG.Pf.AllRowsEtAlg Formalism.L2.SG.Pf.AllRowsKpp Formalism.L2.SG.Pf.AllRowsWt
variable {D : D7} {X : HidaSetting D}
variable (hS : Function.Surjective (rhoX X))
variable (ψ₀ : ∀ k : Fin 2, AddChar (ZMod (D.host.g k)) ℂ)

theorem P2M_Formalism_L2_SG_Pf_AllRowsEtOne_phiJ_one__bdd7eb020a55 {g N kk s : ℕ} : phiJ kk s (1 : Matrix (Fin N) (Fin N) (ZMod g)) = 0 := by sorry

alias «Formalism».«L2».«SG».«Pf».«AllRowsEtOne».«phiJ_one'» := P2M_Formalism_L2_SG_Pf_AllRowsEtOne_phiJ_one__bdd7eb020a55
