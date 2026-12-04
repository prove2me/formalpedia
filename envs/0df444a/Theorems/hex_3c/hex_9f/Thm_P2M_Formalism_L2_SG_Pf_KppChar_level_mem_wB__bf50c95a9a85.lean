-- Prove2me | Theorems.hex_3c.hex_9f.Thm_P2M_Formalism_L2_SG_Pf_KppChar_level_mem_wB__bf50c95a9a85
-- name    : P2M_Formalism_L2_SG_Pf_KppChar_level_mem_wB__bf50c95a9a85
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:29:28.092404+00:00
-- url     : https://prove2.me/theorems/3c9f2c04-13c5-56dc-9f1d-2e9525b8ecc1
-- title:
--   P2 M Formalism L2 SG Pf Kpp Char level mem w B  bf50c95a9a85: P2 M Formalism L2 SG Pf Kpp Char level mem w B  bf50c95a9a85
-- statement:
--   The P2 M Formalism L2 SG Pf Kpp Char level mem w B  bf50c95a9a85 construction uses the P2 M Formalism L2 SG Pf Kpp Char level mem w B  bf50c95a9a85 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppCharN.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/KppCharN.lean#L16-L17

import Mathlib
import Definitions.hex_4a.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppCharB
import Definitions.hex_93.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_KppCharN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.KppChar
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Pf.RowDictPf Formalism.L2.SG.Pf.AllRowsRedKerA
  Formalism.L2.SG.Pf.AllRowsRedKer Formalism.L2.SG.Pf.KppRedW Formalism.L2.SG.Pf.RedBasicsPf
variable {D : D7} (X : HidaSetting D) {kv : Σ k : Fin 2, D.nd.PlG k}

theorem P2M_Formalism_L2_SG_Pf_KppChar_level_mem_wB__bf50c95a9a85 (kv : Σ k : Fin 2, D.nd.PlG k) : ((X.B.g : ℕ) : 𝓞 X.B.I.E) ∈ (wK X kv).asIdeal := by sorry

alias «Formalism».«L2».«SG».«Pf».«KppChar».«level_mem_wB'» := P2M_Formalism_L2_SG_Pf_KppChar_level_mem_wB__bf50c95a9a85
