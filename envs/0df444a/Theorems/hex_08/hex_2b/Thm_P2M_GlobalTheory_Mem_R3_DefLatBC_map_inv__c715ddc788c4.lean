-- Prove2me | Theorems.hex_08.hex_2b.Thm_P2M_GlobalTheory_Mem_R3_DefLatBC_map_inv__c715ddc788c4
-- name    : P2M_GlobalTheory_Mem_R3_DefLatBC_map_inv__c715ddc788c4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:42:32.564782+00:00
-- url     : https://prove2.me/theorems/082b6e3e-2032-5baa-a2d3-297e01ac7abd
-- title:
--   P2 M Global Theory Mem R3 Def Lat BC map inv  c715ddc788c4: P2 M Global Theory Mem R3 Def Lat BC map inv  c715ddc788c4
-- statement:
--   The P2 M Global Theory Mem R3 Def Lat BC map inv  c715ddc788c4 construction uses the P2 M Global Theory Mem R3 Def Lat BC map inv  c715ddc788c4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockDataLevelFormsTransportFieldMap.lean#L234-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BlockDataLevelFormsTransportFieldMap.lean#L234-L240

import Mathlib
import Definitions.hex_0d.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockBaseChange
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_c2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ImportsExtra
import Definitions.hex_ac.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlockDataLevelFormsTransportFieldMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.DefLatBC
open Module NumberField Formalism.L2.DIV Formalism.DivisionValues
open scoped Matrix
variable {K K' : Type} [Field K] [Field K'] [StarRing K] [StarRing K']
omit [StarRing K] [StarRing K']

theorem P2M_GlobalTheory_Mem_R3_DefLatBC_map_inv__c715ddc788c4 (φ : K →+* K') {n : ℕ} (M : Matrix (Fin n) (Fin n) K) : (M.map φ)⁻¹ = M⁻¹.map φ := by sorry

alias «GlobalTheory».«Mem».«R3».«DefLatBC».«map_inv'» := P2M_GlobalTheory_Mem_R3_DefLatBC_map_inv__c715ddc788c4
