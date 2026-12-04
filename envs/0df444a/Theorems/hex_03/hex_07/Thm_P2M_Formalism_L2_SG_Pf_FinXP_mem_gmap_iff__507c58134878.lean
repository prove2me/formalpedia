-- Prove2me | Theorems.hex_03.hex_07.Thm_P2M_Formalism_L2_SG_Pf_FinXP_mem_gmap_iff__507c58134878
-- name    : P2M_Formalism_L2_SG_Pf_FinXP_mem_gmap_iff__507c58134878
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:17:16.702711+00:00
-- url     : https://prove2.me/theorems/0307c780-e223-51ce-b86a-ccfa69f0bf2b
-- title:
--   P2 M Formalism L2 SG Pf Fin XP mem gmap iff  507c58134878: P2 M Formalism L2 SG Pf Fin XP mem gmap iff  507c58134878
-- statement:
--   The P2 M Formalism L2 SG Pf Fin XP mem gmap iff  507c58134878 construction uses the P2 M Formalism L2 SG Pf Fin XP mem gmap iff  507c58134878 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/PairTiesPf.lean#L85-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/PairTiesPf.lean#L85-L94

import Mathlib
import Definitions.hex_35.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_XLeSpanEXLam
import Definitions.hex_c9.hex_b4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PairTiesPf
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.PackageTie2
  Formalism.L2.SG.Full
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FinXP
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}

theorem P2M_Formalism_L2_SG_Pf_FinXP_mem_gmap_iff__507c58134878 (δ : S.V ≃ₗ[E] S.V) (M : Submodule (𝓞 E) S.V) (x : S.V) :
    x ∈ Formalism.HermitianLatticesTheory.gmap δ M ↔ δ.symm x ∈ M := by sorry

alias «Formalism».«L2».«SG».«Pf».«FinXP».«mem_gmap_iff'» := P2M_Formalism_L2_SG_Pf_FinXP_mem_gmap_iff__507c58134878
