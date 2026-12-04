-- Prove2me | solution 1 for GlobalTheory.Mem.exists_diagSpaces_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:10:33.110658+00:00
-- url     : https://prove2.me/submissions/33d7185e-88fb-456f-985c-d7dcf2b048ec

import Mathlib
import Definitions.hex_35.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DuStarPos
import Definitions.hex_c4.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SpreadLe
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AssembleLattice
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
import Definitions.hex_07.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpacesNormHasFrame
import Definitions.hex_cb.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiagSpacesNorm
import Theorems.hex_a8.hex_5d.Thm_GlobalTheory_Mem_DiagSp_spacesNorm_T
import Theorems.hex_54.hex_a6.Thm_GlobalTheory_Mem_DiagSp_spacesNorm_Vneg
import Theorems.hex_62.hex_41.Thm_GlobalTheory_Mem_DiagSp_spacesNorm_Y_sig
import Theorems.hex_95.hex_5f.Thm_GlobalTheory_Mem_DiagSp_spacesNorm_coord
import Theorems.hex_04.hex_dc.Thm_GlobalTheory_Mem_DiagSp_spacesNorm_hasFrame
import Theorems.hex_60.hex_72.Thm_GlobalTheory_Mem_DiagSp_spacesNorm_z_norm
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain GlobalTheory.Mem
open scoped TensorProduct
namespace GlobalTheory.Mem
theorem _root_.solution : ∀ (R : Ranks) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] (cm : CMData F E) (T : ℕ) (hT : T.Prime) (pz : E) (hpz : star pz * pz = T), ∃ S : Spaces R F E, S.T = T ∧ DiagSpaces S ∧ (∀ j, S.Vneg j = false) ∧ (∀ j, 0 < j → j < R.m → HasHyperbolicAuxiliaryFrame S j) ∧ (S.X R.m).hT S.z S.z = (S.T : E) ∧ ∀ j, j ≤ R.m → ∀ τ : E →+* ℂ, (S.Y j).sig τ = sigYD R j := by
  intro R F E _ _ _ _ _ _ cm T hT pz hpz
  exact ⟨DiagSp.spacesNorm R cm T hT pz hpz, DiagSp.spacesNorm_T R cm T hT pz hpz,
    DiagSp.spacesNorm_coord R cm T hT pz hpz, DiagSp.spacesNorm_Vneg R cm T hT pz hpz,
    fun j _ hj => DiagSp.spacesNorm_hasFrame R cm T hT pz hpz j hj,
    DiagSp.spacesNorm_z_norm R cm T hT pz hpz,
    fun j _ τ => DiagSp.spacesNorm_Y_sig R cm T hT pz hpz j τ⟩
end GlobalTheory.Mem
