-- Prove2me | solution 1 for GlobalTheory.LvT.UKS.ExtIn.pow_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:07:45.880532+00:00
-- url     : https://prove2.me/submissions/e68fa93f-1549-4a66-a9d6-7b00cfb65288

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_83.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemFormsIffExistsEquivariantExtensionStatement
import Definitions.hex_92.hex_af.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UopIsExtStatement
import Definitions.hex_c9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainTransitionIsExtKernelSum
import Definitions.hex_c0.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValueLatticeAddSubgroupSmulMoveLawsStatement
import Definitions.hex_29.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValBOfInc
import Definitions.hex_60.hex_97.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimePowSmulMemValueLatticeEraseStatement
import Definitions.hex_4f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExtInOfValIn
import Theorems.hex_a8.hex_55.Thm_GlobalTheory_LvT_UKS_isExt_smul
import Theorems.hex_fb.hex_9e.Thm_GlobalTheory_LvT_UKS_pow_smul_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.UKS
variable {D : D7} {u : D.what₂.Word} {X : Ch D u}
variable {i : ℕ} {M : PtModel X i} (Co : M.Coord)
variable {Co}
namespace GlobalTheory.LvT.UKS
namespace ExtIn
theorem _root_.solution (hC : Co.Ok) {w} (hw : OverT X w) {V} {φ : Fn X i} (h : ExtIn Co w V φ) (n : ℕ) :
    ExtIn Co w V (((X.A.T : ℂ) ^ n) • φ) := by
  obtain ⟨Φ, hΦ, h⟩ := h
  exact ⟨_, isExt_smul hΦ _, fun p => pow_smul_mem hC hw (h p) n⟩
end ExtIn
end GlobalTheory.LvT.UKS
