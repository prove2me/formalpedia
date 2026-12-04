-- Prove2me | solution 1 for UpperTheory.V.InvT.invT_mem_KLev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:16:49.250744+00:00
-- url     : https://prove2.me/submissions/9b5da796-ac73-4acb-9c1b-c0c0883829d2

import Mathlib
import Definitions.hex_99.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BlochKatoSelmerVanishes
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_4e.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RInv2
import Theorems.hex_d1.hex_d5.Thm_UpperTheory_V_InvT_map_invT
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory GlobalTheory.CuspRep
open UpperTheory UpperTheory.V UpperTheory.V.InvT
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace UpperTheory.V.InvT
theorem _root_.solution {M : ℕ} {k : GL (Fin a) (Af E)} (hk : k ∈ Af.KLev E a M) : invT a (Af E) k ∈ Af.KLev E a M := by
  obtain ⟨k, h, rfl⟩ := hk
  refine ⟨invT a _ k, ?_, map_invT _ k⟩
  have h' : GeneralLinearGroup.map _ k = 1 := h
  change GeneralLinearGroup.map _ (invT a _ k) = 1
  rw [map_invT, h', map_one]
end UpperTheory.V.InvT
