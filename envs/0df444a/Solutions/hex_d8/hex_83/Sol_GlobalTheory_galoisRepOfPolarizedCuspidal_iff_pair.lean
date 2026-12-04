-- Prove2me | solution 1 for GlobalTheory.galoisRepOfPolarizedCuspidal_iff_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T16:54:19.018097+00:00
-- url     : https://prove2.me/submissions/bbdc9536-9b4e-46ee-b1c7-32e7bf16351e

import Mathlib
import Definitions.hex_d8.hex_d9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__GelfandKazhdanDual_95b1c2ca7179b087
import Definitions.hex_60.hex_24.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__CaraianiLocalGlobalDual_a8c68f830737d6c3
import Definitions.hex_dd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__GaloisRepOfPolarizedPair_becd909cd37054e1
import Definitions.hex_38.hex_25.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__CaraianiLocalGlobal_db56e28909825885
import Definitions.hex_96.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspContragredientIsCMConjTwistOfPairedInvTranspStatement
import Definitions.hex_3f.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalGlobalOfGelfandKazhdan
import Theorems.hex_5c.hex_9b.Thm_Formalism_DivisionValues_compNorm
import Theorems.hex_52.hex_38.Thm_GlobalTheory_ContraPair_dualIsConjBy_one
import Theorems.hex_66.hex_fb.Thm_GlobalTheory_GalOfCusp_isConjDualBy_one
import Theorems.hex_fe.hex_3d.Thm_GlobalTheory_T_cuspContragredientIsCMConjTwist_of_paired_invTranspose


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.ContraPair
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : GlobalTheory.Published.GelfandKazhdanDual →
    (GlobalTheory.Published.CaraianiLocalGlobalDual → GlobalTheory.Published.CaraianiLocalGlobal) ∧
    (GlobalTheory.Published.GaloisRepOfPolarizedPair → GlobalTheory.Published.GaloisRepOfPolarizedCuspidal) := by
  intro hGK
  refine ⟨fun hC => ?_, fun hP => ?_⟩
  · intro E Ω _ _ _ _ _ _ l _ ι a ha π hcsd hcoh
    have hd : DualIsConj π :=
      (dualIsConjBy_one π).1 (GlobalTheory.T.cuspContragredientIsCMConjTwist_of_paired_invTranspose E a π 1 (hGK E a _) ((GlobalTheory.GalOfCusp.isConjDualBy_one π).2 hcsd))
    exact hC E Ω l ι a ha π hd hcoh
  · intro E Ω _ _ _ _ _ _ l _ ι a ha π χ hr hpol
    exact hP E Ω l ι a ha π χ hr
      ⟨hpol.sign, GlobalTheory.T.cuspContragredientIsCMConjTwist_of_paired_invTranspose E a π (GlobalTheory.GalOfCusp.compNorm E χ) (hGK E a _) hpol.dual⟩
end GlobalTheory
