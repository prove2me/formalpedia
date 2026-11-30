-- Prove2me | solution 1 for Csg.skirmish_LFW_univ_safe_hide_eq_univ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T01:15:48.02073+00:00
-- url     : https://prove2.me/submissions/f405b6ec-ce6d-47af-a947-a64377f1464d

import Definitions.hex_01.hex_8c.Def_Csg_Skirmish
import Definitions.hex_3f.hex_b3.Def_Csg_QualitativeSure
import Definitions.hex_77.hex_5c.Def_Csg_QualitativeAlmostSure
import Definitions.hex_d2.hex_2c.Def_Csg_QualitativeLimitSure
import Definitions.hex_b7.hex_9d.Def_Csg_SkirmishProperties
import Theorems.hex_f6.hex_45.Thm_OrderHom_map_map_bot_le_lfp
import Theorems.hex_20.hex_65.Thm_Csg_skirmish_A_safe_hide_eq_singleton_hide
import Theorems.hex_1b.hex_9f.Thm_Csg_skirmish_B_singleton_hide_safe_hide_eq_univ
import Theorems.hex_2b.hex_39.Thm_Csg_skirmish_B_univ_safe_hide_eq_univ
import Theorems.hex_22.hex_6c.Thm_Csg_CSG_A_univ_v2
import Theorems.hex_38.hex_dd.Thm_Csg_CSG_B_empty_v1


set_option autoImplicit true
open Csg
namespace Csg
theorem _root_.solution :
    skirmishCSG.LFW (Set.univ : Set SoldierMove) skirmishSafe skirmishSafe skirmishSafe
        SkirmishPos.hide
      = (Set.univ : Set SoldierMove) := by
  apply le_antisymm (Set.subset_univ _)
  have hconst : skirmishCSG.A
      (skirmishCSG.B (Set.univ : Set SoldierMove) skirmishSafe SkirmishPos.hide)
      skirmishSafe SkirmishPos.hide = (Set.univ : Set SoldierMove) := by
    rw [skirmish_B_univ_safe_hide_eq_univ, skirmishCSG.A_univ_v2]
  have hbot : skirmishCSG.LFWStep (Set.univ : Set SoldierMove) skirmishSafe skirmishSafe
      skirmishSafe SkirmishPos.hide ⊥ = ({SoldierMove.hide} : Set SoldierMove) := by
    change skirmishCSG.A
        (skirmishCSG.B (⊥ : Set SoldierMove) skirmishSafe SkirmishPos.hide) skirmishSafe
        SkirmishPos.hide ∩
      skirmishCSG.A
        (skirmishCSG.B (Set.univ : Set SoldierMove) skirmishSafe SkirmishPos.hide) skirmishSafe
        SkirmishPos.hide
      = ({SoldierMove.hide} : Set SoldierMove)
    rw [Set.bot_eq_empty, skirmishCSG.B_empty_v1, hconst, Set.inter_univ,
      skirmish_A_safe_hide_eq_singleton_hide]
  have hstep2 : skirmishCSG.LFWStep (Set.univ : Set SoldierMove) skirmishSafe skirmishSafe
      skirmishSafe SkirmishPos.hide
      (skirmishCSG.LFWStep (Set.univ : Set SoldierMove) skirmishSafe skirmishSafe skirmishSafe
        SkirmishPos.hide ⊥)
      = (Set.univ : Set SoldierMove) := by
    rw [hbot]
    change skirmishCSG.A
        (skirmishCSG.B ({SoldierMove.hide} : Set SoldierMove) skirmishSafe SkirmishPos.hide)
        skirmishSafe SkirmishPos.hide ∩
      skirmishCSG.A
        (skirmishCSG.B (Set.univ : Set SoldierMove) skirmishSafe SkirmishPos.hide) skirmishSafe
        SkirmishPos.hide
      = (Set.univ : Set SoldierMove)
    rw [skirmish_B_singleton_hide_safe_hide_eq_univ, skirmishCSG.A_univ_v2, hconst,
      Set.inter_univ]
  exact (le_of_eq hstep2.symm).trans (OrderHom.map_map_bot_le_lfp
    (skirmishCSG.LFWStep (Set.univ : Set SoldierMove) skirmishSafe skirmishSafe skirmishSafe
      SkirmishPos.hide))
end Csg
