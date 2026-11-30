-- Prove2me | Theorems.hex_05.hex_0f.Thm_V7_Stage5AboveTwoLowerS5F_obsPrefix_eq_map_range
-- name    : V7.Stage5AboveTwoLowerS5F.obsPrefix_eq_map_range
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T18:16:55.3276+00:00
-- url     : https://prove2.me/theorems/050f49fb-7b22-4f52-a6f2-59f08fb3a638
-- title:
--   Stage5 Above Two Lower S5 F: obs Prefix eq map range
-- statement:
--   The load-bearing causal invariant: the stored prefix is exactly the list
--   of chronological partial-oracle observations appearing in the frozen carrier.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/PrefixSync.lean#L13-L20
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/PrefixSync.lean#L13-L20

import Definitions.hex_18.hex_ea.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PrefixState
import Definitions.hex_e0.hex_88.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PrefixSync
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F

theorem V7.Stage5AboveTwoLowerS5F.obsPrefix_eq_map_range (P : PrefixParameters p d T) (t : ℕ) :
    (prefixState P t).obsPrefix =
      (List.range t).map (fun s => (partialOracle P s).observe (query P s)) := by sorry
