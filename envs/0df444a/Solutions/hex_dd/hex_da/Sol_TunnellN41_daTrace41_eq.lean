-- Prove2me | solution 1 for TunnellN41.daTrace41_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:12:14.563233+00:00
-- url     : https://prove2.me/submissions/b38a28a7-2bef-4d93-a65a-17361b4090ec

import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
import Definitions.hex_9e.hex_03.Def_Palomar_EntryB_Solution
import Theorems.hex_7f.hex_6f.Thm_TunnellMap_Examples41_daTrace_41


set_option autoImplicit true
open TunnellN41
open TunnellMap TunnellMap.Examples41
namespace TunnellN41
theorem _root_.solution :
    daTrace41 =
      [⟨(-2, -5, -2), (-4, -3, 0), (5, 1, -1, -1), -1, true⟩,
       ⟨(-2, -5, 2), (-4, -3, 0), (5, 1, -1, 1), -1, false⟩,
       ⟨(-2, 5, -2), (0, -3, 4), (5, 1, -1, -1), 1, true⟩,
       ⟨(-2, 5, 2), (0, -3, -4), (5, 1, -1, 1), 1, true⟩,
       ⟨(-2, -5, 2), (0, -3, 4), (5, 1, 1, 1), -1, false⟩,
       ⟨(-2, -5, 2), (-4, 3, 0), (20, 1, -4, 1), -1, true⟩] := by
  rw [daTrace41, TunnellMap.Examples41.daTrace_41]
  rfl
end TunnellN41
