-- Prove2me | solution 1 for PinwheelDensity.ExactRange.Cover.cover_m5D9p4_c55
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:11:11.52367+00:00
-- url     : https://prove2.me/submissions/cc779683-439f-4d96-b294-af46c2454ef4

import Definitions.hex_89.hex_4a.Def_PinwheelDensity_ExactRange_Schedulable
import Definitions.hex_a9.hex_b1.Def_PinwheelDensity_ExactRange_CoverCheck
import Definitions.hex_e2.hex_41.Def_PinwheelDensity_ExactRange_CoverCodec
import Definitions.hex_c3.hex_74.Def_PinwheelDensity_ExactRange_Cert_m5D9p4_all
import Theorems.hex_c2.hex_fa.Thm_PinwheelDensity_ExactRange_Cover_chunk_sound
import Theorems.hex_d9.hex_50.Thm_PinwheelDensity_ExactRange_Cover_certOK_m5D9p4_all
import Theorems.hex_e2.hex_86.Thm_PinwheelDensity_ExactRange_Cover_cover_m5D9p4_c50
import Theorems.hex_64.hex_cb.Thm_PinwheelDensity_ExactRange_Cover_cover_m5D9p4_c53
import Theorems.hex_e7.hex_e6.Thm_PinwheelDensity_ExactRange_Cover_cover_m5D9p4_c54
import Definitions.hex_9e.hex_e9.Def_PinwheelDensity_ExactRange_Tree_m5D9p4_c55

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace PinwheelDensity.ExactRange.Cover

def chHoles_m5D9p4_c55 : List Region :=
  [[((qT 31 200),(qF 249 1600)),((qT 0 1),(qF 1 5)),((qT 15 128),(qF 1 5)),((qT 11 96),(qF 1 5)),((qT 3 32),(qF 1 5)),((qT 1 12),(qF 1 5)),((qT 8 153),(qF 1 15)),((qT 0 1),(qF 1 5)),((qT 0 1),(qF 1 24))],
  [((qT 31 200),(qF 249 1600)),((qT 0 1),(qF 1 5)),((qT 0 1),(qF 1 5)),((qT 0 1),(qF 1 5)),((qT 3 32),(qF 1 5)),((qT 3 44),(qF 1 5)),((qT 1 15),(qF 1 5)),((qT 0 1),(qF 1 16)),((qT 0 1),(qF 1 24))],
  [((qT 31 200),(qF 249 1600)),((qT 0 1),(qF 1 5)),((qT 0 1),(qF 1 5)),((qT 0 1),(qF 1 5)),((qT 0 1),(qF 1 5)),((qT 3 44),(qF 1 5)),((qT 1 15),(qF 1 5)),((qT 1 16),(qF 1 5)),((qT 0 1),(qF 1 24))]]

end PinwheelDensity.ExactRange.Cover

open PinwheelDensity.ExactRange PinwheelDensity.ExactRange.Cover in
theorem solution :
    Covered RatSchedulable
    ⟨9, 13, 15, false⟩
    [(⟨31, 200, true⟩, ⟨249, 1600, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨8, 153, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 5, false⟩), (⟨0, 1, true⟩, ⟨1, 24, false⟩)] := by
  refine chunk_sound _ certM5D9p4All certOK_m5D9p4_all chHoles_m5D9p4_c55 ?_
    tree_m5D9p4_c55
    _ (by decide +kernel)
  intro H hH
  simp only [chHoles_m5D9p4_c55, List.mem_cons, List.not_mem_nil, or_false] at hH
  rcases hH with rfl | rfl | rfl
  exacts [cover_m5D9p4_c50, cover_m5D9p4_c53, cover_m5D9p4_c54]
