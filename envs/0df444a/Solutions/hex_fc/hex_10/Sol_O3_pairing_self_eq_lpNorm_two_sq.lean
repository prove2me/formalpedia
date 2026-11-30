-- Prove2me | solution 1 for O3.pairing_self_eq_lpNorm_two_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:28:28.674566+00:00
-- url     : https://prove2.me/submissions/268adc4a-8ba3-4c5d-b1fd-640749aa1754

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
import Theorems.hex_af.hex_3e.Thm_O3_Stage2RouteC_lpNorm_two_sq


set_option autoImplicit true
open scoped BigOperators
open O3
namespace O3
theorem _root_.solution {d : ℕ} (g : Vec d) :
    pairing g g = (lpNorm 2 g) ^ (2 : ℕ) := by
  rw [Stage2RouteC.lpNorm_two_sq]
  unfold pairing
  apply Finset.sum_congr rfl
  intro i _
  ring
end O3
