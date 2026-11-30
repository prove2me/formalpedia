-- Prove2me | solution 1 for Reformulated.AutPerF.Acris.smul_frob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:28:17.712617+00:00
-- url     : https://prove2.me/submissions/44bc945a-edd0-4f7a-91c7-3efb2b7b895b

import Mathlib
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
import Theorems.hex_5d.hex_71.Thm_Reformulated_AutPerF_AcrisZero_map_frob
import Theorems.hex_24.hex_79.Thm_Reformulated_AutPerF_Acris_map_frob
import Theorems.hex_7b.hex_f1.Thm_Reformulated_AutPerF_AinfInv_map_frob
import Theorems.hex_d9.hex_41.Thm_Reformulated_AutPerF_Ainf_map_frob
import Theorems.hex_f2.hex_49.Thm_Reformulated_AutPerF_BcrisPlus_map_frob
import Theorems.hex_d9.hex_f2.Thm_Reformulated_AutPerF_Bcris_map_frob
import Theorems.hex_d7.hex_f6.Thm_Reformulated_AutPerF_Bst_map_frob


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open Reformulated Reformulated.AutPerF
universe u
variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [CommRing R] {G : Type*} [Group G] [MulSemiringAction G R]
variable [Fact ¬IsUnit (p : R)]
variable [IsAdicComplete (span {(p : R)}) R]
namespace Reformulated.AutPerF
namespace Acris
theorem _root_.solution (g : G) (x : Acris p R) : g • Acris.frob p R x = Acris.frob p R (g • x) :=
  Acris.map_frob _ x
end Acris
end Reformulated.AutPerF
