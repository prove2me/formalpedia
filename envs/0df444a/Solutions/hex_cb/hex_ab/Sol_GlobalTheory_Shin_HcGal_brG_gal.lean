-- Prove2me | solution 1 for GlobalTheory.Shin.HcGal.brG_gal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:36:47.96986+00:00
-- url     : https://prove2.me/submissions/00a75f77-4cea-42ed-bf84-fa9d136a5352

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_be.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLFieldAutomorphism
import Theorems.hex_99.hex_4c.Thm_GlobalTheory_Shin_HcGal_gal_coe
import Theorems.hex_bc.hex_ba.Thm_GlobalTheory_Shin_HcGal_ent_map
import Theorems.hex_f7.hex_bc.Thm_GlobalTheory_Shin_HcGal_toG_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.HcGal
variable {F F' : Type} [Field F] [Field F']
namespace GlobalTheory.Shin.HcGal
theorem _root_.solution (t : F →+* F') (a b : ℕ) {n : ℕ} (x : GL (Fin n) F) :
    brG a b (gal t n x) = gal t b (brG a b x) := by
  unfold brG
  rw [← toG_map, gal_coe]
  congr 1
  ext i j
  simp only [br, Matrix.map_apply, ent_map]
end GlobalTheory.Shin.HcGal
