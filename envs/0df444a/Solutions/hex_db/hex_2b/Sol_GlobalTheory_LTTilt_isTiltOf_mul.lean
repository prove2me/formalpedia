-- Prove2me | solution 1 for GlobalTheory.LTTilt.isTiltOf_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:24:50.929832+00:00
-- url     : https://prove2.me/submissions/bb8143d8-7c1d-466d-a87e-d8a2c66499cc

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_1b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormLtOneOfNotIsUnit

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
open GlobalTheory GlobalTheory.LTTilt
variable {O : Type} [CommRing O] {l : ℕ} [hl : Fact l.Prime] [Fact (¬ IsUnit (l : O))] {f : ℕ} {π : O}
namespace GlobalTheory.LTTilt
theorem _root_.solution {x y : PreTilt O l} {v u : ℕ → O} (hx : IsTiltOf f π x v) (hy : IsTiltOf f π y u) :
    IsTiltOf f π (x * y) (fun n => v n * u n) := by
  intro n
  obtain ⟨a, ha, ha'⟩ := hx n
  obtain ⟨b, hb, hb'⟩ := hy n
  refine ⟨a * b, by rw [map_mul, ha, hb, map_mul], ?_⟩
  have := (span {π}).add_mem ((span {π}).mul_mem_right b ha') ((span {π}).mul_mem_left (v n) hb')
  convert this using 1
  ring
end GlobalTheory.LTTilt
