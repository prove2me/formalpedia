-- Prove2me | solution 1 for PositivityTheory.LocInh.fund_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:59:54.449949+00:00
-- url     : https://prove2.me/submissions/b27429ee-041a-42e6-82d8-2dc5edaaa83e

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Definitions.hex_49.hex_3c.Def_GroundTheory_PAdicHodge_FundamentalSeqFixed
import Definitions.hex_3f.hex_f7.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FundIotaTANeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace PositivityTheory.LocInh
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] {f : A →+* B}
    (hi : Function.Injective f) {F : B →+* B} {g : A →+* A} (hF : ∀ x, F (f x) = f (g x))
    {a t y : A} (ha : g a = a) (ht : g t = a * t) {b : B} (hb : F b = b) {m n : ℕ}
    (h : f a ^ m * f t ^ n * b = f y) : g y = a ^ n * y := by
  apply hi
  have h1 := congrArg F h
  rw [map_mul, map_mul, map_pow, map_pow, hF, hF, hF, ha, ht, hb, map_mul] at h1
  rw [← h1, map_mul, map_pow, ← h]
  ring
end PositivityTheory.LocInh
