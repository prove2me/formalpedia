-- Prove2me | solution 1 for GlobalTheory.RowsOrb.Uniq.star_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:00:07.159335+00:00
-- url     : https://prove2.me/submissions/340cd6b6-9d2e-46ae-a190-46b976d73bf2

import Mathlib
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HbApply
import Definitions.hex_63.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsEqOfStabilizerConjugateLattices

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowsOrb GlobalTheory.RowsOrb.Uniq
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
  (h : V →ₗ⋆[K] V →ₗ[K] K) {r : ℕ}
variable {h}
namespace GlobalTheory.RowsOrb.Uniq
theorem _root_.solution (hh : ∀ x y, star (h x y) = h y x) {x y : V} (H : h x y = 0) : h y x = 0 := by
  rw [← hh, H, star_zero]
end GlobalTheory.RowsOrb.Uniq
