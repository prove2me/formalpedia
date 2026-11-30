-- Prove2me | solution 1 for GlobalTheory.PD.IsFinCover.of_charZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:32:20.786859+00:00
-- url     : https://prove2.me/submissions/dc21b394-31bc-4b84-8edd-f4879022750c

import Mathlib
import Definitions.hex_b6.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CupPair
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneFormMapEqKaehlerDifferentialMap
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open KaehlerDifferential GlobalTheory.CechDR
open GlobalTheory GlobalTheory.PD
variable {k : Type} [Field k] {K : Type} [Field K] [Algebra k K] {F : Type} [Field F] [Algebra k F] [Algebra F K]
  [IsScalarTower k F K] {d : ℕ} {x : Fin (d + 1) → F}
namespace GlobalTheory.PD
namespace IsFinCover
theorem _root_.solution [CharZero F] (pd : IsPd k x) (fin : FiniteDimensional F K)
    (smooth : ∀ i, Algebra.Smooth k (rB k K x {i})) : IsFinCover k K x := by
  have := fin
  have : Algebra.IsSeparable F K := inferInstance
  exact ⟨pd, fin, smooth⟩
end IsFinCover
end GlobalTheory.PD
