-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.B2.ar2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:00:38.16932+00:00
-- url     : https://prove2.me/submissions/03e211b7-f20e-4ed0-b516-9dbe8560a756

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_3a.hex_22.Def_Lemmata_GeneralBFactLeftFurther_Imports
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
import Theorems.hex_69.hex_53.Thm_Formalism_MainNotions_LemmaBAlt_B2_ar0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
open Formalism.MainNotions.LemmaBAlt.B2
variable {σ : Type*} {R : Type*} [CommRing R] {wv : σ → ℕ} {r K : ℕ}
namespace Formalism.MainNotions.LemmaBAlt.B2
theorem _root_.solution {d d' w om : ℕ} (h : d' + 1 ≤ d) (hw : w ≤ om) : om + d' * w ≤ d * (om + 1) := by
  calc om + d' * w ≤ om + d' * (om + 1) := by have := ar0 (le_refl d') hw; omega
    _ ≤ (d' + 1) * (om + 1) := by nlinarith
    _ ≤ d * (om + 1) := Nat.mul_le_mul h le_rfl
end Formalism.MainNotions.LemmaBAlt.B2
