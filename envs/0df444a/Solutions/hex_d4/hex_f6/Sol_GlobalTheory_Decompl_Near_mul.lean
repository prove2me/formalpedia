-- Prove2me | solution 1 for GlobalTheory.Decompl.Near.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:13:45.597154+00:00
-- url     : https://prove2.me/submissions/dd35e70f-1e34-4323-9f23-e73b7bfc661e

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Decompl
variable {A R : Type} [CommRing A] [CommRing R] (ι : A →+* R) (p : ℕ) (t : R)
variable {ι p t}
namespace GlobalTheory.Decompl
namespace Near
theorem _root_.solution {m n : ℕ} {x y : R} (hx : Near ι p t m x) (hy : Near ι p t n y) :
    Near ι p t (m + n) (x * y) := by
  obtain ⟨a, r, rfl⟩ := hx
  obtain ⟨b, s, rfl⟩ := hy
  exact ⟨a * b, t ^ m * ι a * s + r * (t ^ n * ι b + p * s), by rw [map_mul]; ring⟩
end Near
end GlobalTheory.Decompl
