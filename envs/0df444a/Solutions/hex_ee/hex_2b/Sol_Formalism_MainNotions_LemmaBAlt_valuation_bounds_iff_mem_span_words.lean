-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.valuation_bounds_iff_mem_span_words
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:09:07.38205+00:00
-- url     : https://prove2.me/submissions/6fe19a42-795e-4e7f-9178-56abc18cf400

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
import Theorems.hex_56.hex_9a.Thm_Formalism_MainNotions_LemmaBAlt_standard_word_set_eq_image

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
variable {N n : ℕ} (LL : Letters (Fin N)) (B : Fin N → ℕ)
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (R : Type) [CommRing R] [NeZero n] (th M : Fin N → ℤ) :
    A3at R N n LL B th M ↔ ∀ G : MvPolynomial (Fin N × Fin n) R,
      (G ∈ Pol R n B ∧ ∀ i : Fin N, ((th i : ℤ) : WithTop ℤ) ≤ valS LL {j | j ≤ i} G ∧
        lam1S LL {j | j ≤ i} G ≤ ((M i : ℤ) : WithBot ℤ)) ↔
      G ∈ Submodule.span R (columnWord LL B R '' {x | ∀ i : Fin N, th i ≤ x.1.1.mu i.succ (lastIdx n) ∧
        x.1.1.mu i.succ 0 ≤ M i}) := by
  unfold A3at
  rw [standard_word_set_eq_image LL B R (fun P => ∀ i : Fin N, th i ≤ P.mu i.succ (lastIdx n) ∧ P.mu i.succ 0 ≤ M i), Set.ext_iff]
  rfl
end Formalism.MainNotions.LemmaBAlt
