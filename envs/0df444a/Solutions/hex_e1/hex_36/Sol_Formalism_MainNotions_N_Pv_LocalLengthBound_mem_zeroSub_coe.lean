-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.mem_zeroSub_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:21:37.147056+00:00
-- url     : https://prove2.me/submissions/bab07060-6cfa-452f-97eb-2269d4315361

import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Definitions.hex_65.hex_b2.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_MemZeroSubCoe
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound
open Module Formalism.MainNotions.RamifiedCoefficientChains.S9
variable {O : Type} [CommRing O] {FF : Type} [AddCommGroup FF] [Module O FF]
namespace Formalism.MainNotions.N.Pv.LocalLengthBound
theorem _root_.solution {LL : Type} [Field LL] [Algebra O LL] {U : Type} [AddCommGroup U]
    [Module LL U] (A : Submodule O FF) (φ : ↥A →+ U)
    (hφ : ∀ (c : O) (x : ↥A), φ (c • x) = algebraMap O LL c • φ x) (x : ↥A) :
    (x : FF) ∈ zeroSub A φ hφ ↔ φ x = 0 := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    have : y = x := Subtype.ext hyx
    subst this
    exact hy
  · intro h
    exact ⟨x, h, rfl⟩
end Formalism.MainNotions.N.Pv.LocalLengthBound
