-- Prove2me | solution 1 for GlobalTheory.SelConj.qMat_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:14:41.218642+00:00
-- url     : https://prove2.me/submissions/41a9f4d7-7645-443e-a8bd-dc2cbee1c188

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_37.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SelGLengthConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SelConj
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations ReciprocityTheory.Gal TensorProduct
variable {O LL : Type} [CommRing O] [Field LL] [Algebra O LL] {k : ℕ}
namespace GlobalTheory.SelConj
theorem _root_.solution (x : (Fin k → LL) ⧸ stdG O LL k) : qMat LL 1 x = x := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [qMat_mk, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
end GlobalTheory.SelConj
