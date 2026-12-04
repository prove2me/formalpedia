-- Prove2me | solution 1 for GlobalTheory.TwistChoice.Follows.fst_heq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:47:12.711422+00:00
-- url     : https://prove2.me/submissions/0d47a250-3071-4b7c-b660-ee445672da71

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
import Theorems.hex_b8.hex_5b.Thm_GlobalTheory_TwistChoice_same_basic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable {D : D7}
variable {D₀ D₁ : D7} {E₀ : IntegralHeckeForms.XD D₀} {E₁ : IntegralHeckeForms.XD D₁} {E : IntegralHeckeForms.XD D}
namespace GlobalTheory.TwistChoice
namespace Follows
theorem _root_.solution (h : Follows D₀ E₀ D E) {p₀ : TwPack D₀} {p : TwPack D} (hp : HEq p₀ p) : HEq p₀.1 p.1 :=
  ((same_basic h.1.gal h.1.set h.1.frm).2.2.2.1 p₀ p hp).1
end Follows
end GlobalTheory.TwistChoice
