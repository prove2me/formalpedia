-- Prove2me | solution 1 for GlobalTheory.WeilRestrict.liftG_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:16:15.035222+00:00
-- url     : https://prove2.me/submissions/53a42e37-2f67-4ec4-b76c-c87596064e91

import Mathlib
import Definitions.hex_5b.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsLocExtFinrankEq
import Definitions.hex_ce.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilGroupRestriction
import Definitions.hex_19.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormVLeOfFix
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
noncomputable section
open scoped Pointwise
open GlobalTheory GlobalTheory.WeilRestrict
variable {K L Ω : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field Ω]
  [Algebra K Ω] [Algebra L Ω] [Algebra K L] [IsScalarTower K L Ω]
namespace GlobalTheory.WeilRestrict
theorem _root_.solution (τ : G K Ω) (hτ : ∀ x : L, τ (algebraMap L Ω x) = algebraMap L Ω x)
    (z : Ω) : liftG τ hτ z = τ z := rfl
end GlobalTheory.WeilRestrict
