-- Prove2me | solution 1 for GlobalTheory.Published.TameSymbol_of_duality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:02:05.227104+00:00
-- url     : https://prove2.me/submissions/99a78beb-173f-45de-8879-7c622fcdf0cb

import Mathlib
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_c7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationPowApplyDivSubOneLt
import Definitions.hex_9c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowCardEq
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Theorems.hex_be.hex_0a.Thm_GlobalTheory_TameQuot_tame_symbol_formula
import Theorems.hex_ff.hex_2a.Thm_GlobalTheory_TameQuot_exists_isInvariantMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.TameQuot
open GlobalTheory GlobalTheory.TameQuot
open GlobalTheory.WeilDeligne
noncomputable section
set_option linter.unusedSectionVars false
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
  {l : ℕ} [Fact l.Prime] {n : ℕ} {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 F)}
namespace GlobalTheory.TameQuot
namespace _root_.GlobalTheory.Published
theorem _root_.solution (hD : LocalTateDuality) : GlobalTheory.Published.TameSymbol :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ hA hl hq _ hζ =>
    ⟨exists_isInvariantMap hD hA hl hq hζ, fun _ hx _ _ hγ hc =>
      tame_symbol_formula hA hl hq hζ hx hγ hc⟩
end _root_.GlobalTheory.Published
end GlobalTheory.TameQuot
