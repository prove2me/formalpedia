-- Prove2me | Theorems.hex_17.hex_5f.Thm_GlobalTheory_TameQuot_exists_isUnit_kummer
-- name    : GlobalTheory.TameQuot.exists_isUnit_kummer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:37:17.435268+00:00
-- url     : https://prove2.me/theorems/175fb621-ae9e-5b85-ae1c-6f3ecc9eb5d0
-- title:
--   Tame Quot: exists is Unit kummer
-- statement:
--   The Tame Quot construction uses the exists is Unit kummer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ExistsCoprimePowOfMemIneKer.lean#L865-L882
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ExistsCoprimePowOfMemIneKer.lean#L865-L882

import Mathlib
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_c7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationPowApplyDivSubOneLt
import Definitions.hex_9c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowCardEq
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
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

theorem GlobalTheory.TameQuot.exists_isUnit_kummer (hA : IsPlaceOver A v) {ζ x : Ω} (hζ : IsPrimitiveRoot ζ (l ^ n))
    (hx : IsUnifRoot v (l ^ n) x) {κ : Dec (F := F) A → ZMod (l ^ n)}
    (hκ : ∀ g : Dec (F := F) A, g.1 x = ζ ^ (κ g).val * x) :
    ∃ σ : Dec (F := F) A, σ.1 ∈ Ine (F := F) A ∧ IsUnit (κ σ) := by sorry
