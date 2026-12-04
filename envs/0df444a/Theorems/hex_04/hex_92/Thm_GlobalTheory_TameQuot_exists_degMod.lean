-- Prove2me | Theorems.hex_04.hex_92.Thm_GlobalTheory_TameQuot_exists_degMod
-- name    : GlobalTheory.TameQuot.exists_degMod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:29:58.012997+00:00
-- url     : https://prove2.me/theorems/049289eb-120a-50bd-a84c-4560e1b513d9
-- title:
--   Tame Quot: exists deg Mod
-- statement:
--   The Tame Quot construction uses the exists deg Mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ExistsCoprimePowOfMemIneKer.lean#L218-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ExistsCoprimePowOfMemIneKer.lean#L218-L303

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

theorem GlobalTheory.TameQuot.exists_degMod : ∀ (F Ω : Type) [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] (A : ValuationSubring Ω) (v : HeightOneSpectrum (𝓞 F)), IsPlaceOver A v → (∀ φ : Dec (F := F) A, IsFrob A (normV v) (φ : G F Ω) → (Subgroup.zpowers φ ⊔ (Ine (F := F) A).subgroupOf (Dec (F := F) A)).topologicalClosure = ⊤) → ∀ M : ℕ, 0 < M → ∃ d : Dec (F := F) A →* Multiplicative (ZMod M), IsOpen (d.ker : Set (Dec (F := F) A)) ∧ (∀ σ : Dec (F := F) A, (σ : G F Ω) ∈ Ine (F := F) A → d σ = 1) ∧ ∀ φ : Dec (F := F) A, IsFrob A (normV v) (φ : G F Ω) → d φ = Multiplicative.ofAdd 1 := by sorry
