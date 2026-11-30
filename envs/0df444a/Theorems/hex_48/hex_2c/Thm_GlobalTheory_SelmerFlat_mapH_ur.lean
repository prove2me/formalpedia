-- Prove2me | Theorems.hex_48.hex_2c.Thm_GlobalTheory_SelmerFlat_mapH_ur
-- name    : GlobalTheory.SelmerFlat.mapH_ur
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:50:04.251044+00:00
-- url     : https://prove2.me/theorems/482c511a-ab67-5adf-b7fc-20b9b7d10e35
-- title:
--   Selmer Flat: map H ur
-- statement:
--   The Selmer Flat construction uses the map H ur property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TypeChangeInjectiveCoefficients.lean#L310-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TypeChangeInjectiveCoefficients.lean#L310-L314

import Mathlib
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LatticeConditions
import Definitions.hex_9c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineCocycleTransportConjugation
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TypeChangeInjectiveCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SelmerFlat
variable {O O' : Type} [CommRing O] [CommRing O'] {A A' : Type} [AddCommGroup A] [Module O A]
  [AddCommGroup A'] [Module O' A']
  [TopologicalSpace A] [DiscreteTopology A] [IsTopologicalAddGroup A] [ContinuousConstSMul O A]
  [TopologicalSpace A'] [DiscreteTopology A'] [IsTopologicalAddGroup A'] [ContinuousConstSMul O' A']
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] {ρ : Representation O Γ A} {ρ' : Representation O' Γ A'}
  (φ : A →+ A') (hφ : ∀ g m, φ (ρ g m) = ρ' g (φ m))

theorem GlobalTheory.SelmerFlat.mapH_ur (J : Subgroup Γ) {x : H1 ρ} (hx : x ∈ H1ur ρ J) : mapH φ hφ x ∈ H1ur ρ' J := by sorry
