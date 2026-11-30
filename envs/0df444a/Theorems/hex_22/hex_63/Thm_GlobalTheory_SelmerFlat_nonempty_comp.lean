-- Prove2me | Theorems.hex_22.hex_63.Thm_GlobalTheory_SelmerFlat_nonempty_comp
-- name    : GlobalTheory.SelmerFlat.nonempty_comp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:50:07.99779+00:00
-- url     : https://prove2.me/theorems/2263c559-bb6a-505d-8a3b-4732073778ad
-- title:
--   Selmer Flat: nonempty comp
-- statement:
--   The Selmer Flat construction uses the nonempty comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TypeChangeInjectiveCoefficients.lean#L120-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TypeChangeInjectiveCoefficients.lean#L120-L148

import Mathlib
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LatticeConditions
import Definitions.hex_9c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineCocycleTransportConjugation
import Definitions.hex_8a.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBaseChangeQuotientOfMapMaximalIdeal
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TypeChangeInjectiveCoefficients
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable (O : Type) {O' : Type} [CommRing O] [CommRing O'] [Algebra O O'] {ι : Type} (b : ι → O')
variable {O b} {A A' : Type} [AddCommGroup A] [Module O A] [AddCommGroup A'] [Module O' A']

theorem GlobalTheory.SelmerFlat.nonempty_comp (inc : A →+ A') (hs : ∀ (o : O) x, inc (o • x) = algebraMap O O' o • inc x)
    (ht : ∀ x : A, ∃ d : O, d ≠ 0 ∧ d • x = 0) (T : Set A') (hT : AddSubgroup.closure T = ⊤)
    (hsurj : ∀ x ∈ T, ∃ (s : Finset ι) (m : ι → A), x = ∑ a ∈ s, b a • inc (m a))
    (hinj : ∀ (s : Finset ι) (m : ι → A), ∑ a ∈ s, b a • inc (m a) = 0 → ∀ a ∈ s, m a = 0) :
    ∃ S : Comp O b A A', S.inc = inc := by sorry
