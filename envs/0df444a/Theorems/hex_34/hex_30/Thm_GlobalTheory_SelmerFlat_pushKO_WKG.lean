-- Prove2me | Theorems.hex_34.hex_30.Thm_GlobalTheory_SelmerFlat_pushKO_WKG
-- name    : GlobalTheory.SelmerFlat.pushKO_WKG
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:50:03.303576+00:00
-- url     : https://prove2.me/theorems/34307bdc-6efc-5a10-8ac5-b1c74d3c5570
-- title:
--   Selmer Flat: push KO WKG
-- statement:
--   The Selmer Flat construction uses the push KO WKG property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TypeChangeInjectiveCoefficients.lean#L447-L457
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TypeChangeInjectiveCoefficients.lean#L447-L457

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
variable {O O' : Type} [CommRing O] [IsDomain O] [CommRing O'] [IsDomain O']

theorem GlobalTheory.SelmerFlat.pushKO_WKG (g : O →+* O') (hg : Function.Injective g) {Γ : Type} [Group Γ] {k : ℕ}
    (M : Γ →* Matrix (Fin k) (Fin k) O) (M' : Γ →* Matrix (Fin k) (Fin k) O')
    (h : ∀ γ, M' γ = (M γ).map g) (γ : Γ) (x : KOG O k) :
    pushKO g hg k (WKG M γ x) = WKG M' γ (pushKO g hg k x) := by sorry
