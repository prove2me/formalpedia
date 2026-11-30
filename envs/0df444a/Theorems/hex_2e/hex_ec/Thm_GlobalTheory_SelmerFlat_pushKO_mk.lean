-- Prove2me | Theorems.hex_2e.hex_ec.Thm_GlobalTheory_SelmerFlat_pushKO_mk
-- name    : GlobalTheory.SelmerFlat.pushKO_mk
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:16:49.598091+00:00
-- url     : https://prove2.me/theorems/2eec9a8a-8557-50b4-ac19-bcfe026426b6
-- title:
--   Selmer Flat: push KO mk
-- statement:
--   The Selmer Flat construction uses the push KO mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TypeChangeInjectiveCoefficients.lean#L436-L437
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TypeChangeInjectiveCoefficients.lean#L436-L437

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

theorem GlobalTheory.SelmerFlat.pushKO_mk (g : O →+* O') (hg : Function.Injective g) {k : ℕ} (v : Fin k → FractionRing O) :
    pushKO g hg k (Submodule.Quotient.mk v) = Submodule.Quotient.mk fun j => fracMap g hg (v j) := by sorry
