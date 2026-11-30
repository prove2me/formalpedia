-- Prove2me | Theorems.hex_36.hex_94.Thm_GlobalTheory_Proof_dvr_of_reflects_facts_dvr_of_reflects
-- name    : GlobalTheory.Proof.dvr_of_reflects_facts.dvr_of_reflects
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:23:54.484962+00:00
-- url     : https://prove2.me/theorems/36940fa0-6353-5616-942a-01330d8236c5
-- title:
--   dvr of reflects facts: dvr of reflects
-- statement:
--   The dvr of reflects facts construction uses the dvr of reflects property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SameCharacterCommonExtension.lean#L8-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SameCharacterCommonExtension.lean#L8-L23

import Mathlib
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_LatticeConditions
import Definitions.hex_9c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CrystallineCocycleTransportConjugation
import Definitions.hex_48.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SameCharacterCommonExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.LatticeConditions
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.dvr_of_reflects_facts

theorem GlobalTheory.Proof.dvr_of_reflects_facts.dvr_of_reflects {O A : Type} [CommRing O] [IsDomain O] [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] (g : O →+* A) (hg : Function.Injective g)
    (hd : ∀ x y, g x ∣ g y → x ∣ y) (t : O) (ht0 : t ≠ 0) (ht : ¬ IsUnit t) :
    IsDiscreteValuationRing O := by sorry
