-- Prove2me | Theorems.hex_41.hex_39.Thm_GlobalTheory_KummerStep_kummer_step
-- name    : GlobalTheory.KummerStep.kummer_step
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:00:23.354269+00:00
-- url     : https://prove2.me/theorems/4139ac2f-13c1-4572-8745-99b093cfaa14
-- title:
--   Kummer Step: kummer step
-- statement:
--   The Kummer Step construction uses the kummer step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PicardTorsionTrivialOfTorsorsHaveSections.lean#L37-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PicardTorsionTrivialOfTorsorsHaveSections.lean#L37-L52

import Mathlib
import Definitions.hex_ec.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapEqMk
import Definitions.hex_e2.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerAlgebraFiniteProjectiveFaithfullyFlatStatement
import Definitions.hex_16.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerAlgebraZmodTorsorBijectiveStatement
import Definitions.hex_63.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMultilinearFormOfPicTorsionStatement
import Definitions.hex_27.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicardTorsionTrivialOfTorsorsHaveSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KummerStep
open GlobalTheory.KummerAlg

theorem GlobalTheory.KummerStep.kummer_step : ∀ (B : Type) [CommRing B] (q : ℕ), 0 < q → IsUnit (q : B) →
    (∃ ζ : B, ζ ^ q = 1 ∧ ∀ k : ℕ, 0 < k → k < q → IsUnit (1 - ζ ^ k)) →
    (∀ (D : Type) [CommRing D] [Algebra B D], Module.Finite B D → Module.Projective B D →
      Module.FaithfullyFlat B D → ∀ act : Multiplicative (ZMod q) →* (D ≃ₐ[B] D),
      Function.Bijective (Algebra.TensorProduct.productMap
        (Pi.algHom B (fun _ : Multiplicative (ZMod q) => D) (fun _ => AlgHom.id B D))
        (Pi.algHom B (fun _ : Multiplicative (ZMod q) => D) (fun g => (act g).toAlgHom))) → Nonempty (D →ₐ[B] B)) →
    ∀ c : CommRing.Pic B, c ^ q = 1 → c = 1 := by sorry
