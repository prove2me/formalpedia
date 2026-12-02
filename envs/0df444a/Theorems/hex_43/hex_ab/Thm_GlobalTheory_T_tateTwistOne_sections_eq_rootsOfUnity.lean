-- Prove2me | Theorems.hex_43.hex_ab.Thm_GlobalTheory_T_tateTwistOne_sections_eq_rootsOfUnity
-- name    : GlobalTheory.T.tateTwistOne_sections_eq_rootsOfUnity
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T14:13:31.338071+00:00
-- url     : https://prove2.me/theorems/43ab8046-b896-509e-82c1-118342b433ac
-- title:
--   T: tate Twist One sections eq roots Of Unity
-- statement:
--   The T construction uses the tate Twist One sections eq roots Of Unity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistOneSectionsEqRootsOfUnityStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistOneSectionsEqRootsOfUnityStatement.lean#L7-L8

import Mathlib
import Definitions.hex_46.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistOneSectionsEqRootsOfUnity
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_ae.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistOneSectionsEqRootsOfUnityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.tateTwistOne_sections_eq_rootsOfUnity : ∀ (q : ℕ) [NeZero q], ∃ e : ∀ (C : Type) [CommRing C], IsUnit (q : C) → (onRings (tw q 1)).obj (CommRingCat.of C) ≃+ Additive (rootsOfUnity q C), ∀ (C D : Type) [CommRing C] [CommRing D] (φ : C →+* D) (hC : IsUnit (q : C)) (hD : IsUnit (q : D)) (x : (onRings (tw q 1)).obj (CommRingCat.of C)), ((Additive.toMul (e D hD (((onRings (tw q 1)).map (CommRingCat.ofHom φ)).hom x)) : rootsOfUnity q D) : Dˣ) = Units.map φ.toMonoidHom ((Additive.toMul (e C hC x) : rootsOfUnity q C) : Cˣ) := by sorry
