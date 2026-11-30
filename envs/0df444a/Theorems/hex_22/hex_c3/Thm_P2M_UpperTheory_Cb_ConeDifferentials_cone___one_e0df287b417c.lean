-- Prove2me | Theorems.hex_22.hex_c3.Thm_P2M_UpperTheory_Cb_ConeDifferentials_cone___one_e0df287b417c
-- name    : P2M_UpperTheory_Cb_ConeDifferentials_cone___one_e0df287b417c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:58:48.027844+00:00
-- url     : https://prove2.me/theorems/22c34b46-336c-579b-9f35-82f432603fe9
-- title:
--   P2 M Upper Theory Cb Cone Differentials cone   one e0df287b417c: P2 M Upper Theory Cb Cone Differentials cone   one e0df287b417c
-- statement:
--   The P2 M Upper Theory Cb Cone Differentials cone   one e0df287b417c construction uses the P2 M Upper Theory Cb Cone Differentials cone   one e0df287b417c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L79-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/HocolimAugmentationInjectiveOfPurityInputs.lean#L79-L84

import Mathlib
import Definitions.hex_83.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugInjPf
import Definitions.hex_3a.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_HocolimAugmentationInjectiveOfPurityInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.CohomologicalPurity.TubeCut
open UpperTheory UpperTheory.Cb UpperTheory.Cb.ConeDifferentials
variable {R : Type} [CommRing R]
variable {J : Type} [Preorder J] (Z : J ⥤ PSh)

theorem P2M_UpperTheory_Cb_ConeDifferentials_cone___one_e0df287b417c {T : Scheme.{0}ᵒᵖ} (x : Sx (hoc Z) 0 T) (e : (Z.flip.obj T).Elements)
    (φ : e ⟶ (ch Z x).obj 0) : ((hoc Z).δ 1).app T (cone Z x e φ) = pt Z e := by sorry

alias «UpperTheory».«Cb».«ConeDifferentials».«cone_δ_one» := P2M_UpperTheory_Cb_ConeDifferentials_cone___one_e0df287b417c
