-- Prove2me | Theorems.hex_32.hex_13.Thm_GlobalTheory_HilbAff_kappa_apply_eq
-- name    : GlobalTheory.HilbAff.kappa_apply_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:55:32.823853+00:00
-- url     : https://prove2.me/theorems/3213c1cb-b38b-54da-8acb-3bcc01766bea
-- title:
--   Hilb Aff: kappa apply eq
-- statement:
--   The Hilb Aff construction uses the kappa apply eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaApplyEq.lean#L56-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KappaApplyEq.lean#L56-L72

import Mathlib
import Definitions.hex_56.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfSecAlgTop
import Definitions.hex_27.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaApplyEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
open GlobalTheory GlobalTheory.HilbAff
variable (A B : Type) [CommRing A] [CommRing B] [Algebra A B]

theorem GlobalTheory.HilbAff.kappa_apply_eq {T : Scheme.{0}} (g : T ⟶ Spec (CommRingCat.of A))
    (I : (pullback (str A B) g).IdealSheafData) (U : T.Opens) (x : letI := (secAlg A g U).toAlgebra; Γ(T, U) ⊗[A] B) :
    kappa A B g I U x =
      (I.subschemeι.app ((pullback.snd (str A B) g) ⁻¹ᵁ U)).hom (theta A B g U x) := by sorry
