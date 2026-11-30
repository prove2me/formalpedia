-- Prove2me | Theorems.hex_11.hex_b5.Thm_GlobalTheory_SpecWidePullback_specHomEquiv_symm_comp
-- name    : GlobalTheory.SpecWidePullback.specHomEquiv_symm_comp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:02:35.389439+00:00
-- url     : https://prove2.me/theorems/11b57ddb-2ace-4b34-8f30-e9d01d928d71
-- title:
--   Spec Wide Pullback: spec Hom Equiv symm comp
-- statement:
--   The Spec Wide Pullback construction uses the spec Hom Equiv symm comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecWidePushoutIsoWidePullbackYoneda.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpecWidePushoutIsoWidePullbackYoneda.lean#L18-L20

import Mathlib
import Definitions.hex_5f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecWidePushoutIsoWidePullbackYoneda
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.SpecWidePullback

theorem GlobalTheory.SpecWidePullback.specHomEquiv_symm_comp (X : Scheme.{0}) {R R' : CommRingCat.{0}} (y : X ⟶ Spec R) (ψ : R' ⟶ R) :
    (specHomEquiv X R').symm (y ≫ Spec.map ψ) = ψ ≫ (specHomEquiv X R).symm y := by sorry
