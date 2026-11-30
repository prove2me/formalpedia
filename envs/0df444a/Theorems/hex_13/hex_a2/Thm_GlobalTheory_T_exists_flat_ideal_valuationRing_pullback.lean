-- Prove2me | Theorems.hex_13.hex_a2.Thm_GlobalTheory_T_exists_flat_ideal_valuationRing_pullback
-- name    : GlobalTheory.T.exists_flat_ideal_valuationRing_pullback
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:22:18.849022+00:00
-- url     : https://prove2.me/theorems/13a23972-388d-4bc7-b9ad-7c53c8b35e1d
-- title:
--   T: exists flat ideal valuation Ring pullback
-- statement:
--   The T construction uses the exists flat ideal valuation Ring pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFlatIdealValuationRingPullbackStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFlatIdealValuationRingPullbackStatement.lean#L7-L8

import Mathlib
import Definitions.hex_7d.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlatIdealValuationRingPullback
import Mathlib
import Definitions.hex_80.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsAlt
import Definitions.hex_e4.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlatIdealValuationRingPullbackStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_flat_ideal_valuationRing_pullback : ∀ (V K : Type) [CommRing V] [IsDomain V] [ValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K] (X X' : Scheme.{0}) [IsAffine X] [IsAffine X'] (p : X ⟶ Spec (CommRingCat.of V)) (p' : X' ⟶ Spec (CommRingCat.of K)) (b : X' ⟶ X), IsPullback b p' p (Spec.map (CommRingCat.ofHom (algebraMap V K))) → ∀ I : Ideal Γ(X', ⊤), ∃ J : Ideal Γ(X, ⊤), ((Ideal.Quotient.mk J).comp (p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of V)).inv.hom)).Flat ∧ Ideal.map b.appTop.hom J = I := by sorry
