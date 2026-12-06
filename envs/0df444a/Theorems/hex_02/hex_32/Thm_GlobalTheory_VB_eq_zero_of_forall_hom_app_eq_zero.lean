-- Prove2me | Theorems.hex_02.hex_32.Thm_GlobalTheory_VB_eq_zero_of_forall_hom_app_eq_zero
-- name    : GlobalTheory.VB.eq_zero_of_forall_hom_app_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:49:29.202032+00:00
-- url     : https://prove2.me/theorems/02325f44-ead8-5ae7-ab5c-58f8c09caefa
-- title:
--   VB: eq zero of forall hom app eq zero
-- statement:
--   The VB construction uses the eq zero of forall hom app eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineVectorBundleSectionSeparation.lean#L12-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineVectorBundleSectionSeparation.lean#L12-L50

import Mathlib
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_e8.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBidualNaturalityDualSheafTranspose
import Definitions.hex_df.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineVectorBundleSectionSeparation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open GlobalTheory GlobalTheory.VB
set_option autoImplicit false
open GlobalTheory.Twist (resM resM_resM)

theorem GlobalTheory.VB.eq_zero_of_forall_hom_app_eq_zero (X : Scheme.{0}) [IsAffine X] (F : X.Modules) (r : ℕ)
    (hF : GlobalTheory.VB.IsVB F r) (z : Γ(F, ⊤))
    (H : ∀ L : F ⟶ GlobalTheory.structureModule X, L.app ⊤ z = 0) : z = 0 := by sorry
