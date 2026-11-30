-- Prove2me | Theorems.hex_0c.hex_97.Thm_GlobalTheory_affineSpace_over_integral_affine_open_smooth_integral_normal
-- name    : GlobalTheory.affineSpace_over_integral_affine_open_smooth_integral_normal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:13:21.690049+00:00
-- url     : https://prove2.me/theorems/0c975aa5-9e63-4739-8e58-742d8fe11849
-- title:
--   Global Theory: affine Space over integral affine open smooth integral normal
-- statement:
--   The Global Theory construction uses the affine Space over integral affine open smooth integral normal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineSpaceSmoothNormal.lean#L29-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffineSpaceSmoothNormal.lean#L29-L44

import Mathlib
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_d8.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineSpaceSmoothNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open GlobalTheory

theorem GlobalTheory.affineSpace_over_integral_affine_open_smooth_integral_normal :
    ∀ (X : Scheme.{0}) (K : Type) [Field K] (s : X ⟶ Spec (.of K)), Smooth s →
    ∀ (V : X.Opens), IsAffineOpen V → IsIntegral V.toScheme → ∀ (ι : Type) [Finite ι],
    Smooth ((𝔸(ι; V.toScheme) ↘ V.toScheme) ≫ V.ι) ∧
    LocallyOfFiniteType ((𝔸(ι; V.toScheme) ↘ V.toScheme) ≫ V.ι) ∧
    IsIntegral 𝔸(ι; V.toScheme) ∧
    ∀ t : 𝔸(ι; V.toScheme), IsIntegrallyClosed (𝔸(ι; V.toScheme).presheaf.stalk t) := by sorry
