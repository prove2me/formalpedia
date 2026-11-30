-- Prove2me | Theorems.hex_08.hex_05.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ProjectiveSpaceOverSpec_isStrictHenselisation_real_complex
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.isStrictHenselisation_real_complex
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:10:40.360151+00:00
-- url     : https://prove2.me/theorems/0805cee7-218e-4a09-bb19-2340e7844f20
-- title:
--   Projective Space Over Spec: is Strict Henselisation real complex
-- statement:
--   The Projective Space Over Spec construction uses the is Strict Henselisation real complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/CMModuli/ProjectiveSpaceOverSpec.lean#L48-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/CMModuli/ProjectiveSpaceOverSpec.lean#L48-L60

import Mathlib
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry IsLocalRing
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec
attribute [local instance] MvPolynomial.gradedAlgebra

theorem GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.isStrictHenselisation_real_complex : IsStrictHenselisation (algebraMap ℝ ℂ) := by sorry
