-- Prove2me | Theorems.hex_07.hex_f4.Thm_GlobalTheory_T_isCptGen_residue_field_generic
-- name    : GlobalTheory.T.isCptGen_residue_field_generic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:27:48.014256+00:00
-- url     : https://prove2.me/theorems/07f4a759-51c8-4871-a6cd-1f2cb0dfdcf5
-- title:
--   T: is Cpt Gen residue field generic
-- statement:
--   The T construction uses the is Cpt Gen residue field generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsCptGenResidueFieldGenericStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/IsCptGenResidueFieldGenericStatement.lean#L7-L8

import Mathlib
import Definitions.hex_40.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsCptGenResidueFieldGeneric
import Mathlib
import Definitions.hex_ef.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCptGen
import Definitions.hex_c0.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsCptGenResidueFieldGenericStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isCptGen_residue_field_generic : ∀ (X : Scheme.{0}), (∀ x : X, IsDomain (X.presheaf.stalk x)) → ∀ x : X, (∀ y : X, y ⤳ x → y = x) → IsCptGen (Ω := X.residueField x) (X.fromSpecResidueField x) := by sorry
