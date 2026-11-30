-- Prove2me | Theorems.hex_47.hex_9c.Thm_P2M_GroundTheory_Automorphic_Anisotropic_isUnit_of_ne_zero__52b683628c92
-- name    : P2M_GroundTheory_Automorphic_Anisotropic_isUnit_of_ne_zero__52b683628c92
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:15:25.870128+00:00
-- url     : https://prove2.me/theorems/479cba0a-01bc-5ec8-98e2-63a493ee410c
-- title:
--   P2 M Ground Theory Automorphic Anisotropic is Unit of ne zero  52b683628c92: P2 M Ground Theory Automorphic Anisotropic is Unit of ne zero  52b683628c92
-- statement:
--   The P2 M Ground Theory Automorphic Anisotropic is Unit of ne zero  52b683628c92 construction uses the P2 M Ground Theory Automorphic Anisotropic is Unit of ne zero  52b683628c92 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicDivision.lean#L98-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicDivision.lean#L98-L102

import Mathlib
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AnisotropicRestrict
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_3c.hex_74.Def_GroundTheory_AutomorphicForms_AnisotropicDivision
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Module Matrix TensorProduct NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Anisotropic
variable {K : Type*} [Field K] {κ : Type*} [Fintype κ] [DecidableEq κ]
variable [NumberField K] {D : Type*} [DivisionRing D] [Algebra K D] {d : ℕ} (b : Basis (Fin d) K D)

theorem P2M_GroundTheory_Automorphic_Anisotropic_isUnit_of_ne_zero__52b683628c92 {ξ : K ⊗[K] D} (h : ξ ≠ 0) : IsUnit ξ := by sorry

alias «GroundTheory».«Automorphic».«Anisotropic».«isUnit_of_ne_zero'» := P2M_GroundTheory_Automorphic_Anisotropic_isUnit_of_ne_zero__52b683628c92
