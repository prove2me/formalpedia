-- Prove2me | Theorems.hex_3c.hex_64.Thm_GroundTheory_Automorphic_Anisotropic_coords_symm_baseMap
-- name    : GroundTheory.Automorphic.Anisotropic.coords_symm_baseMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:42:16.683196+00:00
-- url     : https://prove2.me/theorems/3c64702b-0b19-5bed-8e12-59567392cd03
-- title:
--   Anisotropic: coords symm base Map
-- statement:
--   The Anisotropic construction uses the coords symm base Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicDivision.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicDivision.lean#L38-L41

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
variable {A : Type*} [Ring A] [Algebra K A] (b : Basis κ K A)
variable (R : Type*) [CommRing R] [Algebra K R] {R' : Type*} [CommRing R'] [Algebra K R']
variable {R}

theorem GroundTheory.Automorphic.Anisotropic.coords_symm_baseMap (f : R →ₐ[K] R') (y : κ → R) :
    (coords b R').symm (f ∘ y) = baseMap f ((coords b R).symm y) := by sorry
