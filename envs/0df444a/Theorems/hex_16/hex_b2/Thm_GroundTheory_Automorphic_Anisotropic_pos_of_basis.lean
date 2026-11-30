-- Prove2me | Theorems.hex_16.hex_b2.Thm_GroundTheory_Automorphic_Anisotropic_pos_of_basis
-- name    : GroundTheory.Automorphic.Anisotropic.pos_of_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:53:22.620427+00:00
-- url     : https://prove2.me/theorems/16b22f62-72d1-4a07-acc3-9fc9debfd8c8
-- title:
--   Anisotropic: pos of basis
-- statement:
--   The Anisotropic construction uses the pos of basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicDivision.lean#L110-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicDivision.lean#L110-L113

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

theorem GroundTheory.Automorphic.Anisotropic.pos_of_basis (b' : Basis (Fin d) K D) : 0 < d := by sorry
