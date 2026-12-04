-- Prove2me | Theorems.hex_00.hex_4d.Thm_GroundTheory_Automorphic_MultiplicityOne_uN_colX_mul_uN_colX_of_lt
-- name    : GroundTheory.Automorphic.MultiplicityOne.uN_colX_mul_uN_colX_of_lt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:06.317543+00:00
-- url     : https://prove2.me/theorems/004dea67-0dbb-5a5e-8fa4-b1d13dad4193
-- title:
--   Multiplicity One: u N col X mul u N col X of lt
-- statement:
--   The Multiplicity One construction uses the u N col X mul u N col X of lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/Equivariance.lean#L22-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MultiplicityOne/Equivariance.lean#L22-L68

import Mathlib
import Definitions.hex_a2.hex_d4.Def_GroundTheory_AutomorphicForms_MultiplicityOne_NormOne
import Definitions.hex_31.hex_4c.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Equivariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding MeasureTheory Topology Set Filter IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.MultiplicityOne
open AutomorphicForm FourierWhittaker
variable {n : ℕ} {R : Type*} [CommRing R]

theorem GroundTheory.Automorphic.MultiplicityOne.uN_colX_mul_uN_colX_of_lt {k j : ℕ} (hkj : k < j) (x : Fin k → R) (y : Fin j → R) :
    uN (colX (n := n) k x) * uN (colX j y) = uN (colX j (colShift hkj x y)) := by sorry
