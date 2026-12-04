-- Prove2me | Theorems.hex_28.hex_ca.Thm_GroundTheory_Automorphic_GJGlobal_isInBox_smul_iff
-- name    : GroundTheory.Automorphic.GJGlobal.isInBox_smul_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:13:40.924168+00:00
-- url     : https://prove2.me/theorems/28ca6b2e-cfbd-518c-ae97-5635b00267da
-- title:
--   GJGlobal: is In Box smul iff
-- statement:
--   The GJGlobal construction uses the is In Box smul iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLattice.lean#L458-L462
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLattice.lean#L458-L462

import Mathlib
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K]
variable {n : ℕ}
variable {n : ℕ}

theorem GroundTheory.Automorphic.GJGlobal.isInBox_smul_iff {a : 𝔸[K]} (ha : a.2 = 1) (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (X : Matrix (Fin n) (Fin n) 𝔸[K]) : IsInBox I (a • X) ↔ IsInBox I X := by sorry
