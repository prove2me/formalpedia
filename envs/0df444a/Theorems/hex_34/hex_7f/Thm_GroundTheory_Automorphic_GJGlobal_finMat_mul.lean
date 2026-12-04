-- Prove2me | Theorems.hex_34.hex_7f.Thm_GroundTheory_Automorphic_GJGlobal_finMat_mul
-- name    : GroundTheory.Automorphic.GJGlobal.finMat_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:13:51.282437+00:00
-- url     : https://prove2.me/theorems/347f6206-531a-5c19-aeb0-1a1e1c57a1f5
-- title:
--   GJGlobal: fin Mat mul
-- statement:
--   The GJGlobal construction uses the fin Mat mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLattice.lean#L256-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalLattice.lean#L256-L257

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

theorem GroundTheory.Automorphic.GJGlobal.finMat_mul (X Y : Matrix (Fin n) (Fin n) 𝔸[K]) : finMat (X * Y) = finMat X * finMat Y := by sorry
