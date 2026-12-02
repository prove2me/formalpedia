-- Prove2me | Theorems.hex_23.hex_c0.Thm_GroundTheory_Automorphic_exists_sq_of_isComplex
-- name    : GroundTheory.Automorphic.exists_sq_of_isComplex
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T12:51:58.872164+00:00
-- url     : https://prove2.me/theorems/23c02828-08f0-5698-86f6-9782bdaeb347
-- title:
--   Automorphic: exists sq of is Complex
-- statement:
--   The Automorphic construction uses the exists sq of is Complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianBinaryValues.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianBinaryValues.lean#L31-L34

import Mathlib
import Definitions.hex_25.hex_45.Def_GroundTheory_AutomorphicForms_HermitianLocalSplit
import Definitions.hex_45.hex_16.Def_GroundTheory_GlobalFields_Adele_WeakApprox
import Definitions.hex_16.hex_90.Def_GroundTheory_GlobalFields_Adele_BaseChange_FiniteMap
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_ce.hex_b4.Def_GroundTheory_AutomorphicForms_HermitianBinaryValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open NumberField IsDedekindDomain GroundTheory.Global Filter
open NumberField.InfinitePlace.Completion
variable {K : Type*} [Field K] {v : InfinitePlace K}

theorem GroundTheory.Automorphic.exists_sq_of_isComplex (hv : v.IsComplex) (x : v.Completion) : ∃ r, r ^ 2 = x := by sorry
