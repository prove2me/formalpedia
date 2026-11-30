-- Prove2me | Theorems.hex_1e.hex_f1.Thm_GroundTheory_Automorphic_SchurOrthogonality_isInvInvariant_of_isMulRightInvariant
-- name    : GroundTheory.Automorphic.SchurOrthogonality.isInvInvariant_of_isMulRightInvariant
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:16:09.716273+00:00
-- url     : https://prove2.me/theorems/1ef15d25-80c0-4610-a362-f6ccf1c7c99d
-- title:
--   Schur Orthogonality: is Inv Invariant of is Mul Right Invariant
-- statement:
--   The Schur Orthogonality construction uses the is Inv Invariant of is Mul Right Invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L72-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SchurOrthogonality.lean#L72-L99

import Mathlib
import Definitions.hex_f6.hex_23.Def_GroundTheory_AutomorphicForms_SmoothRepContragredient
import Definitions.hex_69.hex_7e.Def_GroundTheory_AutomorphicForms_SmoothRepSchur
import Definitions.hex_35.hex_7c.Def_GroundTheory_AutomorphicForms_HeckeAlgebra
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_bc.hex_fb.Def_GroundTheory_AutomorphicForms_SchurOrthogonality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.SchurOrthogonality
open MeasureTheory Topology Set Function ComplexConjugate

theorem GroundTheory.Automorphic.SchurOrthogonality.isInvInvariant_of_isMulRightInvariant {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [SecondCountableTopology G] (Z : Subgroup G) [Z.Normal] [MeasurableSpace (G ⧸ Z)]
    [BorelSpace (G ⧸ Z)] (ν : Measure (G ⧸ Z)) [ν.IsHaarMeasure] [ν.IsMulRightInvariant] :
    ν.IsInvInvariant := by sorry
