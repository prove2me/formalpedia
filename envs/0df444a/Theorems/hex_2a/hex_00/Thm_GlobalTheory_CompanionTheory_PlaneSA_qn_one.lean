-- Prove2me | Theorems.hex_2a.hex_00.Thm_GlobalTheory_CompanionTheory_PlaneSA_qn_one
-- name    : GlobalTheory.CompanionTheory.PlaneSA.qn_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:55:11.263064+00:00
-- url     : https://prove2.me/theorems/2a00becd-4752-5e3a-8472-9efeed3f5f7d
-- title:
--   Plane SA: qn one
-- statement:
--   The Plane SA construction uses the qn one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianPlaneStrongApprox.lean#L213-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HermitianPlaneStrongApprox.lean#L213-L213

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA
variable {F : Type} [Field F] {d β : F} {R : Type} [CommRing R] [Algebra F R]

theorem GlobalTheory.CompanionTheory.PlaneSA.qn_one : qn (1 : Q d β R) = 1 := by sorry
