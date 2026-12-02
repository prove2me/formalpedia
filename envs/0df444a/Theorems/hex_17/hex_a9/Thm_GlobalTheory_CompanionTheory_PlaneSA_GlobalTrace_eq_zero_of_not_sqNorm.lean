-- Prove2me | Theorems.hex_17.hex_a9.Thm_GlobalTheory_CompanionTheory_PlaneSA_GlobalTrace_eq_zero_of_not_sqNorm
-- name    : GlobalTheory.CompanionTheory.PlaneSA.GlobalTrace.eq_zero_of_not_sqNorm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:10:57.135474+00:00
-- url     : https://prove2.me/theorems/17a94623-ce50-5ce0-8f3f-93a4f7df826d
-- title:
--   Global Trace: eq zero of not sq Norm
-- statement:
--   The Global Trace construction uses the eq zero of not sq Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HassePrincipleNormTrace.lean#L15-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HassePrincipleNormTrace.lean#L15-L46

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_ce.hex_b4.Def_GroundTheory_AutomorphicForms_HermitianBinaryValues
import Definitions.hex_e3.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HassePrincipleNormTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open GroundTheory.Automorphic GroundTheory.Global
open scoped TensorProduct Quaternion
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.GlobalTrace

theorem GlobalTheory.CompanionTheory.PlaneSA.GlobalTrace.eq_zero_of_not_sqNorm {K : Type} [Field K] (h2 : (2 : K) ≠ 0) {d β : K} (hd0 : d ≠ 0)
    (h : ¬ SqNorm d β) {a b c e : K}
    (hz : (a ^ 2 - d * b ^ 2) - β * (c ^ 2 - d * e ^ 2) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0 := by sorry
