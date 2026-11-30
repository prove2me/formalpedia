-- Prove2me | Theorems.hex_20.hex_59.Thm_GlobalTheory_T_schrodinger_model_selfDual_lattice
-- name    : GlobalTheory.T.schrodinger_model_selfDual_lattice
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T20:56:32.735798+00:00
-- url     : https://prove2.me/theorems/2059e736-c886-4870-a9fd-c14b4395693b
-- title:
--   T: schrodinger model self Dual lattice
-- statement:
--   The T construction uses the schrodinger model self Dual lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/ExistsStdStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/ExistsStdStatement.lean#L6-L7

import Mathlib
import Definitions.hex_75.hex_58.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ExistsStd
import Definitions.hex_8a.hex_9a.Def_Development_AutomorphicSpectrum_Definitions_MembershipCriteria_GoodChar
import Definitions.hex_12.hex_65.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ExistsStdStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.VacLoc GlobalTheory.CompanionTheory.FinHeis GlobalTheory.WeilM MeasureTheory Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.schrodinger_model_selfDual_lattice : ∀ {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [LocallyCompactSpace R] [T2Space R] [Invertible (2 : R)] (ψ : AddChar R ℂ) (O : Subring R) (u : Rˣ) {W : Type} [AddCommGroup W] [Module R W] {B : W → W → R} {κ : Type} [Fintype κ] (d : Darboux B κ) (μ : @Measure (κ → R) (borel _)) (S : Sys W (SB (κ → R))), GoodChar ψ O u → IsModel ψ d μ S → ∃ (Γ : AddSubgroup W) (al : W → ℂ) (φ : SB (κ → R)), SelfDual S Γ ∧ IsSemi S al Γ ∧ Law S al Γ φ ∧ Cyclic S φ ∧ φ ≠ 0 := by sorry
