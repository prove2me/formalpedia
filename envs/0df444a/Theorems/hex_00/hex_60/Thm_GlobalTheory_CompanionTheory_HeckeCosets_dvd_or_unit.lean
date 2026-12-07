-- Prove2me | Theorems.hex_00.hex_60.Thm_GlobalTheory_CompanionTheory_HeckeCosets_dvd_or_unit
-- name    : GlobalTheory.CompanionTheory.HeckeCosets.dvd_or_unit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:13:20.176092+00:00
-- url     : https://prove2.me/theorems/00603d53-9b4f-534a-84e5-1aa12d957cdb
-- title:
--   Hecke Cosets: dvd or unit
-- statement:
--   The Hecke Cosets construction uses the dvd or unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeCosetRepresentatives.lean#L34-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeCosetRepresentatives.lean#L34-L45

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1b.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCosetRepresentatives
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeCosets
open Ad3 Ad3.R
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.HeckeCosets.dvd_or_unit {p y : F} (hp : p ≠ 0) (hp1 : ord p = 1) (hy : y ∈ 𝒪[F]) :
    p⁻¹ * y ∈ 𝒪[F] ∨ (y ≠ 0 ∧ y⁻¹ ∈ 𝒪[F]) := by sorry
