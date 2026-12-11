-- Prove2me | Theorems.hex_00.hex_b0.Thm_GlobalTheory_CompanLocP_le_locP
-- name    : GlobalTheory.CompanLocP.le_locP
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T16:45:49.252489+00:00
-- url     : https://prove2.me/theorems/00b0d3bc-1a0c-575d-acf6-f5f87c0e7d1b
-- title:
--   Compan Loc P: le loc P
-- statement:
--   The Compan Loc P construction uses the le loc P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrimeLocalizationCompanionLatticeEqOfLocalizatio.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrimeLocalizationCompanionLatticeEqOfLocalizatio.lean#L18-L19

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_42.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimeLocalizationCompanionLatticeEqOfLocalizatio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat
open Formalism.UG (bc prV)
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanLocP
variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]

theorem GlobalTheory.CompanLocP.le_locP (p : Ideal R) [p.IsPrime] (M : Submodule R W) : M ≤ Formalism.HermitianLatticesTheory.localization₂ p M := by sorry
