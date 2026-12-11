-- Prove2me | Theorems.hex_34.hex_41.Thm_GlobalTheory_CompanLocP_mem_locP
-- name    : GlobalTheory.CompanLocP.mem_locP
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T16:37:12.549257+00:00
-- url     : https://prove2.me/theorems/3441a3f2-de8c-5362-b641-15719351ff87
-- title:
--   Compan Loc P: mem loc P
-- statement:
--   The Compan Loc P construction uses the mem loc P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrimeLocalizationCompanionLatticeEqOfLocalizatio.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PrimeLocalizationCompanionLatticeEqOfLocalizatio.lean#L15-L16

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

theorem GlobalTheory.CompanLocP.mem_locP (p : Ideal R) [p.IsPrime] (M : Submodule R W) (x : W) :
    x ∈ Formalism.HermitianLatticesTheory.localization₂ p M ↔ ∃ s ∈ p.primeCompl, s • x ∈ M := by sorry
