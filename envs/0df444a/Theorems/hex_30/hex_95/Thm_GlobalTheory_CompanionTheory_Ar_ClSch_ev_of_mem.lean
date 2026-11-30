-- Prove2me | Theorems.hex_30.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_ClSch_ev_of_mem
-- name    : GlobalTheory.CompanionTheory.Ar.ClSch.ev_of_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:10:41.80643+00:00
-- url     : https://prove2.me/theorems/3095d9ab-d0b9-444a-ba0b-c9e89a5c2559
-- title:
--   Cl Sch: ev of mem
-- statement:
--   The Cl Sch construction uses the ev of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsProperIntegralModel.lean#L137-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsProperIntegralModel.lean#L137-L140

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_d5.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsProperIntegralModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ClSch
open Polynomial HomogeneousLocalization
variable {Ω : Type} [Field Ω] {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω}

theorem GlobalTheory.CompanionTheory.Ar.ClSch.ev_of_mem {n : ℕ} {f : rees o x} (hf : f ∈ grading o x n) :
    ev f = (f : Polynomial Ω).coeff n := by sorry
