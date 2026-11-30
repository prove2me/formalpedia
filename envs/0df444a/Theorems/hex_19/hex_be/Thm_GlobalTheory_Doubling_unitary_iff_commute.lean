-- Prove2me | Theorems.hex_19.hex_be.Thm_GlobalTheory_Doubling_unitary_iff_commute
-- name    : GlobalTheory.Doubling.unitary_iff_commute
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:10:09.103302+00:00
-- url     : https://prove2.me/theorems/19bec366-1ce3-50bb-a9d1-4780e70e41d8
-- title:
--   Doubling: unitary iff commute
-- statement:
--   The Doubling construction uses the unitary iff commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StabiliserEqCentraliserCartan.lean#L65-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StabiliserEqCentraliserCartan.lean#L65-L102

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_1f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisAdaptedToCartanInvolution
import Definitions.hex_d8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StabiliserEqCentraliserCartan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Doubling
open scoped TensorProduct Matrix ComplexOrder
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.IndefR.Datum (IsCartanInv InfFam compAt)
open Formalism.MainNotions.StandardLattice (infMat)
variable {n : ℕ} {G b c d : Matrix (Fin n) (Fin n) ℂ}

theorem GlobalTheory.Doubling.unitary_iff_commute (hbc : b * c = 1) (h : bᴴ * G * b = d) (hd : d * d = 1)
    {g : Matrix (Fin n) (Fin n) ℂ} (hg : gᴴ * G * g = G) :
    (c * g * b)ᴴ * (c * g * b) = 1 ↔ Commute g (b * bᴴ * G) := by sorry
