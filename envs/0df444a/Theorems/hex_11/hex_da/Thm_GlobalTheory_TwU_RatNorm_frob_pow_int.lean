-- Prove2me | Theorems.hex_11.hex_da.Thm_GlobalTheory_TwU_RatNorm_frob_pow_int
-- name    : GlobalTheory.TwU.RatNorm.frob_pow_int
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:13:25.160782+00:00
-- url     : https://prove2.me/theorems/11daa4a1-8a80-5d7b-9553-b2d3ce351023
-- title:
--   Rat Norm: frob pow int
-- statement:
--   The Rat Norm construction uses the frob pow int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormLamCTypeNormOne.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormLamCTypeNormOne.lean#L13-L23

import Mathlib
import Definitions.hex_31.hex_31.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SameOffRefl
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_1e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormLamCTypeNormOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.RatNorm
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F GlobalTheory.TwU TensorProduct
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.TwU.RatNorm.frob_pow_int (X : Sys p) (v : X.Pl) (k : ℕ) (x : X.G.P.W v) :
    ∃ y : X.G.P.W v, (X.G.P.σ v ^ k) (algebraMap _ _ x) = algebraMap _ _ y := by sorry
