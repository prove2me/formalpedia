-- Prove2me | Theorems.hex_42.hex_9b.Thm_GlobalTheory_TwU_RatNorm_norm_twG
-- name    : GlobalTheory.TwU.RatNorm.norm_twG
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:14:22.043971+00:00
-- url     : https://prove2.me/theorems/429b7c5d-d040-5e09-93db-0558bae41544
-- title:
--   Rat Norm: norm tw G
-- statement:
--   The Rat Norm construction uses the norm tw G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormLamCTypeNormOne.lean#L45-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormLamCTypeNormOne.lean#L45-L50

import Mathlib
import Definitions.hex_31.hex_31.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SameOffRefl
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_1e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormLamCTypeNormOne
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

theorem GlobalTheory.TwU.RatNorm.norm_twG (X : Sys p) (E : CEmb X.G) (v : X.Pl) (s : Fin (X.G.P.n' v)) {y : X.G.P.Qq v} (hy : y ≠ 0) :
    ‖twG X E v s y‖ = ‖(p : ℂ_[p])‖ ^ ordP (X.G.P.W v) p y := by sorry
