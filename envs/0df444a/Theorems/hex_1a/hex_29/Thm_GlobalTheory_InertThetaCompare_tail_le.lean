-- Prove2me | Theorems.hex_1a.hex_29.Thm_GlobalTheory_InertThetaCompare_tail_le
-- name    : GlobalTheory.InertThetaCompare.tail_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T12:34:42.925133+00:00
-- url     : https://prove2.me/theorems/1a299ee2-5123-59a2-af09-3b9abcde5459
-- title:
--   Inert Theta Compare: tail le
-- statement:
--   The Inert Theta Compare construction uses the tail le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAntiJFrame.lean#L72-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAntiJFrame.lean#L72-L108

import Mathlib
import Definitions.hex_25.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_InertPlaceSetting
import Definitions.hex_dd.hex_75.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_SphericalThetaInertPlaces
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Definitions.hex_a5.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDivisorDualLabel
import Definitions.hex_5e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAntiJFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG Formalism.IndefR.Mult
open GlobalTheory GlobalTheory.InertThetaCompare
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}

theorem GlobalTheory.InertThetaCompare.tail_le {ϖ ϖ' : L} (hϖ : Valued.v ϖ = WithZero.exp (-1 : ℤ)) (hϖ' : Valued.v ϖ' = WithZero.exp (-1 : ℤ))
    {a μ : Fin n → ℤ} (hμ : Antitone μ)
    {b k₁ k₂ : Matrix (Fin n) (Fin n) L} (hb : b.BlockTriangular id) (hd : ∀ i, b i i = ϖ' ^ a i)
    (h₁ : ∀ i j, k₁ i j ∈ intL L) (h₂ : ∀ i j, k₂ i j ∈ intL L)
    (e : b = k₁ * Matrix.diagonal (fun i => ϖ ^ μ i) * k₂) (k : Fin n) :
    ∑ i ∈ Finset.Ici k, μ i ≤ ∑ i ∈ Finset.Ici k, a i := by sorry
