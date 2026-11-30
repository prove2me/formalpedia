-- Prove2me | Theorems.hex_31.hex_cc.Thm_GlobalTheory_UnitaryBases_mem_smulLat
-- name    : GlobalTheory.UnitaryBases.mem_smulLat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:19:02.332781+00:00
-- url     : https://prove2.me/theorems/31cc3720-4de5-4dc7-81e8-848522c4c1d1
-- title:
--   Unitary Bases: mem smul Lat
-- statement:
--   The Unitary Bases construction uses the mem smul Lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormNatCastCoprime.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NormNatCastCoprime.lean#L33-L37

import Mathlib
import Definitions.hex_44.hex_de.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_IntegralJetsPairing
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Definitions.hex_d3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TauPlBijective
import Definitions.hex_1b.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormNatCastCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric NumberField GlobalTheory.IndefiniteRowSideFullHecke.IntegralJetsPairing
noncomputable section
open GlobalTheory GlobalTheory.UnitaryBases
variable {E : Type} [Field E] [StarRing E] {N : ℕ}
variable [NumberField E]

theorem GlobalTheory.UnitaryBases.mem_smulLat (γ : Matrix (Fin N) (Fin N) E) (L : Submodule (𝓞 E) (Fin N → E)) (y : Fin N → E) :
    y ∈ SDLat.smulLat γ L ↔ ∃ x ∈ L, γ.mulVec x = y := by sorry
