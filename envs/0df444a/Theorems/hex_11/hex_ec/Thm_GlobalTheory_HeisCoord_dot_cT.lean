-- Prove2me | Theorems.hex_11.hex_ec.Thm_GlobalTheory_HeisCoord_dot_cT
-- name    : GlobalTheory.HeisCoord.dot_cT
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T08:14:19.477482+00:00
-- url     : https://prove2.me/theorems/11ecbccf-ff1c-53f5-b741-d07e07e4515a
-- title:
--   Heis Coord: dot c T
-- statement:
--   The Heis Coord construction uses the dot c T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ThetaUnipotentConjugation.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ThetaUnipotentConjugation.lean#L19-L21

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Definitions.hex_99.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentConjugation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Per MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.BesselData (hA vecA actV)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeisCoord
open GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices (gramA gramInvA)
open Matrix
variable {D : D7}

theorem GlobalTheory.HeisCoord.dot_cT {R : Type} [CommRing R] (σ : R →+* R) {n m : ℕ} (P : Matrix (Fin n) (Fin m) R) (y : Fin m → R)
    (v : Fin n → R) : (fun i => σ ((P *ᵥ y) i)) ⬝ᵥ v = (fun i => σ (y i)) ⬝ᵥ (Formalism.UG.cT σ P *ᵥ v) := by sorry
