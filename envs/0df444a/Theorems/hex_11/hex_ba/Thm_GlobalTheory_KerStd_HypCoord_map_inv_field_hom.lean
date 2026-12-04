-- Prove2me | Theorems.hex_11.hex_ba.Thm_GlobalTheory_KerStd_HypCoord_map_inv_field_hom
-- name    : GlobalTheory.KerStd.HypCoord.map_inv_field_hom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:02:18.328688+00:00
-- url     : https://prove2.me/theorems/11baddde-c1f1-58e4-8b7d-829fa02b170d
-- title:
--   Hyp Coord: map inv field hom
-- statement:
--   The Hyp Coord construction uses the map inv field hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaTauOrthonormalBasisSumCoordinates.lean#L13-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaTauOrthonormalBasisSumCoordinates.lean#L13-L19

import Mathlib
import Definitions.hex_0f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingHomRhoK
import Definitions.hex_3a.hex_28.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaTauOrthonormalBasisSumCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd GlobalTheory.KerStd.HypCoord Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual phFF)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
open GlobalTheory GlobalTheory.KerStd GlobalTheory.KerStd.HypCoord

theorem GlobalTheory.KerStd.HypCoord.map_inv_field_hom {K L : Type} [Field K] [Field L] (f : K →+* L) {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    (A⁻¹).map f = (A.map f)⁻¹ := by sorry
