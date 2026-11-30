-- Prove2me | Theorems.hex_31.hex_fc.Thm_GlobalTheory_HermCoordEquiv_sum_sum_split
-- name    : GlobalTheory.HermCoordEquiv.sum_sum_split
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:05:06.507161+00:00
-- url     : https://prove2.me/theorems/31fc61a5-597f-54a5-a9c2-323b18c325fa
-- title:
--   Herm Coord Equiv: sum sum split
-- statement:
--   The Herm Coord Equiv construction uses the sum sum split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HermitianCoordinatesHomeomorph.lean#L15-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HermitianCoordinatesHomeomorph.lean#L15-L34

import Mathlib
import Definitions.hex_4e.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CoordPair
import Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
import Definitions.hex_ea.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianCoordinatesHomeomorph
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory.SWC GlobalTheory.HermSD
noncomputable section
open GlobalTheory GlobalTheory.HermCoordEquiv
open GlobalTheory.GaussMean.OneVec

theorem GlobalTheory.HermCoordEquiv.sum_sum_split {M : Type} [AddCommMonoid M] {n : ℕ} (f : Fin n → Fin n → M) :
    ∑ a, ∑ b, f a b = ∑ a, f a a + ∑ p : {p : Fin n × Fin n // p.1 < p.2}, (f p.1.1 p.1.2 + f p.1.2 p.1.1) := by sorry
