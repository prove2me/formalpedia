-- Prove2me | Theorems.hex_08.hex_d4.Thm_GlobalTheory_IwConst_slab_squeeze
-- name    : GlobalTheory.IwConst.slab_squeeze
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:28:06.479286+00:00
-- url     : https://prove2.me/theorems/08d4fdbd-475c-5460-b2a9-855555ccdb3e
-- title:
--   Iw Const: slab squeeze
-- statement:
--   The Iw Const construction uses the slab squeeze property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaSlabSqueezedBetweenBalls.lean#L23-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaSlabSqueezedBetweenBalls.lean#L23-L98

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_05.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CutOutSubgroupTangentSecondOrderHilbertSchmidtStatement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaSlabSqueezedBetweenBalls
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
open GlobalTheory GlobalTheory.IwConst

theorem GlobalTheory.IwConst.slab_squeeze : ∀ (n : ℕ) (ε : Fin n → Bool) (S : Set (Formalism.REAL.UJ ε)) (d : ℕ)
    (E : Fin d → Matrix (Fin n) (Fin n) ℂ), IsCut ε S E → ∀ ρ η : ℝ, 0 < ρ → ρ ≤ 1 / 8 → 0 < η →
    ∃ t : ℝ, 0 < t ∧ ∀ r : ℝ, 0 < r → r < t → ∀ k : Formalism.REAL.UJ ε, nrm (uMat k - 1) < t →
      crd E (uMat k - 1) = 0 → ∀ l ∈ S, (l ∈ hsBall ε (r / (1 + η)) → l * k ∈ slab ε E ρ r) ∧
        (l * k ∈ slab ε E ρ r → l ∈ hsBall ε ((1 + η) * r)) := by sorry
