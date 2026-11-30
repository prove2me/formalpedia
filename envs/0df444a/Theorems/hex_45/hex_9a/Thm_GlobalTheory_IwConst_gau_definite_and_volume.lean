-- Prove2me | Theorems.hex_45.hex_9a.Thm_GlobalTheory_IwConst_gau_definite_and_volume
-- name    : GlobalTheory.IwConst.gau_definite_and_volume
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:44:19.677608+00:00
-- url     : https://prove2.me/theorems/459ab256-8844-5d33-a735-f672a7ac25e4
-- title:
--   Iw Const: gau definite and volume
-- statement:
--   The Iw Const construction uses the gau definite and volume property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaGaugeDefiniteAndUnitBodyVolume.lean#L10-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaGaugeDefiniteAndUnitBodyVolume.lean#L10-L60

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_cc.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceCmbMulCmbStar
import Definitions.hex_00.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingOfSumSqEq
import Definitions.hex_2d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeShearedBalls
import Definitions.hex_08.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaGaugeDefiniteAndUnitBodyVolume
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

theorem GlobalTheory.IwConst.gau_definite_and_volume : ∀ (n : ℕ), ∀ (dN dM dK dL : ℕ) (EN : Fin dN → Matrix (Fin n) (Fin n) ℂ) (EM : Fin dM → Matrix (Fin n) (Fin n) ℂ) (EK : Fin dK → Matrix (Fin n) (Fin n) ℂ) (EL : Fin dL → Matrix (Fin n) (Fin n) ℂ), IsON EN → IsON EM → IsON EK → IsON EL → LieRel EN EM EK EL → dK = dN + dL → (∀ v, gau EN EM EK EL v = 0 → v = 0) ∧ volume {v | gau EN EM EK EL v ≤ 1} = ENNReal.ofReal ((2 : ℝ) ^ ((dN : ℝ) / 2)) * ballVol (2 * dN + dM) * ballVol dL := by sorry
