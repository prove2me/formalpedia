-- Prove2me | Theorems.hex_44.hex_b2.Thm_GlobalTheory_ArchUniq_Coord_isPairing_trP
-- name    : GlobalTheory.ArchUniq.Coord.isPairing_trP
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:33:49.049485+00:00
-- url     : https://prove2.me/theorems/44b2443b-8919-5720-a5fb-35b561e799e6
-- title:
--   Coord: is Pairing tr P
-- statement:
--   The Coord construction uses the is Pairing tr P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulRealAdEqZero.lean#L46-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MulRealAdEqZero.lean#L46-L71

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_22.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_TrSumOf
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap Matrix TensorProduct Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ArchUniq
noncomputable section
open GlobalTheory GlobalTheory.ArchUniq GlobalTheory.ArchUniq.Coord
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.ArchUniq.Coord.isPairing_trP (κ : Type) [Fintype κ] : IsPairing (trP F κ) := by sorry
