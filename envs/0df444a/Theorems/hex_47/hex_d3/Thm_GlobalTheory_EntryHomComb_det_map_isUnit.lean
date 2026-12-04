-- Prove2me | Theorems.hex_47.hex_d3.Thm_GlobalTheory_EntryHomComb_det_map_isUnit
-- name    : GlobalTheory.EntryHomComb.det_map_isUnit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:54:43.777157+00:00
-- url     : https://prove2.me/theorems/47d3aa9c-95da-5507-ad08-7265c8a566a8
-- title:
--   Entry Hom Comb: det map is Unit
-- statement:
--   The Entry Hom Comb construction uses the det map is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MatrixUnitIntegralCombEmbeddedHoms.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MatrixUnitIntegralCombEmbeddedHoms.lean#L19-L24

import Mathlib
import Definitions.hex_5f.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Columns
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_f1.hex_f8.Def_Formalism_GaussJetBounds_StatementN
import Definitions.hex_fa.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DerivationCoordinateChange
import Definitions.hex_19.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsRBasisOfLocBasis
import Definitions.hex_24.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MatrixUnitIntegralCombEmbeddedHoms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric Classical
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
noncomputable section
open GlobalTheory GlobalTheory.EntryHomComb
open Matrix
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.EntryHomComb.det_map_isUnit (D : D7) (ρ : D.host.E →+* ℂ_[p]) {N : ℕ} {P : Matrix (Fin N) (Fin N) D.host.E}
    (h : P.det ≠ 0) : IsUnit (P.map ρ).det := by sorry
