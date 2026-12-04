-- Prove2me | Theorems.hex_24.hex_f8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WeightedChainData_hasWt_zero
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.WeightedChainData.hasWt_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:18:32.616069+00:00
-- url     : https://prove2.me/theorems/24f88f9d-eccb-5daa-84ee-c7e66dcbc796
-- title:
--   Weighted Chain Data: has Wt zero
-- statement:
--   The Weighted Chain Data construction uses the has Wt zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/WeightedChainData.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/ThetaLiftGeometry/WeightedChainData.lean#L32-L33

import Mathlib
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.WeightedChainData
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
variable (D : D7) {N : ℕ} {Y : Type} (frm : Y → D.what₂.Tau → Matrix (Fin N) (Fin N) ℂ)

theorem GlobalTheory.IndefiniteRowSideFullHecke.WeightedChainData.hasWt_zero (lam : D.what₂.Tau → Fin N → ℤ) : HasWt D frm lam 0 := by sorry
