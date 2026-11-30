-- Prove2me | Theorems.hex_47.hex_85.Thm_GlobalTheory_IndefiniteRowSideFullHecke_OrthonormalPlaceBasis_tens_w_mem
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis.tens_w_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:39:45.311039+00:00
-- url     : https://prove2.me/theorems/4785ec5a-a313-5b57-a780-106a55d0bd2b
-- title:
--   Orthonormal Place Basis: tens w mem
-- statement:
--   The Orthonormal Place Basis construction uses the tens w mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelWeilLocal/OrthonormalPlaceBasis.lean#L85-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/SiegelWeilLocal/OrthonormalPlaceBasis.lean#L85-L104

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_60.hex_7f.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_OrthonormalPlaceBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis
open Formalism.MainNotions.S
variable (B : RowsAut)
open NumberField Matrix
variable (B : _root_.Formalism.MainNotions.S.RowsAut)

theorem GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis.tens_w_mem {d : InfinitePlace B.I.F → ℝ}
    (h : _root_.GlobalTheory.Count.IsDSData B d) (P : ℕ) :
    B.tens B.w ∈ _root_.GlobalTheory.IndefiniteRowSideFullHecke.OrthonormalPlaceBasis.VP B P ∧ ‖B.tens B.w‖ = 1 := by sorry
