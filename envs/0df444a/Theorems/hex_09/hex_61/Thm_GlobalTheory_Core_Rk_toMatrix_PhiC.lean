-- Prove2me | Theorems.hex_09.hex_61.Thm_GlobalTheory_Core_Rk_toMatrix_PhiC
-- name    : GlobalTheory.Core.Rk.toMatrix_PhiC
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T17:55:44.331147+00:00
-- url     : https://prove2.me/theorems/09615a09-9372-53c8-b69f-bcecdc2049fa
-- title:
--   Rk: to Matrix Phi C
-- statement:
--   The Rk construction uses the to Matrix Phi C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/FiniteDimensionalMram.lean#L191-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/FiniteDimensionalMram.lean#L191-L206

import Mathlib
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open NumberField Formalism.BasicNotions Module
variable (D : D7) (Am : AmbForm D (RowSide.sharp D)) (u : D.what₂.Word)

theorem GlobalTheory.Core.Rk.toMatrix_PhiC {Φ} (h : IsPhi D Am u Φ) :
    LinearMap.toMatrix (basN D u) (basM D Am u).dualBasis (PhiC (D.mem u).C (D.mem u).A (D.mem u).P) =
      (LinearMap.toMatrix (D.div.Nu u).b (MtDual D Am).b Φ).map D.what₂.embLL := by sorry
