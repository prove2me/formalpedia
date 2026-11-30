-- Prove2me | Theorems.hex_47.hex_11.Thm_GlobalTheory_Core_Rk_phiInt_iff
-- name    : GlobalTheory.Core.Rk.phiInt_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:00:16.579486+00:00
-- url     : https://prove2.me/theorems/4711dec1-556d-504a-8c2f-d8fbf42fce31
-- title:
--   Rk: phi Int iff
-- statement:
--   The Rk construction uses the phi Int iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/FiniteDimensionalMram.lean#L162-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/FiniteDimensionalMram.lean#L162-L168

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

theorem GlobalTheory.Core.Rk.phiInt_iff (N : Submodule (𝓞 D.what₂.LL) (D.div.Nu u).V) :
    PhiInt D Am u N ↔ PhiRat D Am u ∧ ∀ x ∈ N, ∀ z ∈ (Mt D Am).L, ∃ a : 𝓞 D.what₂.LL,
      D.what₂.embLL (a : D.what₂.LL) = D.what₂.perCol u D.what₂.mu0 (D.jN u x) (Am.jAmb D.what₂.mu0 z) := by sorry
