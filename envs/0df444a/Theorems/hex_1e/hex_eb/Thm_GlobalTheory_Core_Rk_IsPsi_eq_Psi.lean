-- Prove2me | Theorems.hex_1e.hex_eb.Thm_GlobalTheory_Core_Rk_IsPsi_eq_Psi
-- name    : GlobalTheory.Core.Rk.IsPsi.eq_Psi
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:24:51.423433+00:00
-- url     : https://prove2.me/theorems/1eeb5b1d-a6f3-5c5a-a544-09dcf04a8862
-- title:
--   Is Psi: eq Psi
-- statement:
--   The Is Psi construction uses the eq Psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/HtPsiLeIffExists.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/HtPsiLeIffExists.lean#L32-L33

import Mathlib
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_a3.hex_66.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HtPsiLeIffExists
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
open NumberField Formalism.BasicNotions
variable (D : D7) (u : D.what₂.Word)

theorem GlobalTheory.Core.Rk.IsPsi.eq_Psi {Ψ} (h : IsPsi D u Ψ) : Ψ = Psi D u := by sorry
