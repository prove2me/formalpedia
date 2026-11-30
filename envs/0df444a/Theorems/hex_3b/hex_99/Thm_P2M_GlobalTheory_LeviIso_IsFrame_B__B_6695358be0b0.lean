-- Prove2me | Theorems.hex_3b.hex_99.Thm_P2M_GlobalTheory_LeviIso_IsFrame_B__B_6695358be0b0
-- name    : P2M_GlobalTheory_LeviIso_IsFrame_B__B_6695358be0b0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:11:34.252914+00:00
-- url     : https://prove2.me/theorems/3b99abf8-56ce-541a-ba1d-425ffadce365
-- title:
--   P2 M Global Theory Levi Iso Is Frame B  B 6695358be0b0: P2 M Global Theory Levi Iso Is Frame B  B 6695358be0b0
-- statement:
--   The P2 M Global Theory Levi Iso Is Frame B  B 6695358be0b0 construction uses the P2 M Global Theory Levi Iso Is Frame B  B 6695358be0b0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SigmaFiniteOfRealSmul.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SigmaFiniteOfRealSmul.lean#L48-L50

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open Formalism.REAL (Jm UJ inUJ hs muG Jm_mul_self Jm_conjTranspose)
noncomputable section
open GlobalTheory GlobalTheory.LeviIso
variable {n n₀ a : ℕ} {j : Fin a → ℕ}
variable {ε : Fin n → Bool} {ε₀ : Fin n₀ → Bool} {B : ∀ i, Matrix (Fin n) (Fin (j i)) ℂ}
  {B₀ : Matrix (Fin n) (Fin n₀) ℂ}

theorem P2M_GlobalTheory_LeviIso_IsFrame_B__B_6695358be0b0 (h : IsFrame ε ε₀ B B₀) (i : Fin a) : B₀ᴴ * B i = 0 := by sorry

alias «GlobalTheory».«LeviIso».«IsFrame».«B₀_B» := P2M_GlobalTheory_LeviIso_IsFrame_B__B_6695358be0b0
